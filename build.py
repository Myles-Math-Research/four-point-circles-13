# SPDX-License-Identifier: MIT
"""Verify a source release, run a selected proof or prepare an isolated workspace."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).absolute().parent
MODULES = ('src', 'controls', 'independent', 'generation', 'real')
CORE = ('src',)
FAST_ARGS = ['--target', 'CirclesProofFast', '--check', 'Circles.Fast.answer',
             '--check', 'Circles.Fast.pair53', '--native-table',
             '--fast-classification', '--trust-scan']
ENV = dict(os.environ, LEAN_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1',
           PYTHONUTF8='1', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
           MKL_NUM_THREADS='1')
ENV.pop('LEAN_PATH', None)
ENV.pop('PYTHONPATH', None)


def require(ok, detail):
    if not ok:
        raise SystemExit(str(detail))


def reject_link(path):
    st = path.lstat()
    require(not stat.S_ISLNK(st.st_mode) and
            not (getattr(st, 'st_file_attributes', 0) & 0x400),
            f'Link or reparse point in source tree: {path}')


def indexed_files():
    reject_link(HERE)
    reject_link(HERE / 'FILES.json')
    info = json.loads((HERE / 'FILES.json').read_text(encoding='utf8'))
    require(info['schema'] == 1, 'Unsupported index')
    rows = info['files']
    require(len(rows) == len({s.casefold() for s in rows}), 'Duplicate case-folded paths')
    for name, row in rows.items():
        key = PurePosixPath(name)
        require(not key.is_absolute() and '..' not in key.parts and
                len(key.parts) in (1, 2) and '\\' not in name and ':' not in name
                and key.as_posix() == name and key.name,
                f'Invalid index entry: {name}')
        p = HERE / key
        reject_link(p.parent)
        reject_link(p)
        require(p.is_file() and p.stat().st_size == row['bytes'] and
                hashlib.sha256(p.read_bytes()).hexdigest() == row['sha256'],
                f'File size or hash mismatch: {name}')
    for folder in MODULES:
        base = HERE / folder
        if base.exists():
            reject_link(base)
            for p in base.iterdir():
                reject_link(p)
                name = folder + '/' + p.name
                require(name in rows and p.is_file(), f'Unexpected source entry: {name}')
    print('Verified', len(rows), 'indexed file hashes.', flush=True)
    return rows


def py(script, *args, cwd=HERE):
    subprocess.run([sys.executable, '-B', '-X', 'utf8', str(script), *map(str, args)],
                   check=True, cwd=cwd, env=ENV)


def outside(directory):
    target = directory.resolve()
    require(target != HERE and HERE not in target.parents,
            'Select a fresh directory outside the release.')
    require(not target.exists(), f'Output path already exists: {target}')
    return target


def prepare(rows, directory, folders, paper=False):
    target = outside(directory)
    target.mkdir(parents=True)
    src = target / 'src'
    src.mkdir()
    copied = set()
    for name, row in rows.items():
        key = PurePosixPath(name)
        if key.parent.name not in folders:
            continue
        require(key.name.casefold() not in copied, f'Shadowed filename: {key.name}')
        copied.add(key.name.casefold())
        data = (HERE / key).read_bytes()
        require(hashlib.sha256(data).hexdigest() == row['sha256'], f'Concurrent edit: {key}')
        (src / key.name).write_bytes(data)
    if paper:
        require('manuscript/paper.tex' in rows, 'This stage needs the indexed manuscript/paper.tex supplement.')
        (target / 'manuscript').mkdir()
        for name, row in rows.items():
            if PurePosixPath(name).parent == PurePosixPath('manuscript'):
                data = (HERE / name).read_bytes()
                require(hashlib.sha256(data).hexdigest() == row['sha256'], 'Manuscript changed: '+name)
                (target / name).write_bytes(data)
    return src


MATHLIB = ('Mathlib.Algebra.Order.Archimedean.Real.Basic',
           'Mathlib.Data.Fintype.Fin', 'Mathlib.Algebra.BigOperators.Fin')
PROJECTIVE_MATHLIB = (*MATHLIB,'Mathlib.Data.Fintype.EquivFin')
REAL_IMPORTS = {
    'CirclesReal': ('Circles', *MATHLIB),
    'CirclesRealProof': ('CirclesReal','CirclesProof','CirclesSpace'),
    'CirclesRealFast': ('CirclesReal','CirclesProofFast','CirclesSpace'),
    'CirclesLoci': ('CirclesReal',),
    'CirclesLociProof': ('CirclesLoci','CirclesRealProof'),
    'CirclesAndLines': ('CirclesLociProof',),
    'CirclesProjectiveProof': ('CirclesProof', *PROJECTIVE_MATHLIB),
    'CirclesProjectiveAudit': ('CirclesProjectiveProof',),
}
REAL_MAIN = 'OMA.S_maximum_four_point_circles_in_the_plane'
ORDINARY = {'propext', 'Classical.choice', 'Quot.sound'}


def bridge_sources(rows):
    """Check the extra graph separately. No Mathlib imports enter either core."""
    names = {PurePosixPath(k).stem for k in rows if k.startswith('real/')}
    require(names == set(REAL_IMPORTS), 'Unexpected real adapter inventory')
    kernel = {PurePosixPath(k).stem for k,r in rows.items() if 'K' in r.get('roots','')}
    fast = {PurePosixPath(k).stem for k,r in rows.items() if 'F' in r.get('roots','')}
    require(len(kernel) == 901 and len(fast) == 238 and len(kernel|fast) == 946,
            'Core profile counts differ')
    require(not names & (kernel|fast), 'Adapter in a core profile')
    # CirclesSpace is already in K. The unused Fast real adapter adds this
    # one local file to F for its spatial theorem, without changing F itself.
    space = (HERE / 'src' / 'CirclesSpace.lean').read_text(encoding='utf-8-sig')
    require('CirclesSpace' in kernel and 'CirclesSpace' not in fast and
            set(re.findall(r'(?m)^import\s+(\w+)\s*$',space)) <= fast,
            'Changed optional Fast spatial dependency')
    for m, expected in REAL_IMPORTS.items():
        src = (HERE / 'real' / (m+'.lean')).read_text(encoding='utf-8-sig')
        actual = tuple(x.strip() for x in re.findall(r'(?m)^[ \t]*import[ \t]+([^\n]+)$',src))
        require(actual == expected, 'Changed adapter imports: '+m)
        require(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe|run_cmd|extern|opaque)\b',
                              src), 'Review trusted tokens in adapter: '+m)
        parents = (fast | {'CirclesSpace'}) if m == 'CirclesRealFast' else kernel
        require(set(expected) <= parents | names | set(PROJECTIVE_MATHLIB), 'Missing local module: '+m)
    final = (HERE/'real'/'CirclesLociProof.lean').read_text(encoding='utf-8-sig')
    require('namespace CircleSets' in final and
            re.search(r'theorem\s+exactMaximum\s*:\s*ExactGeometricMaximum\s+55\s*:=', final),
            'Expected geometric statement is missing')
    combined = (HERE/'real'/'CirclesAndLines.lean').read_text(encoding='utf-8-sig')
    require('namespace CircleAndLineSets' in combined and
            re.search(r'theorem\s+exactMaximum\s*:\s*Maximum\s+55\s*:=', combined),
            'Expected combined circle and line statement is missing')
    proj = (HERE/'real'/'CirclesProjectiveProof.lean').read_text(encoding='utf-8-sig')
    require('namespace Circles.RealProjective' in proj and
            re.search(r'theorem\s+answer\s*:\s*IsGreatest\s+\{\s*m\s*:\s*ℕ\s*\|\s*Attainable\s+m\s*\}\s+55\s*:=', proj),
            'Expected projective-space statement is missing')
    projective_sets = (HERE/'real'/'CirclesProjectiveAudit.lean').read_text(encoding='utf-8-sig')
    require('namespace Circles.RealProjective' in projective_sets and
            re.search(r'theorem\s+answer_sets\s*:\s*IsGreatest\s+\{\s*m\s*:\s*ℕ\s*\|\s*Loci\s+m\s*\}\s+55\s*:=', projective_sets),
            'Expected projective plane set statement is missing')
    print('Checked eight adapter import lists separately. Core module counts are unchanged.', flush=True)


def hash_file(path):
    reject_link(path)
    h = hashlib.sha256()
    with path.open('rb') as f:
        for part in iter(lambda: f.read(1024*1024), b''):
            h.update(part)
    return h.hexdigest()


def kernel_objects(rows, directory, version):
    """Check the local records from a fresh Rebuild.py run before using its objects."""
    root = directory.resolve()
    require(root.is_dir(), 'Supply completed kernel output via --kernel-dir.')
    reject_link(root/'records.json')
    records = json.loads((root/'records.json').read_text(encoding='utf8'))
    pure = {PurePosixPath(k).stem:r for k,r in rows.items() if 'K' in r.get('roots','')}
    require(set(pure) == set(records) == {p.stem for p in root.glob('*.olean')},
            'Expected a separate kernel directory with exactly the 901 local modules.')
    done = {}
    def visit(m):
        if m in done:
            return done[m]
        require(m in pure, 'Missing kernel source: '+m)
        record = records[m]
        src = HERE/'src'/(m+'.lean')
        text = src.read_text(encoding='utf-8-sig')
        deps = [v for v in re.findall(r'(?m)^import\s+(\w+)\s*$', text)
                if v not in {'Lean','Std','Init'}]
        key = [version,m,pure[m]['sha256'],[visit(v) for v in deps]]
        fingerprint = hashlib.sha256(json.dumps(key).encode()).hexdigest()
        require(record.get('source') == pure[m]['sha256'] and
                record.get('key') == fingerprint and
                record.get('object') == hash_file(root/(m+'.olean')) and
                record.get('log') == hash_file(root/(m+'.log')), 'Stale kernel artifact: '+m)
        done[m] = fingerprint
        return fingerprint
    visit('CirclesProof')
    require(set(done) == set(pure), 'Unreachable kernel objects')
    print('Verified local source, toolchain, object and log records for 901 kernel modules.', flush=True)
    return root


def adapter_groups(mode):
    """Each group ends with an independent import and type checks in a fresh process."""
    names = ['CirclesReal','CirclesRealProof']
    checks = {
        REAL_MAIN+'.main': 'IsGreatest {m : ℕ | '+REAL_MAIN+'.Attainable m} 55',
        REAL_MAIN+'.spatial': 'Circles.Space.SpatialMaximum ℝ 55',
    }
    if mode == 'loci':
        names += ['CirclesLoci','CirclesLociProof','CirclesAndLines']
        checks['CircleSets.exactMaximum'] = 'CircleSets.ExactGeometricMaximum 55'
        checks['CircleAndLineSets.exactMaximum'] = 'CircleAndLineSets.Maximum 55'
    yield 'endpoint', names, checks
    if mode == 'loci':
        yield 'projective', ['CirclesProjectiveProof','CirclesProjectiveAudit'], {
            'Circles.RealProjective.answer':
                'IsGreatest {m : ℕ | Circles.RealProjective.Attainable m} 55',
            'Circles.RealProjective.answer_sets':
                'IsGreatest {m : ℕ | Circles.RealProjective.Loci m} 55',
        }


def endpoint_program(module, checks):
    body = 'import '+module+'\nset_option pp.fullNames true\n'
    body += ''.join('example : '+expected+' := '+name+'\n' for name,expected in checks.items())
    return body + ''.join('#print axioms '+name+'\n' for name in checks)


def adapter_replay(a, rows, tmp):
    groups = list(adapter_groups(a.command))
    imports = PROJECTIVE_MATHLIB if a.command == 'loci' else MATHLIB
    print('Kernel prerequisite: CirclesProof (901 local modules)')
    print('Mathlib prerequisites:', *imports)
    for label, names, checks in groups:
        print('Compile in order:', *names)
        print('Fresh import for',label+'.log:',names[-1])
        print('Endpoints:', *checks, flush=True)
    if a.plan:
        return
    require(a.kernel_dir and a.mathlib_path,
            'Supply --kernel-dir with a fresh kernel build and --mathlib-path with the Mathlib object search path.')
    libs = [Path(s).resolve() for s in a.mathlib_path.split(os.pathsep) if s]
    require(libs and all(p.is_dir() for p in libs), 'Invalid Mathlib search path.')
    for mod in imports:
        relative = Path(*mod.split('.')).with_suffix('.olean')
        matches = {p / relative for p in libs if (p/relative).is_file()}
        require(len(matches) == 1, 'Missing or ambiguous Mathlib object: '+mod)
        path = matches.pop()
        print('Mathlib object SHA-256',mod,hash_file(path.resolve()))
    version = subprocess.check_output([a.lean,'--version'],env=ENV,encoding='utf8').strip()
    require('version 4.36.0,' in version, 'Expected Lean 4.36.0')
    print(version, flush=True)
    kernel = kernel_objects(rows,a.kernel_dir,version)
    out = outside(a.out) if a.out else tmp/'objects'
    out.mkdir(parents=True)
    src = prepare(rows,tmp/'adapter',('real',))
    paths = [out,kernel,*libs]
    require(all(os.pathsep not in str(p) for p in paths), 'Ambiguous search path component')
    env = dict(ENV, LEAN_PATH=os.pathsep.join(map(str,paths)))
    def run(label, args, program=None):
        cp = subprocess.run([a.lean,'-j1',*args], cwd=src, env=env, input=program,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
        (out/(label+'.log')).write_text(cp.stdout,encoding='utf8')
        print(cp.stdout,end='',flush=True)
        cp.check_returncode()
        require(not re.search(r'\b(sorry|sorryAx|native_decide)\b',cp.stdout), 'Untrusted output: '+label)
        result = {}
        for thm, uses in re.findall(r"'([^'\n]+)' depends on axioms: \[([^]]*)\]",cp.stdout):
            deps = {x.strip() for x in uses.split(',') if x.strip()}
            require(deps <= ORDINARY, 'Unexpected axioms for '+thm)
            result[thm] = deps
        for thm in re.findall(r"'([^'\n]+)' does not depend on any axioms",cp.stdout):
            result[thm] = set()
        return result
    for label, names, checks in groups:
        for name in names:
            run(name,['-o',str(out/(name+'.olean')),name+'.lean'])
        report = run(label,['--stdin'],endpoint_program(names[-1],checks))
        require(set(report) == set(checks), 'Incomplete endpoint audit: '+label)
    print('PASS adapter endpoint type and axiom checks. Mathlib is an external prerequisite.')


def main():
    require(__debug__, 'Python assertions must be enabled.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('command', choices=['check','kernel','fast','real','loci','stage','verify'])
    p.add_argument('stages', nargs='*', help='Only for verify. Options: quick main complex signs sympy sage')
    p.add_argument('--lean', default='lean', help='lean on PATH or its absolute path')
    p.add_argument('--sage', default='sage', help='sage on PATH or its absolute path')
    p.add_argument('--plan', action='store_true', help='Print the selected build plan without invoking Lean')
    p.add_argument('--out', type=Path, help='New output directory for stage, kernel, real or loci')
    p.add_argument('--kernel-dir', type=Path, help='Local output directory from kernel --out')
    p.add_argument('--mathlib-path', help='Search path of Mathlib and package object directories')
    a = p.parse_args()
    # Commands later run from isolated directories. Keep relative paths
    # supplied by the caller anchored at the original working directory.
    for key in ('lean','sage'):
        name = os.path.expanduser(getattr(a,key))
        if os.path.dirname(name):
            setattr(a,key,os.path.abspath(name))
    require(not a.plan or a.command in ('kernel','fast','real','loci'), 'This command has no build plan')
    require(not a.out or a.command in ('kernel','stage','real','loci'), 'This command has no output directory')
    require((a.kernel_dir is None and a.mathlib_path is None) or a.command in ('real','loci'),
            'Mathlib and kernel inputs apply only to real and loci')
    require(not a.stages or a.command == 'verify', 'Unexpected arguments')
    rows = indexed_files()
    if a.command in ('check','real','loci','stage'):
        bridge_sources(rows)
    if a.command == 'stage':
        require(a.out is not None, 'stage requires --out DIRECTORY')
        stage = prepare(rows, a.out, MODULES, 'manuscript/paper.tex' in rows)
        print('Prepared', stage)
        return
    with TemporaryDirectory(prefix='four-point-') as tmp:
        base = Path(tmp)
        root = base / 'work'
        if a.command in ('real','loci'):
            adapter_replay(a,rows,base)
            return
        if a.command == 'check':
            stage = prepare(rows, root, MODULES)
            py(HERE / 'check_sources.py', stage, '--flat', '--provenance', 'required')
            return
        if a.command == 'verify':
            stages = a.stages or ['main']
            require(set(stages) <= {'quick','main','complex','signs','sympy','sage'},
                    'Unknown stage. Use fast separately for the native Lean proof.')
            stage = prepare(rows, root, ('src','independent'),
                            bool(set(stages) & {'main','quick'}))
            py('verify.py', *stages, '--lean-bin', a.lean, '--sage-bin', a.sage, cwd=stage)
            return
        stage = prepare(rows, root, CORE)
        py(HERE / 'check_sources.py', stage, '--flat', '--profile', 'proof',
           '--profile', 'fast', '--provenance', 'off')
        plan = ['--plan'] if a.plan else []
        if a.command == 'fast':
            py('CirclesReplay.py', '--lean', a.lean, *FAST_ARGS, *plan, cwd=stage)
        else:
            out = outside(a.out) if a.out else base / 'objects'
            py('Rebuild.py', '--lean', a.lean, '--audit', '--out', out,
               *plan, 'CirclesProof', cwd=stage)


if __name__ == '__main__':
    main()
