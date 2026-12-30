"""Check the 946 staged Lean texts, separating EOL-only differences.
Unless --restore-staged-eol is given this tool only reads files.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import stat


def digest(b):
    return hashlib.sha256(b).hexdigest()


def lf(raw):
    return raw.replace(b'\r\n', b'\n')


def comparison(original, current):
    if original == current:
        return 'same'
    if lf(original) == lf(current):
        return 'eol'
    return 'changed'


def regular(p):
    st = p.lstat()
    if not stat.S_ISREG(st.st_mode) or getattr(st, 'st_file_attributes', 0) & 0x400:
        raise SystemExit(f'Expected a regular file: {p}')


def compare(index, stage, restore=False):
    # Keep every source of the reference distribution read-only. Restoration
    # is limited to stages created by build.py outside the reference tree.
    index = index.resolve(strict=True)
    reference = index.parent
    stage = stage.resolve(strict=True)
    if (stage.name != 'src' or stage.is_relative_to(reference)
            or reference.is_relative_to(stage) or (stage.parent/'FILES.json').exists()):
        raise SystemExit('Use the separate src directory created by build.py stage.')
    if not all((stage/n).is_file() for n in ('verify.py', 'classify_verify.py', 'audit_replay.py')):
        raise SystemExit('Missing stage markers.')
    rows = json.loads(index.read_bytes())['files']
    names = [p for p in rows if p.startswith('src/') and p.endswith('.lean')]
    if len(names) != 946 or len({Path(p).name.casefold() for p in names}) != len(names):
        raise SystemExit('Different core inventory.')
    changes, endings = [], []
    for name in sorted(names):
        if '\\' in name or ':' in name or name != 'src/' + Path(name).name:
            raise SystemExit(f'Invalid index path: {name}')
        orig, dest = reference/name, stage/Path(name).name
        regular(orig)
        regular(dest)
        if dest.resolve() != dest or orig.resolve() != orig or dest.stat().st_nlink != 1:
            raise SystemExit(f'Use a stage of ordinary independent files: {dest}')
        old = orig.read_bytes()
        if digest(old) != rows[name]['sha256'] or len(old) != rows[name]['bytes']:
            raise SystemExit(f'Reference file differs from the original index: {name}')
        new = dest.read_bytes()
        match = comparison(old, new)
        if match == 'changed':
            changes.append(name)
        if match == 'eol':
            endings.append((name, digest(new)))
    print('Byte-identical', len(names)-len(changes)-len(endings),
          'line endings only', len(endings), 'other differences', len(changes))
    for name in changes:
        print('CONTENT', name)
    for name, _ in endings:
        print('EOL', name)
    if changes:
        raise SystemExit('Investigate the changed text before continuing.')
    if endings and not restore:
        raise SystemExit('Byte comparison failed. Only line endings differ.')
    for name, h in endings:
        orig, dest = reference/name, stage/Path(name).name
        regular(dest)
        old, new = orig.read_bytes(), dest.read_bytes()
        if (digest(old) != rows[name]['sha256'] or digest(new) != h or
                comparison(old, new) != 'eol' or dest.stat().st_nlink != 1):
            raise SystemExit(f'Concurrent edit: {name}')
        # Start with the generated lines. Insert only the original CR bytes.
        lines = lf(new).split(b'\n')
        template = old.split(b'\n')
        rebuilt = b'\n'.join(line + (b'\r' if model.endswith(b'\r') else b'')
                              for line, model in zip(lines, template, strict=True))
        if rebuilt != old:
            raise SystemExit(f'Unexpected line encoding: {name}')
        dest.write_bytes(rebuilt)
    for name in names:
        if digest((stage/Path(name).name).read_bytes()) != rows[name]['sha256']:
            raise SystemExit(f'Final SHA-256 mismatch: {name}')
    print('PASS. All 946 staged Lean texts match the reference digests.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('index', type=Path, help='original FILES.json alongside the original src/')
    ap.add_argument('stage', type=Path, help='disposable external src/ directory')
    ap.add_argument('--restore-staged-eol', action='store_true',
                    help='repair only line endings in a generated stage after checking every text')
    args = ap.parse_args()
    compare(args.index, args.stage, args.restore_staged_eol)
