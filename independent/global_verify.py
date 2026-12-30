# SPDX-License-Identifier: MIT
"""Standalone second stage, assuming the stated orchard classification."""
import hashlib
import os
import argparse
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--control', action='store_true', help='weaken threshold and, if replaying, test negative certificates')
parser.add_argument('--regression', action='store_true', help='run positive and degenerate examples')
parser.add_argument('--lean-replay', action='store_true', help='construct and independently check packing certificates')
parser.add_argument('--lean-bin', default='lean', help='Lean 4.36 binary on Linux/WSL')
args = parser.parse_args()
root = Path(__file__).resolve().parent
os.chdir(root)
for n,h in [(18,'7489d0fb223b85b23ee708baa607c7de4cac2ba98c586028abe8b5fec0782c78'),
            (19,'87f9fda400c0d02625d0f6271998bb7ee141fce892af88b0832d5648a206b1ba')]:
    data = Path(f'classify{n}.txt').read_bytes().replace(b'\r\n',b'\n')
    if hashlib.sha256(data).hexdigest()!=h:
        raise RuntimeError(f'Unexpected classify{n}.txt. Recheck row numbering.')
prefix = []  # Run in the Linux environment containing g++ and Lean.
with TemporaryDirectory(dir=root,prefix='global_') as tmp:
    d = Path(tmp).name
    data, binary, raw, cert = d+'/angles.txt', './'+d+'/verify', d+'/raw.txt', d+'/cert.txt'
    run([executable,'-B','global_generate.py',data],check=True)
    dump = ['-DGLOBAL_PACK_DUMP'] if args.lean_replay else []
    run(prefix+['g++','-std=c++17','-O3',*dump,'global_upper.cpp','-o',binary],check=True)
    run(prefix+[binary,data,'56']+([raw] if dump else []),check=True)
    if args.control:
        # A weaker target should leave survivors. This is a check on
        # the search, not a method for constructing a geometric witness.
        run(prefix+[binary,data,'55']+(['/dev/null'] if dump else []),check=True)
    if args.lean_replay:
        run([executable,'-B','global_certs.py',raw,cert],check=True)
        lean = prefix+['env','LEAN_PATH='+d,args.lean_bin,'-j1']
        run(lean+['-o',d+'/globalPack.olean','globalPack.lean'],check=True)
        run(lean+['globalSamples.lean'],check=True)
        replay = lean+['--run','globalReplay.lean',raw]
        run(replay+[cert],check=True)
        if args.control:
            bad = d+'/bad.txt'
            with open(cert,encoding='ascii') as inp:
                line = inp.readline()
            for content,expected in [
                (line.split('|')[0]+'|0 0\n','Failed certificate 1'),
                (line*2,'Unknown or repeated row 2'),
                ('','Missing 12763 rows')]:
                Path(bad).write_text(content,encoding='ascii')
                result = run(replay+[bad],capture_output=True,text=True)
                if result.returncode==0 or expected not in (result.stdout+result.stderr):
                    raise RuntimeError(result.stdout+result.stderr)
                print('Control rejected as expected:',expected,flush=True)
if args.regression:
    run([executable,'-B','global_regression.py'],check=True)

