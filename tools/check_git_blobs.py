"""Compare tracked source bytes in a Git index or revision to FILES.json.
Run in the release directory. Does not modify the repository.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--commit', help='full local commit ID to inspect instead of the staging index')
    args = ap.parse_args()
    if args.commit and not re.fullmatch(r'[0-9a-fA-F]{40}|[0-9a-fA-F]{64}', args.commit):
        ap.error('Expected a full local commit ID.')
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0', GIT_TERMINAL_PROMPT='0')
    prefix = subprocess.check_output(['git', 'rev-parse', '--show-prefix'], env=env).rstrip(b'\r\n')
    if b'\n' in prefix or b'\r' in prefix:
        raise SystemExit('Use a directory path without a newline.')
    raw = Path('FILES.json').read_bytes()
    rows = json.loads(raw)['files']
    names = ['FILES.json', *sorted(rows)]
    for name in names:
        if ('\\' in name or ':' in name or '\n' in name or '\r' in name or
                PurePosixPath(name).is_absolute() or '..' in PurePosixPath(name).parts):
            raise SystemExit('Unexpected index path.')
    specs = [(args.commit or '').encode() + b':' + prefix + name.encode() for name in names]
    cp = subprocess.run(['git', 'cat-file', '--batch'], env=env, check=True,
                        input=b'\n'.join(specs)+b'\n', stdout=subprocess.PIPE)
    data, pos, errors = cp.stdout, 0, 0
    for name in names:
        end = data.index(b'\n', pos)
        head = data[pos:end]
        pos = end+1
        if head.endswith(b' missing'):
            print('MISSING', name)
            errors += 1
            continue
        oid, typ, size = head.split()
        if typ != b'blob' or not size.isdigit():
            raise SystemExit(f'Unexpected object for {name}: {head!r}')
        block = data[pos:pos+int(size)]
        pos += int(size)
        if data[pos:pos+1] != b'\n':
            raise SystemExit('Truncated batch output.')
        pos += 1
        ok = (block == raw if name == 'FILES.json' else
              len(block) == rows[name]['bytes'] and hashlib.sha256(block).hexdigest() == rows[name]['sha256'])
        if not ok:
            errors += 1
            print('DIFFERS', name)
    if errors or pos != len(data):
        raise SystemExit(f'Git blob check failed, {errors} mismatches.')
    print('PASS', len(names), 'Git blobs match the working manifest, including the manifest itself.')


if __name__ == '__main__':
    main()
