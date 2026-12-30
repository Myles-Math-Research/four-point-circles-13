# SPDX-License-Identifier: MIT
"""Shared, stable 113-mark table for the Lean proof experiments.

python -B sources_pairs.py --write   # regenerate both compact JSONL tables
python -B sources_pairs.py           # recompute and compare byte for byte

The two tables contain necessary projection matches, not proof certificates.
They use the coordinate conventions of recheck_pairs.py throughout.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import argparse
import json

from sources_tail import marks
import recheck_pairs as R


D=Path(__file__).resolve().parent
MARK_FILE=D/'sources_marks.jsonl'
PAIR_FILE=D/'sources_pairs.jsonl'


def kind(m):
    return 'D' if m.P else 'F'


def mark_rows(ms):
    assert len(ms)==113
    assert ms==sorted(ms,key=lambda m:(bool(m.P),m.id))
    for i,m in enumerate(ms):
        yield dict(index=i,kind=kind(m),mark=m.id,G=m.G,frame=m.frame,
                   blocks=tuple(m.G[k] for k in m.frame),P=m.P,bad=m.C.bad,inv=m.inv)


def encode(pair,pos):
    A,B,seq,U,V,g,bad=pair
    i,j=pos[A.id],pos[B.id]
    assert i<=j
    sigma=tuple(B.frame.index(k) for k in seq)
    assert A.pattern==tuple(B.pattern[k] for k in sigma)
    return dict(kind=kind(A)+kind(B),i=i,j=j,A=A.id,B=B.id,seq=seq,sigma=sigma,
                U=U,V=V,g=g,bad=bad,lifts=R.maps_count(A.shape))


def pair_rows(ms):
    pos={m.id:i for i,m in enumerate(ms)}
    expected=dict(trials=394500,variable=37,fixed=319,lifts=10468)
    rows=[encode(pair,pos) for pair in R.glue(ms,expected=expected)]
    rows.sort(key=lambda h:(h['i'],h['j'],h['sigma']))
    assert len({(h['i'],h['j'],h['sigma']) for h in rows})==len(rows)==356
    for k,h in enumerate(rows):yield dict(index=k,**h)


def iter_pairs(kind=None):
    """Read the shared table, yielding (zero-based index, recheck_pairs tuple).
    Optional kind is 'FF', 'FD', or 'DD'. Direction order is A.frame -> seq.
    This iterator sets the local R.has_real callback to retain nonreal roots.
    """
    assert kind in (None,'FF','FD','DD')
    ms=marks()
    pos={m.id:i for i,m in enumerate(ms)}
    assert MARK_FILE.read_bytes()==pack(mark_rows(ms))
    for k,line in enumerate(PAIR_FILE.read_text('ascii').splitlines()):
        h=json.loads(line)
        assert h['index']==k
        if kind is not None and h['kind']!=kind:continue
        pair=(ms[h['i']],ms[h['j']],*(tuple(h[v]) for v in ('seq','U','V','g','bad')))
        assert json.dumps(dict(index=k,**encode(pair,pos)))==json.dumps(h)
        yield k,pair


def pack(rows):
    return ''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows).encode('ascii')


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    ms=marks()
    rows=list(pair_rows(ms))
    print('marks',dict(Counter(map(kind,ms))))
    print('states',dict(Counter((r['kind'],'fixed' if r['g'] else 'variable') for r in rows)))
    for path,content in [(MARK_FILE,pack(mark_rows(ms))),(PAIR_FILE,pack(rows))]:
        if a.write:path.write_bytes(content)
        assert path.read_bytes()==content
        print(path.name,len(content),sha256(content).hexdigest())
    assert sum(1 for _ in iter_pairs())==len(rows)


if __name__=='__main__':main()
