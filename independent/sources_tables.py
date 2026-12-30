# SPDX-License-Identifier: MIT
"""Recompute both examples from the manuscript, with the standard library.

Run python -B sources_tables.py [path/to/paper.tex].
The last test compares the displayed deletion in the planar example
with the 45-block list of post 93755 in the 2022 emath discussion.
"""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import re
import sys

OLD = 'c1c80c51815b5fd288bfc7d9e192fb9f85f5b54b5ed576458ecd56d29a180107'
ZERO = 0,0
D = -25,16


def times(z,w):
    a,b = z
    c,d = w
    return (a*c+3*b*d,a*d+b*c)


def det(rows):
    # Leibniz formula in Z[sqrt(3)]. Use the first k columns for k rows.
    k = len(rows)
    real = rad = 0
    for p in permutations(range(k)):
        sign = (-1)**sum(i>j for i,j in combinations(p,2))
        value = sign,0
        for i,j in enumerate(p):
            value = times(value,rows[i][j])
        real += value[0]
        rad += value[1]
    return real,rad


def zeros(rows,n):
    indices = range(13)
    assert len(rows)==13
    blocks = [g for g in combinations(indices,4)
              if det([rows[i] for i in g])==ZERO]
    # A collinear triple would occur in ten dependent rows.
    assert len(blocks)==n
    assert len({t for g in blocks for t in combinations(g,3)})==4*n
    degrees = [sum(i in g for g in blocks) for i in indices]
    print(n,'blocks with no shared triple. Degrees',degrees)
    return blocks,degrees


def spatial(tex):
    fragment = tex.split(r'\label{eq:sharp53}')[1].split(r'\end{array}')[0]
    raw = re.findall(r'\((-?\d+),(-?\d+),(-?\d+),(-?\d+)\)',fragment)
    rows = [[(int(c),0) for c in row] for row in raw]
    _,degrees = zeros(rows,53)
    assert degrees[1]==degrees[12]==19


def planar(tex):
    fragment = tex.split(r'\label{eq:sharp51}')[1].split(r'\bottomrule')[0]
    table = fragment.split(r'\midrule')[1]
    rows,expected = [],[]
    for line in table.splitlines():
        if '&' not in line:
            continue
        index,*data,degree = [t.strip(' $\\') for t in line.split('&')]
        assert int(index)==len(rows)
        expected.append(int(degree))
        row = []
        for cell in data:
            a,b = re.fullmatch(r'\((-?\d+),(-?\d+)\)',cell).groups()
            row.append((int(a),int(b)))
        x,y,h,z = row
        assert h!=ZERO
        lhs = tuple(a+b for a,b in zip(times(x,x),times(D,times(y,y))))
        assert lhs==times(h,z)
        rows.append(row)
    assert all(det(group)!=ZERO for group in combinations(rows,3))
    blocks,degrees = zeros(rows,51)
    assert degrees==expected and degrees[5]==degrees[12]==18
    assert degrees[11]==6
    # To reproduce OLD from the forum post, split the uppercase string
    # into 45 consecutive 4-tuples. Sort within each tuple and sort the
    # entire list, concatenate without separators and hash as ASCII.
    labels = [4,8,7,6,5,10,12,9,3,2,0,1]
    assert ','.join(map(str,labels)) in tex
    letters = dict(zip(labels+[11],'ABCDEFGHIJKLM'))
    names = sorted(''.join(sorted(letters[i] for i in g)) for g in blocks)
    old = ''.join(s for s in names if 'M' not in s)
    assert len(old)==180 and sha256(old.encode('ascii')).hexdigest()==OLD
    print('45 old blocks, canonical SHA-256',OLD)
    print('6 additional blocks',[s for s in names if 'M' in s])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    default = Path(__file__).resolve().parent/'manuscript'/'paper.tex'
    src = Path(sys.argv[1]) if len(sys.argv)>1 else default
    contents = src.read_text(encoding='utf8')
    spatial(contents)
    planar(contents)
