# SPDX-License-Identifier: MIT
"""Recover the planar 51-circle witness from record 6 in the source release.

Usage: python3 -B record6.py [unpacked-release-or-zip]
Python 3.10+, standard library only. This checks the provenance of one
witness. It makes no assumption about completeness of the record list.
"""

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
from pathlib import Path
import re
from zipfile import ZipFile


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Q:
    """a + b sqrt(3), with integral a and b."""
    a: int
    b: int = 0

    def __bool__(self):
        return self.a != 0 or self.b != 0

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __add__(self, y):
        if isinstance(y, int):
            y = Q(y)
        return Q(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, int):
            y = Q(y)
        return Q(self.a * y.a + 3 * self.b * y.b, self.a * y.b + self.b * y.a)

    __rmul__ = __mul__


def linear(text, w):
    """Read just integers and linear terms from chart 18/6056."""
    expr = text.replace(" ", "")
    if "t" not in expr:
        return Q(int(expr))
    a, b = expr.split("t")
    scale = {"": 1, "-": -1}[a] if a in ("", "-") else int(a.removesuffix("*"))
    return scale * w + int(b or "0")


def det(p, q, t):
    x, y, z = p
    u, v, w = q
    a, b, c = t
    return x * (v*c - w*b) + y * (w*a - u*c) + z * (u*b - v*a)


def view(points, anchor, frame, groups):
    """Choose pencil coordinates 0, infinity, 1, up to row scaling."""
    pairs = {(i, j) for i, j in combinations(range(12), 2)
             if anchor not in (i, j) and not det(points[i], points[j], points[anchor])}
    require(pairs == {tuple(sorted(g)) for g in groups if len(g) == 2}, "pencil pairs")
    i, j, k = frame
    p, q, t = points[i], points[j], points[anchor]
    u, v = det(points[k], q, t), det(p, points[k], t)
    require(det(p, q, t) and u and v, "pencil frame")
    return [(v*det(x, q, t), u*det(p, x, t), det(p, q, x)) for x in points]


def reconstruct(points, groups, perm):
    require(sorted(perm) == list(range(13)) and perm[12] == 12, "label permutation")
    require(sorted(j for g in groups for j in g) == [j for j in range(12) if j != 5],
            "right pencil partition")
    require(perm[5] == 5, "marked point")
    right = [g[0] for g in groups[:3]]
    left = [perm.index(j) for j in right]
    left_groups = [[perm.index(j) for j in g] for g in groups]
    first = view(points, 5, left, left_groups)
    second = view(points, 5, right, groups)
    for i in range(12):
        if i == 5:
            yield Q(0), Q(0), Q(1), Q(0)
            continue
        x, y, s = first[i]
        a, b, t = second[perm[i]]
        # Cross-multiply the two normalizers to keep all entries integral.
        m, n = x or y, a or b
        require(m and n and x*n == a*m and y*n == b*m, f"directions at {i}")
        yield x*n, y*n, s*n, t*m
    yield Q(0), Q(0), Q(0), Q(1)


def invert(row, r, D):
    """Write X² + D Y² = F G, translate, then interchange lift coordinates."""
    a, b, c, d = row
    X, Y = 6*c + (4*r - 1)*d, d
    F = 4*b - (1+r)*(c+d)
    G = 24*(1-r)*a + 18*(1-r)*c - 8*r*d
    require(X*X + D*Y*Y == F*G, "quadric")
    u, v = 3 - 3*r, -1
    H = G - 2*u*X - 2*D*v*Y + (u*u + D*v*v)*F
    return X-u*F, Y-v*F, H, F


def check(read):
    r = Q(0, 1)
    w, D = -2-r, 16*r-25
    require(w*w + 4*w + 1 == Q(0) and D*(16*r+25) == Q(143), "field identities")
    line = read("compat_records.jsonl").splitlines()[5]
    score, kind, i, j, groups, relation, eqn, perm, poly = json.loads(line)
    require((score, kind, i, j, relation) == (51, "D", 73, 73, "w"), "record 6")
    require(eqn == poly == "w^2 + 4*w + 1", "record 6 polynomial")
    atlas = map(json.loads, read("audit18_exact.jsonl").splitlines())
    chart, = (a for a in atlas if a["id"] == 6056)
    require(chart["n"] == 18 and chart["eq"] == ["t**2 + 4*t + 1"], "chart equation")
    points = [[linear(s, w) for s in p] for p in chart["pts"]]
    require(len(points) == 12, "chart length")
    lifted = list(reconstruct(points, groups, perm))
    lean = read("sources_pair51.lean")
    raw = lean.split("def pts : List Row :=")[1].split("def pt (")[0]
    data = [Q(int(a), int(b)) for a, b in re.findall(r"\((-?\d+),(-?\d+)\)", raw)]
    require(len(data) == 52 and len(lifted) == 13, "table length")
    for label, row in enumerate(lifted):
        p = invert(row, r, D)
        q = data[4*label:4*label+4]
        require(p[2] and q[2] and all(x*q[2] == y*p[2] for x, y in zip(p, q)),
                f"homogeneous row {label}")
    print("Record 6, chart 18/6056 at -2-sqrt(3). All 13 rows agree up to scaling.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path, nargs="?", default=Path("."))
    args = parser.parse_args()
    if args.release.is_dir():
        check(lambda name: (args.release / "independent" / name).read_text(encoding="utf-8"))
    else:
        with ZipFile(args.release) as archive:
            check(lambda name: archive.read("independent/" + name).decode("utf-8"))


if __name__ == "__main__":
    main()
