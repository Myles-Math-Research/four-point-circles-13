# SPDX-License-Identifier: MIT
"""Independent integer polynomial replay of all 13-point ellipse incidences.

No symbolic package or floating-point arithmetic is needed. The coefficient
order is ascending. Z[t]/(F) is used to compute the rows. A modular Euclidean
test certifies coprimality of F with each nonzero residual.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

F = (-1, 3, 6, -4, -5, 1, 1)
N = len(F) - 1
ONE = (1,) + (0,) * (N - 1)
ZERO = (0,) * N
T = (0, 1) + (0,) * (N - 2)


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(k, a):
    return tuple(k * x for x in a)


def mul(a, b):
    out = [0] * (2 * N - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    for k in range(len(out) - 1, N - 1, -1):
        for j, coef in enumerate(F):
            out[k - N + j] -= out[k] * coef
    return tuple(out[:N])


def seq(a, b):
    L = [a, b]
    for _ in range(23):
        L.append(sub(mul(T, L[-1]), L[-2]))
    return L


def coprime(v, prime):
    def trim(x):
        x = [i % prime for i in x]
        while x and x[-1] == 0:
            x.pop()
        return x
    a, b = trim(F), trim(v)
    while b:
        while len(a) >= len(b):
            c = a[-1] * pow(b[-1], -1, prime)
            for i, x in enumerate(b):
                a[len(a) - len(b) + i] -= c * x
            a = trim(a)
        a, b = b, a
    return len(a) == 1


def rows():
    x, v = seq(scale(2, ONE), T), seq(ZERO, ONE)
    yscale2 = scale(4, sub(scale(4, ONE), mul(T, T)))
    for i in range(13):
        a, b = x[2*i], v[2*i]
        yield a, b, add(mul(a, a), mul(yscale2, mul(b, b)))


def det2(a, b):
    return sub(mul(a[0], b[1]), mul(a[1], b[0]))


def det3(a, b, c):
    return add(sub(mul(a[2], det2(b, c)), mul(b[2], det2(a, c))),
               mul(c[2], det2(a, b)))


def main():
    P = list(rows())
    C = Counter()
    listed = []
    residues = []
    for k in (3, 4):
        for indices in combinations(range(13), k):
            base = P[indices[0]]
            differences = [tuple(map(sub, P[i], base)) for i in indices[1:]]
            d = (det2 if k == 3 else det3)(*differences)
            if d == ZERO:
                require(k == 4, ("collinear or repeated points", indices))
                listed.append(indices)
            else:
                residues.append(d)
            C[k, d == ZERO] += 1
    # F is monic. A common nonconstant divisor in Q[t] would have a
    # monic integral representative dividing both polynomials in Z[t].
    # Its reduction modulo every prime would still be nonconstant.
    for prime in (3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43):
        if all(coprime(v, prime) for v in residues):
            break
    else:
        raise ArithmeticError("no coprimality certificate")
    triples = Counter(t for q in listed for t in combinations(q, 3))
    require(max(triples.values()) == 1, "a fifth point or duplicate support")
    require(len(listed) == 55, "count")
    expected = [q for q in combinations(range(13), 4) if sum(q) % 13 == 0]
    require(expected == listed, "zero-sum test")
    src = Path(__file__).with_name("EllipseCount.lean").read_text(encoding="utf8")
    table = [tuple(map(int, row)) for row in re.findall(
        r"⟨(\d+), (\d+), (\d+), (\d+)⟩", src)]
    require(table == listed, "Lean witness list")
    print("Prime used for all coprimality checks:", prime)
    print("Noncollinear triples:", C[3, False])
    print("Nonzero four-point determinants:", C[4, False])
    print("Distinct circles through exactly four points:", len(listed))
    print("All supports agree with the Lean list and the zero-sum test.")


if __name__ == "__main__":
    main()
