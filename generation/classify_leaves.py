# SPDX-License-Identifier: MIT
"""Filter raw graph6 input from geng to odd-degree leave graphs."""
from collections import Counter
import sys
graphs = []
for line in sys.stdin:
    line = line.strip()
    assert len(line)==12 and line[0]=='K'
    data = [ord(c)-63 for c in line[1:]]
    parity = edges = k = 0
    for j in range(12):
        for i in range(j):
            if data[k//6] & (32>>(k%6)):
                parity ^= (1<<i)|(1<<j)
                edges += 1
            k += 1
    if parity==4095 and edges%3==0:
        graphs.append(((66-edges)//3, line))
print(Counter(t for t,g in graphs), file=sys.stderr)
for t,g in sorted(graphs,reverse=True):
    print(g)
