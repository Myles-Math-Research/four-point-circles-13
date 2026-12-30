# SPDX-License-Identifier: MIT
"""Internal bijections within the matched directions.  No floating point."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from sources_pairs import iter_pairs
from recheck_pairs import permutations_on_groups

HERE = Path(__file__).resolve().parent


def outcomes():
    for idx, pair in iter_pairs():
        A, B, seq = pair[:3]
        left = set(q for q in A.C.triples if A.r not in q)
        common = set(q for group in A.G for q in combinations(group, 3))
        right = set(q for q in B.C.triples if B.r not in q)
        la = [tuple(q) for q in A.C.lines if len(q) == 3]
        lb = [tuple(q) for q in B.C.lines if len(q) == 3]
        for local, mp in enumerate(permutations_on_groups(A,B,seq)):
            mp[A.r] = B.r
            image = tuple(mp[i] for i in range(12))
            clash = {q for q in left if tuple(sorted(mp[i] for i in q)) in right}
            assert common <= clash
            extra = clash - common
            if not extra:
                yield idx, local, image, None
            else:
                choices = []
                for q in sorted(extra):
                    z = tuple(sorted(mp[i] for i in q))
                    rank = int(q not in la) + int(z not in lb)
                    choices.append((rank,q,z))
                yield idx, local, image, min(choices)


def main():
    stats = Counter()
    kept = []
    for idx, local, image, clash in outcomes():
        stats['total'] += 1
        if clash is not None:
            stats['clash'] += 1
            stats['extra'+str(clash[0])] += 1
        else:
            kept.append(dict(index=idx, local=local, values=image))
    stats['kept'] = len(kept)
    print(stats)
    assert (stats['total'],stats['clash'],stats['kept']) == (10468,8083,2385)
    content = ''.join(json.dumps(row,separators=(',',':'))+'\n' for row in kept).encode('ascii')
    (HERE / 'CirclesSync.jsonl').write_bytes(content)


if __name__ == '__main__':
    main()
