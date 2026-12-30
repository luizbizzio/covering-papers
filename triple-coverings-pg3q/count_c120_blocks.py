# SPDX-License-Identifier: MIT
# Copyright (C) 2026 Luiz Bizzio
"""Counts whether a block file covers every 4-subset of {1, ..., 120} with blocks of size 40.

Written for version 2.1 of the note "Two families of triple covering numbers from PG(3,q)", to check the 121 blocks of
James Sealtiel, "The exact covering number C(120,40,4) = 121", version 1.0.0: file blocks.txt of the repository
https://github.com/jamessmath/exact-covering-C120-40-4 at commit cbbdffd (SHA-256 65f238cb4e1fd619a7f1ad66dc6a89785c7a6797a0a6973bdf367530c392a347).
Independent of that repository's programs. Each point gets a bit mask of the blocks that contain it; a 4-subset is
covered if the AND of its four masks is not zero. Every 4-subset is visited: no symmetry is used.

Usage: python count_c120_blocks.py blocks.txt
"""
import hashlib
import sys
from math import comb

V, K, T, B = 120, 40, 4, 121


def main(path):
    data = open(path, "rb").read()
    print(f"file: {path}")
    print(f"sha256: {hashlib.sha256(data).hexdigest()}")
    rows = [line.split() for line in data.decode("ascii").splitlines() if line.strip()]
    blocks = [[int(x) for x in row] for row in rows]
    assert len(blocks) == B, f"{len(blocks)} blocks, expected {B}"
    for i, b in enumerate(blocks):
        assert len(b) == K and len(set(b)) == K, f"block {i + 1}: {len(b)} entries, {len(set(b))} distinct"
        assert all(1 <= x <= V for x in b), f"block {i + 1}: a point outside 1..{V}"
    assert len({tuple(sorted(b)) for b in blocks}) == B, "two equal blocks"
    print(f"blocks: {len(blocks)}, each with {K} distinct points of 1..{V}, all different")

    mask = [0] * (V + 1)
    for i, b in enumerate(blocks):
        for x in b:
            mask[x] |= 1 << i
    covered = uncovered = 0
    first_gap = None
    for a in range(1, V + 1):
        ma = mask[a]
        for b in range(a + 1, V + 1):
            mab = ma & mask[b]
            for c in range(b + 1, V + 1):
                mabc = mab & mask[c]
                if not mabc:                       # no block holds a, b, c: every 4-subset through them is uncovered
                    n = V - c
                    uncovered += n
                    if n and first_gap is None: first_gap = (a, b, c, c + 1)
                    continue
                for d in range(c + 1, V + 1):
                    if mabc & mask[d]: covered += 1
                    else:
                        uncovered += 1
                        if first_gap is None: first_gap = (a, b, c, d)
    total = comb(V, T)
    print(f"4-subsets: {total}, covered {covered}, uncovered {uncovered}")
    assert covered + uncovered == total
    if uncovered:
        print(f"NOT A COVERING; first uncovered 4-subset: {first_gap}")
        return 1
    print(f"COVERING: ({V},{K},{T}) with {B} blocks")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
