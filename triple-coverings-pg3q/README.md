# Two families of triple covering numbers from PG(3,q)

Luiz Bizzio, version 2.2, 30 December 2026. DOI [10.5281/zenodo.25772396](https://doi.org/10.5281/zenodo.25772396); all versions [10.5281/zenodo.25700343](https://doi.org/10.5281/zenodo.25700343). Zenodo has the version of record; the nine files of that record are here byte for byte.

Also on Hexagon: [hexagon:2612.11971](https://hexagonmath.org/2612.11971), version 1, 30 December 2026. It has the same LaTeX source; its PDF was compiled by Hexagon.

## The results

- **Theorem 1.1.** For every integer q ≥ 3, C(q³+q², q²+q, 3) ≥ q³+q²+q+1, with equality when q is a prime power.
- **Theorem 1.2.** For every integer q ≥ 3, C(q³+q²+q, q²+q+1, 3) ≥ q³+q²+q+1, with equality when q is a prime power. For q ≥ 4 this was stated earlier in a draft by James Sealtiel (see the note).

Both lower bounds are one more than the Schönheim bound. The equality comes from the planes of PG(3,q) with the points of a line, or one point, removed. For q = 3 and q = 4:

**C(36,12,3) = C(39,13,3) = 40** and **C(80,20,3) = C(84,21,3) = 85**.

Both theorems, with the equality for prime powers, have a formal proof in Lean 4. The proofs were written by AI systems, and **no person has reviewed them yet**: see [AI_DISCLOSURE.md](../AI_DISCLOSURE.md).

## Files

| File | What it is |
|---|---|
| [paper.pdf](paper.pdf) | The note |
| [paper.tex](paper.tex), [bizziopaper.sty](bizziopaper.sty) | Its LaTeX source and style file |
| [check_paper.py](check_paper.py) | Checks the identities and inequalities of the proofs with exact arithmetic, compares the bounds with exhaustive maxima for small q, and checks the coverings from PG(3,q) for q = 3, 4, 5 (Section 7 of the note) |
| [check_output.txt](check_output.txt) | Its output |
| [count_c120_blocks.py](count_c120_blocks.py) | Checks the 121 blocks of the preprint [14] of the note, C(120,40,4) = 121 by James Sealtiel, by visiting every 4-subset |
| [count_c120_output.txt](count_c120_output.txt) | Its output |
| [lean-pg3q.zip](lean-pg3q.zip) | The Lean 4 project, as published |
| [SHA256SUMS](SHA256SUMS) | SHA-256 of the eight files above |
| [lean/](lean/) | The content of `lean-pg3q.zip` (its folder `triple-coverings-pg3q-lean`), unpacked and unchanged, to read the proofs here. Start with [lean/README.md](lean/README.md) |

Some of the published files end their lines with CR LF; [.gitattributes](../.gitattributes) keeps them as they are.

## Run the checks

Python 3.8 or later, standard library only. In this folder:

```sh
sha256sum -c SHA256SUMS
python3 check_paper.py --qmax 400 --qmax-local 9 --coverings 3,4,5
```

The output must be equal to `check_output.txt` (apart from line endings). For the second program, download `blocks.txt` of [exact-covering-C120-40-4](https://github.com/jamessmath/exact-covering-C120-40-4) at commit `cbbdffd`:

```sh
curl -fsSLO https://raw.githubusercontent.com/jamessmath/exact-covering-C120-40-4/cbbdffdfc36dd8e633e00ee7162ef63a6583b85e/blocks.txt
python3 count_c120_blocks.py blocks.txt
```

The output must be equal to `count_c120_output.txt`; it starts with the SHA-256 of `blocks.txt`.

## Build the Lean project

You need [elan](https://github.com/leanprover/elan), the installer of Lean. Lean 4.37.1 and Mathlib v4.37.1 are fixed in `lean-toolchain` and `lake-manifest.json`. Mathlib is downloaded during the build; the project then needs about 7 GB, and Lean itself about 4 GB.

```sh
cd lean
lake exe cache get
lake build
```

The build fails if one of the main results uses an axiom other than `propext`, `Classical.choice` and `Quot.sound` (file `lean/TripleCoverings/Axioms.lean`). Which Lean statement belongs to which result, and where to read the statements: [lean/README.md](lean/README.md).

## Licence

The text (`paper.pdf`, `paper.tex`) is under CC BY 4.0; the two programs, the style file and the Lean project are under the MIT licence. See [LICENSE.md](../LICENSE.md).
