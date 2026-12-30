# Covering papers

[![checks](https://github.com/luizbizzio/covering-papers/actions/workflows/checks.yml/badge.svg)](https://github.com/luizbizzio/covering-papers/actions/workflows/checks.yml)

Papers by Luiz Bizzio on covering designs, with their formal proofs and check programs. A covering design C(v,k,t) is a set of blocks, subsets of size k of v points, such that every subset of t points lies in at least one block; the covering number C(v,k,t) is the smallest number of blocks.

## Publications

| Paper | Result | Version and date | DOI |
|---|---|---|---|
| [Two families of triple covering numbers from PG(3,q)](triple-coverings-pg3q/) | For every integer q ≥ 3, C(q³+q², q²+q, 3) and C(q³+q²+q, q²+q+1, 3) are at least q³+q²+q+1, with equality when q is a prime power; with a proof in Lean 4. | 2.2, 30 December 2026 | [10.5281/zenodo.25772396](https://doi.org/10.5281/zenodo.25772396); also on Hexagon, [hexagon:2612.11971](https://hexagonmath.org/2612.11971) |

**Zenodo has the published version of record.** The files here are byte for byte the files of the Zenodo record; each folder has a `SHA256SUMS` file. The DOI of version 2.2 is [10.5281/zenodo.25772396](https://doi.org/10.5281/zenodo.25772396); the DOI for all versions, [10.5281/zenodo.25700343](https://doi.org/10.5281/zenodo.25700343), always opens the latest one.

### Joint work

*Point and line deletion in PG(4,q): exact covering numbers of strength four*, Luiz Bizzio and James Sealtiel, 30 December 2026. For every integer q ≥ 3, C(q⁴+q³+q²+q, q³+q²+q+1, 4) and C(q⁴+q³+q², q³+q²+q, 4) are at least q⁴+q³+q²+q+1, with equality when q is a prime power; with proofs in Lean 4. On Hexagon: [hexagon:2612.12181](https://hexagonmath.org/2612.12181). The paper, the Lean projects and the AI disclosure are in their own repository: [strength-four-coverings-pg4q](https://github.com/luizbizzio/strength-four-coverings-pg4q).

## Checks

On every push, [GitHub Actions](.github/workflows/checks.yml) checks the `SHA256SUMS` files, runs the check programs and compares their output with the stored output, checks that the Lean folder is the content of the published zip file, and builds the Lean project, which fails if a proof uses an axiom other than the three standard ones.

## Related repositories

- [covering-designs](https://github.com/luizbizzio/covering-designs): the coverings with few blocks found by the author, with their verification.
- [opencovering](https://github.com/luizbizzio/opencovering): the search program OpenCovering; DOI for all versions [10.5281/zenodo.25773349](https://doi.org/10.5281/zenodo.25773349).

## AI use

The proofs were found and written by AI systems, under the direction of the author, and the Lean proofs were written by an AI system. **No person has reviewed the proofs yet.** The full statement, in the words of the note: [AI_DISCLOSURE.md](AI_DISCLOSURE.md). The texts of this repository around the published files, and its workflow, were prepared with Claude Opus 5.5 (Anthropic) at the author's request.

## Licence

The texts of the papers are under CC BY 4.0; the programs, the style file and the Lean projects are under the MIT licence. Details: [LICENSE.md](LICENSE.md).

## Contributing

Errors, references and independent checks are welcome: [CONTRIBUTING.md](CONTRIBUTING.md). Vulnerabilities: [SECURITY.md](SECURITY.md).

## How to cite

Cite the paper with its DOI, as given in [CITATION.cff](CITATION.cff).
