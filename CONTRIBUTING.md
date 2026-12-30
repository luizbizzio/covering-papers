# Contributing

Contributions are welcome:

- errors in a proof or in a statement;
- missing or wrong references;
- independent checks by people;
- problems with the Lean build or with the check programs.

**A review of the proofs by a person is especially welcome,** because there has been none yet: so far only AI systems have checked
them (see [AI_DISCLOSURE.md](AI_DISCLOSURE.md)). Everyone who takes part follows the [Code of Conduct](CODE_OF_CONDUCT.md).

## How to report

Open a GitHub [issue](https://github.com/luizbizzio/covering-papers/issues) and give:

- the paper and its version, for example *Two families of triple covering numbers from PG(3,q)*, version 2.2;
- the section, lemma or theorem, or the Lean name and file;
- what is wrong, and why. A counterexample or a failing command helps most.

Questions and ideas can go to [Discussions](https://github.com/luizbizzio/covering-papers/discussions). A vulnerability in a program
or in the workflow goes the private way described in [SECURITY.md](SECURITY.md), not to an issue.

## How the papers change

- **The published files are byte for byte those on Zenodo, and they are never edited in place.** A correction goes into a new version
  of the paper, on Zenodo and here, and the new version says what changed and who found it.
- **Releases have a date as their name** (for example `2026-12-30`), and are made only when a paper or a version of a paper is added.
- Files outside the published ones, such as the READMEs, can be corrected at any time.

## Credit, AI and licences

- Please say which AI tools took part in your contribution, if any, and for what.
- Contributions of text are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt), and contributions of code under the
  [MIT licence](LICENSES/MIT.txt).
- You will be credited by name, unless you ask otherwise.
