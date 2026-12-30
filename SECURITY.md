# Security policy

## What counts as a security issue

A security issue is a vulnerability in the check programs, the build script or the workflow of this repository that could harm
someone who runs them, or the repository itself. Examples:

- a crafted input file that makes `count_c120_blocks.py` execute code or write files;
- a way in which `check_paper.py`, `lean/checks/constants.py` or `lean/build.ps1` changes or deletes files outside its folder;
- a way in which the workflow `.github/workflows/checks.yml` runs code from outside with write access, or exposes a secret.

A **mathematical error** is not a security issue: a false step in a proof, a wrong statement, a wrong reference, or a check program
that gives a wrong result. Please report it in public, as an [issue](https://github.com/luizbizzio/covering-papers/issues), so that
it can be corrected openly; see [CONTRIBUTING.md](CONTRIBUTING.md).

## Reporting a vulnerability privately

Do not open a public issue for a vulnerability. Use GitHub's private vulnerability reporting:
<https://github.com/luizbizzio/covering-papers/security/advisories/new>.

Please include the file and the commit, the steps or the input that show the problem, and its effect. You can expect a first answer
within 7 days. Reporters are credited, unless they ask otherwise.

The published files are never edited in place. If a published program must be fixed, the fix goes into a new version of the paper,
and the README of the paper warns about the old program until then.

## Supported versions

| Version | Supported |
|---|---|
| the current files on `main` | yes |
