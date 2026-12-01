# Formalized Time Scales Paper — Starter Template

Spin up a new Lean 4 paper formalization built on
[`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales)
in minutes.

## Quickstart

1. Copy the contents of `template/` into a new public GitHub repository.
2. Replace `MyTimeScalesPaper`, `YOUR_GITHUB_USER`, and `YOUR_REPO` in
   `lakefile.toml`, `docbuild/lakefile.toml`, and `blueprint/src/web.tex`.
3. Add the GitHub repository topic **`timescales-lean`** if you would like to opt into the
   **Active Community Projects** feed automatically.
4. Build locally:
   ```bash
   lake exe cache get
   lake build
   lake env lean scripts/audit_axioms.lean
   ```
5. Enable **Settings → Pages → Source: GitHub Actions** so pushes automatically deploy your
   `/blueprint/` and `/docs/`.
6. When ready to archive in the **Archive of Formalized Time Scales (AFTS)**, open a
   [Submission Issue](https://github.com/timescales-lean/TimeScales/issues/new?template=submit-paper.yml)
   (or PR to `papers.yml`). You retain 100% copyright and face zero publication embargo.
