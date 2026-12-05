---
name: contribute-timescales-core
description: >
  Guide for contributing Lean 4 formalizations of Bohner & Peterson's
  "Dynamic Equations on Time Scales" to the Tier 1 core library
  (timescales-lean/TimeScales). Use whenever adding new chapters, sections,
  definitions, or theorems to core TimeScales, updating the blueprint or
  axiom audit, or refactoring core modules.
---

# Contributing to Core `TimeScales` (Tier 1)

This skill governs contributions to the canonical **Tier 1** Lean 4 / Mathlib
formalization of Martin Bohner & Allan Peterson, *Dynamic Equations on Time
Scales: An Introduction with Applications* (Birkhäuser, 2001) in
`timescales-lean/TimeScales`.

## 1. Tier 1 vs. Tier 2 Scope

- **Tier 1 (`timescales-lean/TimeScales`):** Canonical textbook results from
  Bohner & Peterson (Chapters 1–8) and general-purpose time-scale analysis
  reusable across multiple papers.
- **Tier 2 (external repos registered in `papers.yml`):** Individual research
  papers building on `TimeScales`. Do **not** fold standalone research papers
  into `TimeScales/` unless explicitly requested; submit them via `papers.yml`
  instead.
- **Routine numerical examples & computational exercises** from Bohner &
  Peterson may be omitted unless they establish a reusable identity; document
  intentional omissions in `FORMALIZATION_NOTES.md`.

## 2. Lean Toolchain, Module System & Style

- **Toolchain:** Strictly match `lean-toolchain` (`v4.36.0`) and the pinned
  Mathlib in `lake-manifest.json`. Do not bump Lean or Mathlib inside a
  mathematical content PR.
- **Module boilerplate:** Every file under `TimeScales/` uses Lean 4's module
  system:
  ```lean
  /-
  Copyright (c) 2026 <Author Name>. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: <Author Name>
  -/
  module

  public import TimeScales.<Dependency>

  /-!
  # <Section Title> (Bohner & Peterson, §X.Y)
  ...
  -/

  @[expose] public section
  ```
- **Namespaces:** Put all new declarations under `TimeScale` or a topical
  sub-namespace (`TimeScale.SecondOrder`, `TimeScale.Laplace`,
  `TimeScale.SelfAdjoint`, `TimeScale.LinearSystems`, `TimeScale.Inequalities`,
  `TimeScale.Symplectic`, `TimeScale.Nabla`).
  - **Do not** introduce chapter-numbered namespaces (`BPCh5`, `BPCh6`, etc.).
  - Use a topical sub-namespace whenever declaration names could collide with
    other chapters (e.g., `IsSolution`, `wronskian`).
- **Module layout & size:** Group multi-file chapters into topical
  subdirectories (`TimeScales/LinearSystems/`, `TimeScales/Inequalities/`,
  etc.). Aim for focused modules of ~200–700 lines rather than 2,000-line
  monoliths.
- **Import DAG hygiene:** Never introduce upward/cross-chapter import
  inversions (e.g., a Chapter 1–2 file importing Chapter 3, or Chapter 4
  importing `Laplace`). Always check existing core modules before defining
  primitives:
  - Jump/domain primitives: `T.σ`, `T.ρ`, `T.μ`, `T.kappa` (`Basic.lean`),
    `TimeScale.kappaN`, `TimeScale.iterDeltaDeriv` (`Taylor.lean`).
  - Calculus: `T.HasDeltaDerivAt`, `T.deltaDeriv` (`DeltaDeriv.lean`),
    `T.IsRdContinuous` (`RdContinuous.lean`), `T.deltaIntegral`
    (`DeltaIntegral.lean`), parameter-integral Leibniz (`Leibniz.lean`),
    chain rules & substitution (`ChainRule.lean`), IVT & L'Hôpital
    (`Limits.lean`).
  - First-order & Hilger plane: `TimeScale.hilgerSq`, `TimeScale.hilgerAdd`
    (`HilgerPlane.lean`), `T.IsRegressive`, `T.circlePlus`, `T.circleMinus`
    (`Regressive.lean`), `T.deltaExp`, `T.deltaExpReal` (`Exponential.lean`),
    variation of constants & Gronwall (`LinearEquations.lean`).
- **Generality:** Prefer polymorphic real normed spaces `E` or normed fields
  `𝕂` when the proof is no harder than `ℝ` or `ℂ`; otherwise use `ℝ` for
  order/oscillation theory and `ℂ` for spectral/exponential theory.

## 3. Mathematical Fidelity & Errata Policy

- **Check statements against the printed text first.** When starting a new
  section, it is good practice to scaffold the Lean statements with `sorry`
  and verify hypotheses/conclusions against Bohner & Peterson before writing
  proofs.
- **Never silently weaken or alter a theorem** to make a proof go through.
- **When the printed text has a missing hypothesis or error** (e.g., requiring
  `t₀ ∈ T^κ` for IVP derivative conditions, `1/p ∈ C_rd`, `p > 0`, or fixing a
  formula that only holds on `ℝ`):
  1. State and prove the mathematically true version in Lean (and add the
     printed form as a corollary if it holds under extra hypotheses).
  2. Explain the exact difference in the module docstring.
  3. Add a numbered entry to `FORMALIZATION_NOTES.md` citing the exact book
     theorem/equation number and the Lean declaration name.
- **Zero-sorry policy:** Every PR targeting `main` must compile with **0
  `sorry`**, **0 `admit`**, and **only standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`).

## 4. Required Integration Checklist (Every PR)

Before marking a PR ready for review, update all of the following:

1. **Root export (`TimeScales.lean`):** Add `public import TimeScales.<Path>`
   for every new Lean module so `doc-gen4` and downstream repos see it.
2. **Axiom audit (`scripts/audit_axioms.lean`):** Add `#print axioms <Decl>`
   for every main theorem added in the PR.
3. **Blueprint (`blueprint/src/` and `blueprint/lean_decls`):**
   - Add or update the chapter `.tex` file with `\label{...}`, `\lean{...}`,
     `\uses{...}`, `\leanok`, and a concise `\begin{proof} \leanok ... \end{proof}`
     summary of the proof strategy.
   - If adding a new chapter `.tex`, `\input` it in `blueprint/src/content.tex`
     and remove any fulfilled items from the open roadmap `.tex`.
   - Add every declaration named in `\lean{...}` to `blueprint/lean_decls`
     (exact fully-qualified Lean name, one per line).
   - Use only macros defined in `blueprint/src/macros/common.tex` (e.g., `\T`,
     `\Tk`, `\ddelta`, `\Crd`, `\Reg`, `\RegPos`, `\cplus`, `\cminus`, `\Lap`)
     so `leanblueprint` / plasTeX builds cleanly.
4. **Portal & docs (`scripts/build_site.py`, `README.md`):**
   - When adding a new top-level module or chapter, add it to the Bohner &
     Peterson cross-reference table in `scripts/build_site.py` and `README.md`,
     and update chapter coverage text if a new chapter is completed.
5. **Formalization notes (`FORMALIZATION_NOTES.md`):** Record any corrected
   formulas, strengthened hypotheses, or omitted examples/exercises.

## 5. Mandatory Verification Commands

Run all four checks locally (or in CI) and confirm they pass with zero errors
before requesting review:

```bash
lake build
lake env lean scripts/audit_axioms.lean
python3 scripts/audit_repo.py
python3 scripts/build_site.py
```

Verify that:
- `lake env lean scripts/audit_axioms.lean` reports **only**
  `[propext, Classical.choice, Quot.sound]` (no `sorryAx` or custom axioms).
- `python3 scripts/audit_repo.py` reports 0 `sorry`, 0 `admit`, and 0 custom
  axioms across the repository.
- Every name added to `blueprint/lean_decls` resolves in the compiled library.

## 6. PR & Attribution Hygiene

- **Scope:** Keep each PR focused on one section or a tight cluster of related
  theorems (especially when working with coding agents, to stay well within
  session/CI limits).
- **Attribution:** Preserve author headers and include `Co-Authored-By:` lines
  for human collaborators and coding agents as appropriate.
- **No unrelated edits:** Avoid touching unrelated chapters, `papers.yml`, or
  CI workflows in a mathematical contribution PR.
