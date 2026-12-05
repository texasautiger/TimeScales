# Copilot & Coding Agent Instructions (`timescales-lean/TimeScales`)

Before making any changes to the Tier 1 core Lean 4 library, read and follow
the full contribution skill at:

- `.claude/skills/contribute-timescales-core/SKILL.md`

## Quick Checklist

- **Lean module system:** Use `module`, `public import ...`, and
  `@[expose] public section` on all files under `TimeScales/`.
- **Namespaces:** Put new declarations under `TimeScale` or a topical
  sub-namespace (`TimeScale.SecondOrder`, `TimeScale.Laplace`,
  `TimeScale.SelfAdjoint`, `TimeScale.LinearSystems`, etc.). Do not create
  chapter-numbered namespaces (`BPCh5`, `BPCh6`, ...).
- **Zero-sorry & standard axioms only:** Every PR must compile with 0 `sorry`,
  0 `admit`, and only `[propext, Classical.choice, Quot.sound]`.
- **Integration updates:** Export new modules in `TimeScales.lean`, add main
  theorems to `scripts/audit_axioms.lean`, update `blueprint/src/` and
  `blueprint/lean_decls`, record any textbook errata/deviations in
  `FORMALIZATION_NOTES.md`, and update `scripts/build_site.py` / `README.md`
  for new modules or chapters.
- **Mandatory verification before finishing:**
  ```bash
  lake build
  lake env lean scripts/audit_axioms.lean
  python3 scripts/audit_repo.py
  python3 scripts/build_site.py
  ```
