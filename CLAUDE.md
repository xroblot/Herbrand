# Herbrand

Formalization of Herbrand's theorem, built on Stickelberger's theorem from Mathlib PR #46022.

- **Master plan:** `~/Desktop/Claude/Lean/Herbrand/plan_herbrand.md` (French). Read it before any
  step and keep its log up to date. Background in the same folder: `herbrand-bases.md` (the
  mod `p` route, blocks A, B, C) and `inventaire-46022.md` (what #46022 provides).
- **Mathlib** is pinned on the `xroblot:stickelberger` branch (PR #46022), not on master; see
  `lakefile.toml`. After moving the pin: `lake update mathlib`, then `lake exe cache get`.
- **Blueprint:** `blueprint/src/content.tex` is the reference version (no longer the copy in
  `~/Desktop/Claude/Lean/Herbrand/`).
- **Skills** in `.claude/skills/` were copied from SKW and are not yet adapted: treat their
  SKW-specific steps as templates.
- The state of the Mathlib PRs around #46022 is in
  `~/Desktop/Claude/Lean/KroneckerWeber/suivi_pr_vitrines.md`.
