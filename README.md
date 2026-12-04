# H12χ — BHP Lemma 12 formalization

This public repository collects the H12χ research notes and standalone Lean modules supplied from two Gists.

## Layout

- `H12Chi/` — Lean 4 modules concerning finite combinatorics, coefficient bounds, parameter identities, and character-support reductions.
- `docs/H12chi-progress.md` — research status, module index, caveats, and outstanding analytic gaps.

## Scope

The Lean files formalize finite and algebraic components and parameter relations. They do **not** establish the analytic estimates needed for the H12χ main theorem. The main theorem remains unproved. Compilation claims in the research note are historical project records, not independently re-run for this upload.

The archive does not include the original Lean project configuration (`lakefile`, toolchain, or dependency lockfile), so the modules are provided as source files rather than a directly reproducible package.
