# H12χ: Formalizing the Character Version of BHP Lemma 12

This repository contains research notes and Lean 4 source files for a formalization project around the non-principal Dirichlet-character version of Lemma 12 in Baker–Harman–Pintz (BHP), *The Difference Between Consecutive Primes, II*.

> **Status:** the project has not proved the H12χ main theorem. The current files formalize finite arithmetic, coefficient manipulations, support arguments, and parameter identities. The central analytic estimates and the complete assembly of the argument remain open.

## Why work on this?

BHP Lemma 12 is part of the analytic machinery used to study primes in short intervals, with coefficients built from sieve and Buchstab decompositions. The project asks whether the relevant estimate can be established in a form twisted by non-principal Dirichlet characters, with all hypotheses and reductions made explicit.

The motivation is twofold:

1. **Mathematical goal.** Understand and, if possible, prove the required character-twisted short-interval estimate with the coefficient structure and modulus range actually needed by the argument. Such estimates are relevant to controlling prime-distribution errors in arithmetic progressions and to the broader bounded-gaps/short-interval framework.
2. **Formalization goal.** Turn the finite and algebraic parts into machine-checked Lean proofs, so that coefficient identities, divisor bounds, parameter transfers, and character reductions are explicit and reusable. The formal work should make clear where literature results are invoked and where new analytic arguments are still needed.

The intended endpoint is a rigorously justified H12χ result under the exact hypotheses of the source argument—not merely matching exponent formulas, compiling isolated helper lemmas, or proving a simplified statement with different coefficient support.

## What the project is—and is not

The current repository is a **research snapshot**. It is not yet a complete Lean package and does not claim a proof of H12χ.

In particular:

- A Lean file compiling successfully establishes only the declarations in that file, under its imported axioms and dependencies.
- Proving finite coefficient identities or exponent inequalities does not establish the analytic mean-value estimates needed by BHP.
- A parameter match with another paper does not permit direct substitution unless the coefficient class, support, modulus range, and character hypotheses also match.
- Historical compile reports in the research notes were recorded during the project; they were not independently rerun as part of this upload.

## Current progress

The uploaded modules cover several supporting layers:

- finite combinatorial counting and divisor-function comparisons;
- Buchstab coefficient bounds and finite convolution/reindexing identities;
- coefficient envelopes for selected finite models of the BHP coefficients;
- real-exponent and parameter identities, including a comparison with Alweiss–Luo Lemma 5.9;
- support and conductor-related reductions for primitive and imprimitive characters.

The parameter comparison with Alweiss–Luo is useful, but it does **not** by itself close the argument. BHP type (2.4) and Alweiss–Luo's bounded-product-type inputs impose different prime-scale conditions; the needed input-structure bridge has not been proved.

See [the detailed progress and gap log](docs/H12chi-progress.md) for module-by-module notes, literature checks, and known Lean workflow issues.

## Main work still required

The research notes identify these central gaps:

1. **Coefficient restructuring.** Find a decomposition that handles the terms with a growing number of prime variables while preserving the exact support information and a usable divisor-function bound. This is a primary bottleneck.
2. **Character-twisted analytic estimates.** Establish the required versions of the relevant BHP/HWW mean-value estimates for the actual coefficient sequences. Existing finite/algebraic Lean modules do not prove these estimates.
3. **Perron and truncation control.** Complete the character-twisted Perron argument, including the fixed-parameter stratification, coefficient bounds, and all truncation errors.
4. **Assemble the short-interval transfer.** Sum uniformly over the Buchstab depth, auxiliary parameters, and dyadic ranges to obtain the final estimate required by the target lemma.
5. **Exceptional characters and moduli.** Handle the exceptional set and verify that the claimed bounds hold uniformly over the full modulus range.
6. **Check every hypothesis at the point of use.** In particular, distinguish primitive from imprimitive characters, verify coprimality only on the actual final coefficient support, and do not transfer roughness or bounded-product-type conditions to intermediate coefficients without proof.

The notes further flag that the reflection-principle branch in the cited analytic argument has not been shown to retain the necessary strength after adding a character twist.

## Repository layout

- `H12Chi/` — Lean source modules and a focused note on the Alweiss–Luo parameter comparison.
- `docs/H12chi-progress.md` — detailed project history, module index, proof caveats, and outstanding gaps.

The original archives did not contain the Lean project configuration (`lakefile`, Lean toolchain file, or dependency lockfile). The sources are therefore stored here, but the repository is not yet directly reproducible with a single `lake build` command.

## Scope boundaries

This project currently concerns the character version of BHP Lemma 12. It does not claim to settle the separate two-point (q) and (q+6) problem, nor to prove BHP Lemma 14. The exact theorem statement and all hypotheses must be documented before the work can be considered complete.

## References

- BHP, *The Difference Between Consecutive Primes, II* ([PDF](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)).
- Alweiss–Luo, *Bounded gaps between primes in short intervals* (used for a parameter comparison; applicability to the BHP coefficient class remains a separate issue).
- See the progress note for the other references recorded during the project.

## Contributing or continuing the proof

When adding a result:

- state precisely whether it is a proved Lean theorem, a hypothesis, a literature input, or an informal derivation;
- record the exact source lemma and verify all coefficient, support, modulus, and character conditions;
- keep analytic estimates separate from finite algebraic consequences;
- update the progress note when a proof gap is closed or a previous claim is corrected;
- do not describe H12χ as proved until the final theorem is established from the complete set of justified inputs.
