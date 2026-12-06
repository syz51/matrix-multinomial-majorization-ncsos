# Lean 4 Formalization Audit Guide (`lean/README.md`)

This directory contains the self-contained Lean 4 formalization (`leanprover/lean4:v4.36.0`, pinned Mathlib `v4.36.0`, `autoImplicit = false`, zero `sorry`, zero custom axioms) of every numbered theorem, proposition, and lemma in [`paper/matrix-multinomial-majorization-ncsos.pdf`](../paper/matrix-multinomial-majorization-ncsos.pdf).

## Where to Start Auditing

1. **Five-Minute Raw-Mathlib Showcase ([`Headline.lean`](Headline.lean)):** Five flagship theorems stated exclusively in standard Mathlib primitives (`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Real.sqrt`, `IsHermitian.eigenvalues₀`) with zero custom wrapper definitions in the statements.
2. **Core Definitions ([`MatrixInequalities/Defs.lean`](MatrixInequalities/Defs.lean)):** Minimal human-auditable definitions (`frobSq`, `trinomialQuarticSum`, `multinomial4QuarticSum`, `orderedQuarticMultinomialSum`, `mgonMatrix`, `symmBinomialOpC`, `weakMaj2`, `omega3`, `psdSqrt`, `upperOnesMatrix`).
3. **Proof-Free Theorem Specifications (`Statement*.lean`):** Four disjoint proof-free specification files paired against their corresponding zero-`sorry` proof bundles (`Solution*.lean`) via `comparator-*.json`:
   - [`StatementMultinomial.lean`](StatementMultinomial.lean) (`comparator-multinomial.json`, 8 theorems): Pillar 1 (8/9 trinomial, 13/16 four-matrix multinomial, Douglas factorization, planar polygon law for every $`m \ge 3`$).
   - [`StatementSchatten.lean`](StatementSchatten.lean) (`comparator-schatten.json`, 13 theorems): Pillar 2 (standalone Lemma 6 block-cancellation bound, universal Ky Fan Hermitian sandwich majorization, full Schatten $`S_p`$ contraction parallelogram, spectral mirror, and boundary counterexamples).
   - [`StatementMajorization.lean`](StatementMajorization.lean) (`comparator-majorization.json`, 12 theorems): Pillar 3 (full $`d = 2`$ resolution of Zhang Conj. 5.5, $`f^{(4)} > 0`$ separation, basis-free Lemma 2.3, $`3 \times 3`$ SPD obstruction ruling out the $`k = 5, 6`$ extension of Zhang's eq. (5.1) decomposition template, plus formalization of the classical dyadic Cordes/ALT sandwich and Araki–Lieb–Thirring / Ky Fan exponential majorization chain for completeness).
   - [`StatementNCSOS.lean`](StatementNCSOS.lean) (`comparator-ncsos.json`, 17 theorems, zero `LibOp`/`LibF` imports): Pillar 4 (supporting all-order nilpotent barrier and sharpness for every $`r \ge 1`$, shifted quartic bypass + exact zero-slack PSD sharpness, exact $`c_3^{\ast} = (73 - 13\sqrt{13})/54`$ sextic Jordan-split NC-SOS + $`23/48`$ unsplit dual wall and formal weak-duality impossibility, octic $`5/64`$ and $`831/10000`$, decic $`69/10000`$, unconstrained $`n = 3 < 2`$ octic separation, and indefinite $`U_3, U_4`$ counterexamples).
4. **Full Correspondence & Departures:** See [`INDEX.md`](INDEX.md) for the 1-to-1 PDF-to-Lean map and [`DEPARTURES.md`](DEPARTURES.md) for every subtle modeling choice.

## Third-Party Support Attribution

The exterior-power / compound-matrix (`QL.compound`) and von Neumann trace helper modules under [`MatrixInequalities/FormalMath/`](MatrixInequalities/FormalMath/) are ported under the Apache License 2.0 from `anthropics/formal-math` (commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`) and preserve their original copyright and SPDX headers. All theorems, proofs, and certificates in Pillars 1–4 are verified directly from standard Mathlib axioms `[propext, Classical.choice, Quot.sound]`.
