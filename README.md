# Noncommutative Matrix Multinomial Bounds, Spectral Majorization, and Exact Jordan-Split Sum-of-Squares Inequalities

[![Verification](https://github.com/syz51/matrix-multinomial-majorization-ncsos/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/matrix-multinomial-majorization-ncsos/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864983.svg)](https://doi.org/10.5281/zenodo.24864983)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--06--000007-2ea44f.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)
[![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/matrix-multinomial-majorization-ncsos.pdf)** · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24923392) · [Palomar Registry (`PALOMAR-2026-12-06-000007`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, 50 comparator-checked theorems verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/INDEX.md`](lean/INDEX.md)), and 60-digit FLINT / SymPy verification suite.

> **Companion Journal-Ready Split (Dec 2026):** For focused journal submission with complete self-contained proofs (and dropping unused textbook Section 4.2), this archival multi-part compendium (`v1.0.0`/`v1.1.0`, [`PALOMAR-2026-12-06-000007`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000007&version=1)) has been split into three standalone companion papers:
> - **Paper 1 (Matrix Multinomial & Schatten-Sₚ Majorization):** [`syz51/matrix-multinomial-schatten-majorization`](https://github.com/syz51/matrix-multinomial-schatten-majorization) · Zenodo Concept DOI [`10.5281/zenodo.24947251`](https://doi.org/10.5281/zenodo.24947251)
> - **Paper 2 (Zhang Higher-Order Binomial Majorization Obstruction):** [`syz51/zhang-binomial-majorization-obstruction`](https://github.com/syz51/zhang-binomial-majorization-obstruction) · Zenodo Concept DOI [`10.5281/zenodo.24947323`](https://doi.org/10.5281/zenodo.24947323)
> - **Paper 3 (Accretive Matrix Powers & Jordan-Split NC-SOS):** [`syz51/accretive-matrix-powers-jordan-ncsos`](https://github.com/syz51/accretive-matrix-powers-jordan-ncsos) · Zenodo Concept DOI [`10.5281/zenodo.24947344`](https://doi.org/10.5281/zenodo.24947344)

## Main Results

Motivated by recent noncommutative binomial and majorization results of Kumar–Meka (`arXiv:2611.33774v1`) and Zhang (*Linear Algebra Appl.* **755**, 2027, `doi:10.1016/j.laa.2026.10.036`), we establish four interconnected families of sharp matrix inequalities, structural counterexamples, and exact noncommutative sum-of-squares (NC-SOS) certificates for finite-dimensional complex matrices:

### 1. Sharp noncommutative matrix multinomial bounds and planar polygon law (Theorem 1)

For all complex positive semidefinite (PSD) matrices $`A, B, C`$ and $`A_0, A_1, A_2, A_3`$ of arbitrary dimension $`n \ge 1`$, the ordered quartic multinomial sums satisfy

$$\frac{8}{9} \mathrm{Re}\mathrm{tr}\!\left((A+B+C)^4\right) \le M_3^{\mathrm{ord}}(A, B, C), \qquad \frac{13}{16} \mathrm{Re}\mathrm{tr}\!\left((A_0+A_1+A_2+A_3)^4\right) \le M_4^{\mathrm{ord}}(A_0, A_1, A_2, A_3),$$

attained sharply by the Mercedes-Benz qubit POVM ($`m = 3`$) and the planar 4-gon POVM ($`m = 4`$, proved via an exact 11-orbit / 33-norm integer NC-SOS identity). For every integer $`m \ge 3`$, the regular planar $`m`$ vertex rank 1 PSD POVM $`A_r = \frac{1}{m}\bigl(\begin{smallmatrix} 1 & \bar{\zeta}_m^r \\ \zeta_m^r & 1 \end{smallmatrix}\bigr)`$ satisfies $`\sum_{r=0}^{m-1} A_r = I_2`$ and the exact law

$$M_m^{\mathrm{ord}}(A_0, \dots, A_{m-1}) = 2 - \frac{6}{m^2}\cot^2\!\left(\frac{\pi}{m}\right) = \left(1 - \frac{3}{m^2}\cot^2\!\left(\frac{\pi}{m}\right)\right)\mathrm{tr}(S^4).$$

### 2. Full Schatten $`S_p`$ contraction parallelogram and universal Ky Fan Hermitian sandwich majorization (Theorem 2)

For every PSD matrix $`S`$ and Hermitian $`H`$ obeying $`-S \preceq H \preceq S`$, every Ky Fan norm ($`1 \le k \le n`$) and every Schatten norm ($`1 \le p < \infty`$) satisfy

$$\lVert S^2 - 2H^2 \rVert_{(k)} \le \lVert S^2 \rVert_{(k)}, \qquad \lVert S^2 - 2H^2 \rVert_{S_p}^p \le \lVert S^2 \rVert_{S_p}^p.$$

Applied to a $`2n \times 2n`$ block sandwich with McCarthy–Clarkson interpolation, this yields the full Schatten $`S_p`$ ($`1 \le p \le \infty`$) contraction parallelogram for $`W = S^{1/2} T S^{1/2}`$ ($`I - T T^{\ast} \succeq 0`$), $`P = W^{\ast} W`$, $`Q = W W^{\ast}`$, together with entrywise spectral mirror bounds and sharp boundary counterexamples for unsymmetrized terms ($`p \in \{1, 2, 3, 4\}`$), odd/higher powers ($`k \in \{1, 3, 4\}`$), and $`d = 3`$ Cayley-unitary conjugations.

### 3. Resolution of Zhang's conjectures and trace-majorization separation (Theorem 3)

At $`d = 2`$, we settle Zhang Conjecture 5.5 for the symmetric binomial operator $`R_k(A, B)`$: $`(A+B)^{2n} \prec_w R_{2n}(A, B)`$ holds unconditionally for all $`n \ge 0`$, while for noncommuting $`A, B`$ ($`AB \neq BA`$) and odd $`2n + 1 \ge 5`$, $`(A+B)^{2n+1} \prec_w R_{2n+1}(A, B)`$ holds if and only if $`\mathrm{tr}(A+B) \ge 0`$ (sharpening Kumar–Meka's odd-degree example, while noting that $`\mathrm{tr}(A+B) \ge 0`$ is specific to $`d = 2`$ and fails on roughly 18–19% of random $`3 \times 3`$ Hermitian pairs with $`\mathrm{tr}(A+B) \ge 0`$ at $`k = 5`$; commuting pairs give equality at every degree). We show that Kumar–Meka's fourth-order trace inequality ($`f^{(4)} > 0`$, Theorem 9) does not lift to weak majorization even for $`2 \times 2`$ anticommuting Pauli matrices, and exhibit an explicit $`3 \times 3`$ strictly positive definite pair with simple-spectrum $`A + B = \mathrm{diag}(6, 299/50, 2)`$ ruling out the higher-degree ($`k = 5, 6`$) extension of Zhang's double-commutator-plus-SOS decomposition template (Proposition 5.1 and Theorem 5.3, eq. 5.1; on that exact pair, weak majorization $`\lambda(H^k) \prec_w \lambda(R_k)`$ still holds strictly for $`k = 5, 6, 7`$). For completeness, Section 4 (Propositions 8–9) also formalizes from Mathlib the classical Araki–Lieb–Thirring / Ky Fan exponential majorization chain $`\lambda(e^{A+B}) \prec_{\log} \lambda(e^{A/2} e^B e^{A/2}) \prec \lambda((e^A e^B + e^B e^A)/2)`$.

### 4. Shifted quartic bypass and exact Jordan-split NC-SOS hierarchy (Theorem 4)

We prove a 5-line shifted quartic bypass for semibounded $`A \succeq -c I`$ with zero-slack $`2 \times 2`$ attainment, and show via a supporting nilpotent real-part barrier (Lemma 10: $`U^r = 0`$, $`I + U + U^{\ast} \succeq 0 \implies I + U + U^{\ast} \preceq r I`$, sharp on the strictly upper-triangular all-ones matrix $`U_r`$) why $`A \succeq 0`$ is indispensable for $`r \ge 3`$. Splitting $`B = P - M`$ ($`P, M \succeq 0`$, $`PM = MP = 0`$) breaks the provable $`23/48`$ unsplit degree 6 NC-SOS dual wall and yields, for all $`n \ge 1`$, $`A \succeq 0`$, and Hermitian $`B`$:

$$c_3^{\ast} \mathrm{Re}\mathrm{tr}(A^6) \le \lVert (A + iB)^3 \rVert_F^2 \quad \left(c_3^{\ast} = \frac{73 - 13\sqrt{13}}{54}\right), \qquad \frac{831}{10000} \mathrm{Re}\mathrm{tr}(A^8) \le \lVert (A + iB)^4 \rVert_F^2, \qquad \frac{69}{10000} \mathrm{Re}\mathrm{tr}(A^{10}) \le \lVert (A + iB)^5 \rVert_F^2,$$

with exact $`2 \times 2`$ attainment of $`c_3^{\ast}`$, near-sharp all-dimension octic (within 0.1% of the $`3 \times 3`$ witness `0.083182`) and decic (within 8.5% of the $`3 \times 3`$ witness `0.007538`) bounds, an unconstrained octic $`n = 3 < n = 2`$ strict dimension drop (`< 832/10000` vs. `> 877/10000` over all nonzero $`2 \times 2`$ PSD $`A`$ and arbitrary Hermitian $`B`$), and indefinite nilpotent $`U_3, U_4`$ counterexamples proving $`A \succeq 0`$ is load-bearing. (For the $`23/48`$ unsplit sextic ceiling, Lean formalizes weak duality over the four real symmetry-adapted word bases while the complex-to-real symmetry reduction is presented in prose; see [`lean/DEPARTURES.md`](lean/DEPARTURES.md), Item 4.)

## Five-Kernel, Three-Language Verification Architecture

Zero lines of our own Python or shell scripts belong in CI's Trusted Computing Base. [`.github/workflows/verify.yml`](.github/workflows/verify.yml) verifies all **50 theorem declarations** across four parallel sharded comparator configs (`comparator-multinomial.json`, `comparator-schatten.json`, `comparator-majorization.json`, `comparator-ncsos.json`) plus [`lean/Headline.lean`](lean/Headline.lean) using **five independent Lean 4 kernels in three programming languages**:

| Kernel | Language | Tool & Verification Mode |
| :--- | :--- | :--- |
| **Kernel 1** | C++ | Built-in `bwrap`-sandboxed `lake comparator --config comparator-*.json` + `lake build --wfail` + `leanchecker` + `leanchecker-paranoid` |
| **Kernel 2** | Rust | `ammkrn/nanoda_lib` (`nanoda_bin`) inside sandboxed `lake comparator` (all 4 shards) |
| **Kernel 3** | Rust | `leanprover/con-ron` (`--verified` Aeneas-verified Rust port of `con-leche`) on SHA-256-checked `Solution*.ndjson` |
| **Kernel 4** | Lean | `leanprover/con-leche` (`--verified` Lean FRO checker with machine-checked consistency proof) on `Solution*.ndjson` |
| **Kernel 5** | Lean | `digama0/lean4lean` (`lean4lean --fresh Headline`, single-threaded full transitive closure replay) |

## Repository Layout

```text
matrix-multinomial-majorization-ncsos/
├── .github/workflows/verify.yml        # 5-kernel 3-language sharded CI + FLINT/SymPy + Tectonic
├── .zenodo.json                        # Preprint metadata & creator ORCID
├── CITATION.cff                        # Citation metadata
├── LICENSE                             # MIT (code/Lean) / CC BY 4.0 (manuscript) / Apache-2.0 notice
├── REFERENCES.md                       # Primary-source verification & prior-art log
├── paper/
│   ├── matrix-multinomial-majorization-ncsos.tex
│   ├── references.bib
│   └── matrix-multinomial-majorization-ncsos.pdf
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                   # autoImplicit = false, pinned Mathlib v4.36.0
│   ├── lake-manifest.json
│   ├── comparator-{multinomial,schatten,majorization,ncsos}.json
│   ├── README.md                       # Audit guide & module summary
│   ├── INDEX.md                        # 1-to-1 PDF theorem-number to Lean declaration map
│   ├── DEPARTURES.md                   # Paper-vs-Lean modeling differences
│   ├── Headline.lean                   # 5-minute raw-Mathlib referee showcase
│   ├── Statement{,Multinomial,Schatten,Majorization,NCSOS}.lean
│   ├── Solution{,Multinomial,Schatten,Majorization,NCSOS}.lean
│   └── MatrixInequalities/
│       ├── Defs.lean                   # Core definitions shared with Statement*.lean
│       ├── FormalMath/                 # Apache-2.0 exterior/compound & von Neumann support
│       ├── LibOp/ & LibF/              # Schatten norms, Clarkson, Douglas, Lie-Trotter, sandwich
│       ├── *.lean                      # Zero-sorry proof modules for all 4 pillars
│       └── VerifyAxioms.lean           # #print axioms audit on all 50 + 5 headline theorems
└── scripts/
    ├── pyproject.toml
    ├── uv.lock
    └── verify_flint.py                 # 60-digit FLINT/Arb & exact SymPy cross-checks
```

## Quick Local Reproduction

```bash
# 1. Lean 4 build, kernel replay, and axiom audit
cd lean
lake exe cache get
lake build --wfail MatrixInequalities Solution Headline
lake env leanchecker Solution Headline
lake env lean MatrixInequalities/VerifyAxioms.lean

# 2. 60-digit FLINT/Arb & exact SymPy verification suite
cd ../scripts
uv run python verify_flint.py
```

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed above (modulo the representational conventions logged in [`lean/DEPARTURES.md`](lean/DEPARTURES.md)), whose exact theorem statements can be audited directly in the companion Lean 4 specification files ([`lean/MatrixInequalities/Defs.lean`](lean/MatrixInequalities/Defs.lean), the four sharded `lean/Statement*.lean` files indexed in [`lean/INDEX.md`](lean/INDEX.md), and [`lean/Headline.lean`](lean/Headline.lean)).
