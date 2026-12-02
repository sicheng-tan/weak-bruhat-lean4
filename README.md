# weak-bruhat-lean4

A standalone, **zero-`sorry`**, **zero-`native_decide`** Lean 4 / Mathlib formalization of **rank symmetry, cyclotomic factorization, unimodality, and self-duality of weak Bruhat intervals** in Coxeter **Type $A_n$** (symmetric groups $\mathfrak{S}_n$) and **Type $B_n$** (hyperoctahedral groups $B_n$), motivated by Fan Wei's open problems on weak Bruhat intervals (*Electronic Journal of Combinatorics*, 2012) and the Type-$B$ generalization of Liu–Yu (*JCTA*, 2025).

## Verification Status

| Metric | Value |
| --- | --- |
| **Lean / Mathlib** | `leanprover/lean4:v4.35.0` / `mathlib4 @ v4.35.0` |
| **Lean Modules** | 29 files (`WeakBruhat.lean`, `WeakBruhat/PolyUnimodal.lean`, 23 Type-$A$ modules, 4 Type-$B$ modules) |
| **Lines of Lean 4** | 34,676 lines |
| **Theorems & Lemmas** | 855 machine-checked theorems & lemmas |
| **Trust Boundary** | **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 warnings**; axioms strictly `[propext, Classical.choice, Quot.sound]` |

---

## Highlights & Main Formalized Theorems

### 1. Coxeter Type $A_n$: Strict Hierarchy & Structural Laws
- **Fan Wei (2012) Splitting Theorem** ([`WeakBruhat/RankGen.lean`](WeakBruhat/RankGen.lean)):
  For every separable permutation $\pi \in \mathfrak{S}_n$,
  $$F(\Lambda_\pi, q)\,F(V_\pi, q) = [n]_q!,$$
  implying rank symmetry and $F(\Lambda_\pi, q) \mid [n]_q!$.
- **Master Permutation-Inflation Factorization Law** ([`WeakBruhat/Inflation.lean`](WeakBruhat/Inflation.lean)):
  Exact factorization `rankGenLower_inflatePerm` for arbitrary block inflations $\sigma[\tau_0, \dots, \tau_{k-1}]$, yielding general involution and reverse-complement involution rank-symmetry theorems.
- **Complete Sharp Hierarchy 26(a)/(b)/(c)** ([`WeakBruhat/StrictChain.lean`](WeakBruhat/StrictChain.lean)):
  Unified theorem `strict_hierarchy_26abc` proving all universal inclusions
  $$\mathrm{Separable} \subsetneq \bigl(F \mid [n]_q!\bigr) \subsetneq \mathrm{CyclotomicProduct} \subsetneq \mathrm{RankSymmetric}$$
  with exact threshold collapses at $n \le 4$ and explicit infinite strict separation families for every $n \ge 5$, $n \ge 7$, and $n \ge 6$ respectively, backed by two universal cyclotomic obstructions (`eval_neg_one_nonneg_of_isCyclotomicProduct` and the prime-degree obstruction `prime_le_natDegree_add_one_of_isCyclotomicProduct`).
- **Universal Poset Self-Duality Obstruction** ([`WeakBruhat/SelfDual.lean`](WeakBruhat/SelfDual.lean)):
  Exact rank-1$\leftrightarrow$rank-2 covering-edge formula and universal obstruction `adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`: any permutation whose lower weak Bruhat interval $[\mathrm{id}, \pi]_R$ is poset self-dual must have equal adjacent-position and adjacent-value descent counts.
- **Universal Separable-Core Spiral Invariance & Complete Resolution of All 7 Simple Orbits in $\mathfrak{S}_7$** ([`WeakBruhat/GenSpiralFamily.lean`](WeakBruhat/GenSpiralFamily.lean), [`WeakBruhat/SpiralFamily.lean`](WeakBruhat/SpiralFamily.lean), [`WeakBruhat/RhoFamily.lean`](WeakBruhat/RhoFamily.lean), [`WeakBruhat/EvenSpiralFamily.lean`](WeakBruhat/EvenSpiralFamily.lean), [`WeakBruhat/AlphaFamily.lean`](WeakBruhat/AlphaFamily.lean), [`WeakBruhat/MuFamily.lean`](WeakBruhat/MuFamily.lean), [`WeakBruhat/OrbitFour.lean`](WeakBruhat/OrbitFour.lean), [`WeakBruhat/OrbitFourInflation.lean`](WeakBruhat/OrbitFourInflation.lean)):
  - For **every** separable core $\tau \in \mathfrak{S}_m$ ($m \ge 1$), the $k$-layered spiral shell $\Sigma^k(\tau) \in \mathfrak{S}_{m+2k}$ satisfies `rankGenLower_genSpiralPerm`:
    $$F(\Lambda_{\Sigma^k(\tau)}, q) = F(\Lambda_\tau, q) \prod_{j=0}^{k-1} [m+2j+1]_q.$$
  - Infinite **simple, non-self-dual, rank-symmetric, rank-unimodal** families covering every $n \ge 7$ (both odd and even), including simple non-self-dual separations of `26(b) ⊊ 26(c)` ($\rho_k$) and `26(c) ⊊ 26(a)` ($\omega_4(m)$ with $F(-1) = 0$ evading the $P(-1) \ge 0$ obstruction).
- **Certified Disproof of Universal Lower-Interval Unimodality ($n = 12$)** ([`WeakBruhat/UnimodalRefutation.lean`](WeakBruhat/UnimodalRefutation.lean)):
  Kernel-verified disproof `not_allLowerIntervalUnimodalConjecture_12` via $\pi_{12} = (4,5,6,7,1,2,9,10,11,12,3,8)$ exhibiting the strict valley $[q^{10}, q^{11}, q^{12}] = (31, 30, 31)$.

### 2. Coxeter Type $B_n$ (Problem 26(d)): Splitting, Complete Sharp Hierarchy & Disproof
- **Type-$B$ Separating-Tree Splitting Theorem** ([`WeakBruhat/TypeB/Basic.lean`](WeakBruhat/TypeB/Basic.lean), [`WeakBruhat/TypeB/Separable.lean`](WeakBruhat/TypeB/Separable.lean)):
  For every signed permutation $w \in B_n$ realized by a Type-$B$ separating tree (`SeparatingTreeB n`),
  $$F(\Lambda_w, q)\,F(V_w, q) = W_{B_n}(q) = \prod_{k=1}^n [2k]_q,$$
  proved via Type-$B$ direct/skew sums and exact Pascal-recurrence cross-inversion polynomials (`rankGenB_mul_eq_poincareB_of_separatingTreeB`), together with centrally-symmetric `2413`/`3142`-avoidance (`isCSSeparableB_of_separatingTreeB`).
- **Complete Sharp Type-$B$ Hierarchy & $\Phi_2$-Quotient Obstruction** ([`WeakBruhat/TypeB/Hierarchy.lean`](WeakBruhat/TypeB/Hierarchy.lean)):
  - New universal cyclotomic obstruction `eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`: if $P(q) = (1+q)\,Q(q)$ is a cyclotomic product, then $Q(-1) \ge 0$ (catching $F(-1)=0$ counterexamples!).
  - Unified theorem `strict_hierarchy_26B` proving collapse at $n = 1$ and exact sharp separations for every higher rank:
    - $26_B(b) \subsetneq 26_B(c)$ for **all $n \ge 2$** (`chainZ m`);
    - $\mathrm{Splits}_B \subsetneq 26_B(b)$ for **all $n \ge 3$** (`nonSepDivY m`), plus `b3_polynomial_set_separation` showing that in $B_3$ the polynomial of $(3,-2,1)$ never occurs for any splitting element;
    - $26_B(c) \subsetneq 26_B(a)$ for **all $n \ge 4$** via the growing-degree rank-unimodal involution family `invFamilyI m` whose generating polynomial satisfies $F(-1) = 0$ yet fails the $\Phi_2$-quotient obstruction (`Q(-1) = -1 < 0`).
- **Certified Type-$B$ Disproof of Universal Lower-Interval Unimodality ($n = 9$)** ([`WeakBruhat/TypeB/UnimodalRefutation.lean`](WeakBruhat/TypeB/UnimodalRefutation.lean)):
  Kernel-verified disproof `not_allLowerIntervalUnimodalConjectureB_9` via the 210-element shifted-Young interval $\Lambda_{\mathrm{permB9}}$ (strict partition $(9,7,5,3)$), exhibiting the strict valley $[q^{16}, q^{17}, q^{18}] = (17, 16, 17)$ with zero `native_decide`.

---

## Quickstart

Ensure [`elan`](https://github.com/leanprover/elan) is installed, then fetch the precompiled Mathlib `v4.35.0` cache and build:

```bash
lake exe cache get
lake build WeakBruhat
```

### Axiom Audit

Run the bundled axiom-verification script covering 16 flagship theorems across Types $A_n$ and $B_n$:

```bash
lake env lean --stdin < scripts/check_axioms.lean
```

Every theorem prints only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Repository Layout

```text
.
├── WeakBruhat.lean                  # Root library import & module index
├── WeakBruhat/
│   ├── PolyUnimodal.lean            # Standalone palindromic & unimodal polynomial primitives
│   ├── Inversion.lean               # S_n inversion sets, length, w_0 reversal
│   ├── WeakOrder.lean               # Right weak Bruhat order, anti-isomorphism, duality
│   ├── Separable.lean               # 2413/3142-avoidance & Bose–Buss–Lubiw trees
│   ├── RankGen.lean                 # F(Λ_π, q), F(V_π, q), q-binomials, Fan Wei's theorems
│   ├── Inflation.lean               # Master permutation-inflation factorization law
│   ├── Necessary.lean               # [q^1], [q^2] formulas & 1st/2nd-order obstructions
│   ├── Conjecture.lean              # Closure laws, cancellation laws, no-go refutations
│   ├── Hierarchy.lean               # Universal inclusions, P(-1) ≥ 0 & prime-degree obstructions
│   ├── Family24153*.lean            # 1-param, mid-block, and 3-param master 24153 families
│   ├── StrictChain.lean             # Unified Type-A strict hierarchy theorem
│   ├── Unimodal.lean                # Stanley–Andrews convolution & unimodal infinite families
│   ├── UnimodalRefutation.lean      # Certified n = 12 Type-A non-unimodal counterexample
│   ├── SelfDual.lean                # Universal poset self-duality covering-edge obstruction
│   ├── SpiralFamily.lean            # Odd spiral family σ_k, r-slices, moments, telescoping sums
│   ├── GenSpiralFamily.lean         # Universal Separable-Core Spiral Invariance & genRhoPerm
│   ├── RhoFamily.lean               # Simple non-self-dual 26(b) ⊊ 26(c) family ρ_k
│   ├── EvenSpiralFamily.lean        # Even-length simple 26(b) family η_k (all n ≥ 7 coverage)
│   ├── AlphaFamily.lean             # Simple 26(b) family α_k (S_7 Orbit #1)
│   ├── MuFamily.lean                # Simple 26(b) family μ_k (S_7 Orbit #2)
│   ├── OrbitFour.lean               # S_7 Orbit #4 (2614753) non-cyclotomic simple core
│   ├── OrbitFourInflation.lean      # Infinite F(-1)=0 non-cyclotomic family ω_4(m)
│   └── TypeB/
│       ├── Basic.lean               # Hyperoctahedral group B_n, weak order, Poincaré poly
│       ├── Separable.lean           # Type-B separating trees & Problem 26(d) splitting theorem
│       ├── Hierarchy.lean           # Φ_2-quotient obstruction & complete sharp Type-B hierarchy
│       └── UnimodalRefutation.lean  # Certified n = 9 Type-B non-unimodal counterexample
├── docs/
│   └── MATHEMATICAL_RESULTS.md      # Detailed mathematical summary & theorem catalog (Chinese)
├── scripts/
│   └── check_axioms.lean            # Automated #print axioms audit for flagship theorems
├── .github/workflows/lean_action_ci.yml         # Continuous integration (build + sorry/axiom checks)
├── lakefile.toml
├── lean-toolchain
└── LICENSE                          # Apache-2.0
```

For a comprehensive mathematical overview, open problems, and theorem-by-theorem catalog, see [`docs/MATHEMATICAL_RESULTS.md`](docs/MATHEMATICAL_RESULTS.md).

## License

Released under the [Apache License 2.0](LICENSE).
