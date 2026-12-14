# weak-bruhat-lean4

A standalone, **zero-`sorry`**, **zero-`native_decide`** Lean 4 / Mathlib formalization of **rank symmetry, cyclotomic factorization, unimodality, and self-duality of weak Bruhat intervals** in Coxeter **Type $A_n$** (symmetric groups $\mathfrak{S}_n$) and **Type $B_n$** (hyperoctahedral groups $B_n$), motivated by Fan Wei's open problems on weak Bruhat intervals (*European Journal of Combinatorics*, 2012) and the Type-$B$ generalization of Liu–Yu (*JCTA*, 2025).

## Verification Status

| Metric | Value |
| --- | --- |
| **Lean / Mathlib** | `leanprover/lean4:v4.35.0` / `mathlib4 @ v4.35.0` |
| **Lean Modules** | 52 files including the root module and 22 modules under `TypeB/` |
| **Lines of Lean 4** | 39,025 lines |
| **Theorems & Lemmas** | 1,181 machine-checked theorems & lemmas |
| **Trust Boundary** | **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 warnings** (`--wfail`). The 32 flagship `#print axioms` checks and the full-library `Lean.collectAxioms` audit allow only `[propext, Classical.choice, Quot.sound]` |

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
- **Universal Poset Self-Duality Obstructions** ([`WeakBruhat/SelfDual.lean`](WeakBruhat/SelfDual.lean)):
  Exact rank-1$\leftrightarrow$rank-2 covering-edge formula and universal obstruction `adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`, together with the strictly stronger **Refined Rank-1 Atom Up-Degree Profile Obstruction** `valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval` (showing self-dual lower intervals preserve the entire multiset of rank-1 atom up-degrees, resolving tie cases such as $\mu_1$ and $\alpha_2$).
- **Universal Separable-Core Spiral Invariance & Complete Resolution of All 7 Simple Orbits in $\mathfrak{S}_7$** ([`WeakBruhat/GenSpiralFamily.lean`](WeakBruhat/GenSpiralFamily.lean), [`WeakBruhat/SpiralFamily.lean`](WeakBruhat/SpiralFamily.lean), [`WeakBruhat/RhoFamily.lean`](WeakBruhat/RhoFamily.lean), [`WeakBruhat/EvenSpiralFamily.lean`](WeakBruhat/EvenSpiralFamily.lean), [`WeakBruhat/AlphaFamily.lean`](WeakBruhat/AlphaFamily.lean), [`WeakBruhat/MuFamily.lean`](WeakBruhat/MuFamily.lean), [`WeakBruhat/OrbitFour.lean`](WeakBruhat/OrbitFour.lean), [`WeakBruhat/OrbitFourInflation.lean`](WeakBruhat/OrbitFourInflation.lean)):
  - Universal theorem `not_isSeparable_of_isSimple`: every simple permutation of size $n \ge 4$ is non-separable.
  - For **every** separable core $\tau \in \mathfrak{S}_k$, the generalized spiral shell `genSpiralPerm τ` ($\in \mathfrak{S}_{2k+1}$) satisfies exact $\tau$-invariance `rankGenLower_genSpiralPerm`:
    $$F(\Lambda_{\mathrm{genSpiralPerm}(\tau)}, q) = \prod_{j=1}^{k} [2j]_q,$$
    and `genRhoPerm τ` ($\in \mathfrak{S}_{2k+3}$) satisfies $F(\Lambda_{\mathrm{genRhoPerm}(\tau)}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q$, uniformly certifying Orbits #5 (`2635174`) and #6 (`3746152`) with complete structural properties (`IsSimple`, `¬ IsSeparable`, `¬ Involution`, `¬ RCInvolution`, `¬ IsSelfDualLowerInterval`).
  - Infinite **simple, non-self-dual, rank-symmetric, rank-unimodal** families covering every $n \ge 7$ (both odd and even), including `not_isSelfDualLowerInterval_muPerm` and `not_isSelfDualLowerInterval_alphaPerm` for all $k \ge 1$ as well as simple non-self-dual separation of `26(b) ⊊ 26(c)` ($\rho_k$).
  - For Orbit #4 (`2614753`, simple non-cyclotomic core at $n=7$), its block inflation $\omega_4(m) = \mathrm{perm2614753}[\mathrm{id}_1,\mathrm{id}_1,\mathrm{id}_1,\mathrm{id}_{m+1},\mathrm{id}_1,\mathrm{id}_1,\mathrm{id}_1] \in \mathfrak{S}_{m+7}$ (`omega4Perm_eq_inflateIdPerm`, simple at $m=0$ and non-simple inflation for $m \ge 1$) is non-self-dual, rank-symmetric, rank-unimodal with $F(-1) = 0$, and **unconditionally non-cyclotomic for infinitely many $m$** (`exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`).
- **Certified Disproof of Universal Lower-Interval Unimodality ($n = 12$)** ([`WeakBruhat/UnimodalRefutation.lean`](WeakBruhat/UnimodalRefutation.lean)):
  Kernel-verified disproof `not_allLowerIntervalUnimodalConjecture_12` via $\pi_{12} = (4,5,6,7,1,2,9,10,11,12,3,8)$ exhibiting the strict valley $[q^{10}, q^{11}, q^{12}] = (31, 30, 31)$.

### 2. Coxeter Type $B_n$ (Problem 26(d)): Splitting, Complete Sharp Hierarchy & Disproof
- **Type-$B$ Separating-Tree Splitting Theorem** ([`WeakBruhat/TypeB/Basic.lean`](WeakBruhat/TypeB/Basic.lean), [`WeakBruhat/TypeB/Separable.lean`](WeakBruhat/TypeB/Separable.lean)):
  For every signed permutation $w \in B_n$ realized by a Type-$B$ separating tree (`SeparatingTreeB n`),
  $$F(\Lambda_w, q)\,F(V_w, q) = W_{B_n}(q) = \prod_{k=1}^n [2k]_q,$$
  proved via Type-$B$ direct/skew sums and exact Pascal-recurrence cross-inversion polynomials (`rankGenB_mul_eq_poincareB_of_separatingTreeB`), together with centrally-symmetric `2413`/`3142`-avoidance (`isCSSeparableB_of_separatingTreeB`).
- **Complete Sharp Type-$B$ Hierarchy & $\Phi_2$-Quotient Obstruction** ([`WeakBruhat/TypeB/Hierarchy.lean`](WeakBruhat/TypeB/Hierarchy.lean)):
  - New universal cyclotomic obstruction `eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`: if $P(q) = (1+q)\,Q(q)$ is a cyclotomic product, then $Q(-1) \ge 0$ (catching $F(-1)=0$ counterexamples!).
  - Exact small-rank classification at $n = 0, 1, 2$ (`hierarchyB_collapse_zero`, `hierarchyB_collapse_one`, and `hierarchyB_two_exact`: all 8 elements of $B_2$ are cyclotomic and rank-symmetric, with 6 tree-separable vs. $Z_0, Z_0^{-1}$ failing `DividesPoincareB`) and unified theorem `strict_hierarchy_26B` proving sharp separations for every higher rank:
    - $26_B(b) \subsetneq 26_B(c)$ for **all $n \ge 2$** (`chainZ m`);
    - $\mathrm{Splits}_B \subsetneq 26_B(b)$ for **all $n \ge 3$** (`nonSepDivY m`), plus `b3_polynomial_set_separation` proving that **no** splitting element $u \in B_3$ realizes the polynomial $[3]_q(1+q^2)$ of `permB3PolySep = (3,-2,1)`;
    - $26_B(c) \subsetneq 26_B(a)$ for **all $n \ge 4$** via the growing-degree rank-unimodal involution family `invFamilyI m` whose generating polynomial satisfies $F(-1) = 0$ yet fails the $\Phi_2$-quotient obstruction ($Q_m(-1) = -(m^2 + 3m + 1) < 0$).
- **[Two sharp unimodality thresholds for signed weak intervals](docs/UNIMODALITY_THRESHOLDS.md)**. Every nonempty weak interval in $B_n$ is unimodal exactly when $n \le 5$. Every rank-symmetric one is unimodal exactly when $n \le 7$.
  The first asymmetric counterexample occurs in $B_6$, with coefficients $9,8,9$. A signed involution in $B_8$ gives a symmetric interval with central coefficients $19,18,19$. Both examples persist at all higher ranks. The [shifted Young interval in $B_9$](WeakBruhat/TypeB/UnimodalRefutation.lean) gives another counterexample.

---

## Quickstart

Ensure [`elan`](https://github.com/leanprover/elan) is installed, then fetch the precompiled Mathlib `v4.35.0` cache and build:

```bash
lake exe cache get
lake build WeakBruhat
```

The default build includes the checks in $B_5$ and $B_7$. The [proof guide](docs/UNIMODALITY_THRESHOLDS.md#checking-the-proofs) lists the smaller targets for reviewing just the two counterexamples.

### Axiom Audit

Run the 32 named axiom checks and the `Lean.collectAxioms` scan over all theorems in the 52 library modules.

```bash
lake env lean --stdin < scripts/check_axioms.lean
```

Every theorem in the library depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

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
│   ├── Intervals.lean               # Rank-preserving translation of signed weak intervals
│   ├── UnimodalRefutation.lean      # Certified n = 12 Type-A non-unimodal counterexample
│   ├── SelfDual.lean                # Universal poset self-duality obstructions (covering-edge & rank-1 profile)
│   ├── SpiralFamily.lean            # IsSimple → ¬IsSeparable, spiral σ_k, r-slices, moments, telescoping sums
│   ├── GenSpiralFamily.lean         # Universal Separable-Core Spiral Invariance, genRhoPerm, Orbit #5/#6
│   ├── RhoFamily.lean               # Simple non-self-dual 26(b) ⊊ 26(c) family ρ_k
│   ├── EvenSpiralFamily.lean        # Even-length simple 26(b) family η_k (all n ≥ 7 coverage)
│   ├── AlphaFamily.lean             # Simple non-self-dual 26(b) family α_k (S_7 Orbit #1, all k ≥ 1)
│   ├── MuFamily.lean                # Simple non-self-dual 26(b) family μ_k (S_7 Orbit #2, all k ≥ 1)
│   ├── OrbitFour.lean               # S_7 Orbit #4 (2614753) non-cyclotomic simple core
│   ├── OrbitFourInflation.lean      # Block-inflated ω_4(m) & unconditional infinite non-cyclotomicity
│   └── TypeB/
│       ├── Basic.lean               # Hyperoctahedral group B_n, weak order, Poincaré poly
│       ├── Separable.lean           # Type-B separating trees & Problem 26(d) splitting theorem
│       ├── Hierarchy.lean           # Φ_2-quotient obstruction, B_0/B_1/B_2 collapse & Type-B hierarchy
│       ├── UnimodalThreshold.lean   # First failure in B₆ for all and asymmetric intervals
│       ├── RankSymUnimodalSeven.lean  # First failure in B₈ under rank symmetry
│       └── UnimodalRefutation.lean  # Certified n = 9 Type-B non-unimodal counterexample
├── docs/
│   ├── UNIMODALITY_THRESHOLDS.md    # Signed interval proofs and verification targets
│   └── MATHEMATICAL_RESULTS.md      # Detailed mathematical summary & theorem catalog (Chinese)
├── scripts/
│   └── check_axioms.lean            # Automated 32-theorem #print axioms + full-library collectAxioms audit
├── .github/workflows/lean_action_ci.yml         # CI (zero-warning build + forbidden-construct + axiom audits)
├── lakefile.toml
├── lean-toolchain
└── LICENSE                          # Apache-2.0
```

For a comprehensive mathematical overview, open problems, and theorem-by-theorem catalog, see [`docs/MATHEMATICAL_RESULTS.md`](docs/MATHEMATICAL_RESULTS.md).

## License

Released under the [Apache License 2.0](LICENSE).
