/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.PolyUnimodal
public import WeakBruhat.Inversion
public import WeakBruhat.WeakOrder
public import WeakBruhat.Separable
public import WeakBruhat.RankGen
public import WeakBruhat.Inflation
public import WeakBruhat.Necessary
public import WeakBruhat.Conjecture
public import WeakBruhat.Family24153
public import WeakBruhat.Hierarchy
public import WeakBruhat.Family24153Mid
public import WeakBruhat.Family24153Master
public import WeakBruhat.StrictChain
public import WeakBruhat.Unimodal
public import WeakBruhat.SelfDual
public import WeakBruhat.SpiralFamily
public import WeakBruhat.RhoFamily
public import WeakBruhat.EvenSpiralFamily
public import WeakBruhat.AlphaFamily
public import WeakBruhat.OrbitFour
public import WeakBruhat.UnimodalRefutation
public import WeakBruhat.GenSpiralFamily
public import WeakBruhat.MuFamily
public import WeakBruhat.OrbitFourInflation
public import WeakBruhat.TypeB.Basic
public import WeakBruhat.TypeB.Separable
public import WeakBruhat.TypeB.Hierarchy
public import WeakBruhat.TypeB.UnimodalRefutation
public import WeakBruhat.TypeB.RankSymUnimodalSeven

/-!
# Weak Bruhat Intervals in Lean 4 (Coxeter Types A and B)

Zero-`sorry` Lean 4 formalization for Problem 26 (F. Wei, Eur. J. Combin. 2012):

* `WeakBruhat/PolyUnimodal.lean` — standalone palindromic & unimodal sequence/polynomial primitives (`FlagMajor` namespace).
* `WeakBruhat/Inversion.lean` — `invSet`, `length`, true `reversePerm` (`w₀`), extensionality,
  inversion/conjugation invariance, and complement formula `ℓ(π w₀) = n.choose 2 - ℓ(π)`.
* `WeakBruhat/WeakOrder.lean` — `≤ᵂ`, bounded partial order, canonical anti-isomorphism
  `[id, π]_R^op ≅ [id, π⁻¹]_R`, `w₀`-conjugation automorphism, and upper/lower duality.
* `WeakBruhat/Separable.lean` — pattern avoidance `2413`/`3142`, direct/skew sums,
  separating trees, and the Bose–Buss–Lubiw decomposition theorem (`exists_separatingTree`).
* `WeakBruhat/RankGen.lean` — `F(Λ_π, q)`, shifted `F(V_π, q)`, `(F(Λ_π)).reverse = F(Λ_{π⁻¹})`,
  `q`-binomial cross-inversion polynomials, direct/skew sum product formulas, and
  Fan Wei's main theorems (`rankGen_mul_eq_qFact_of_separable`, `isRankSymmetric_of_separable`,
  `rankGenLower_dvd_qFact_of_separable`).
* `WeakBruhat/Inflation.lean` — general permutation inflation `σ[τ_0, ..., τ_{k-1}]`,
  the **Master Substitution Factorization Law** (`rankGenLower_inflatePerm`), and
  symmetric-orbit involution / rc-involution inflation theorems.
* `WeakBruhat/Necessary.lean` — exact closed-form formulas for `[q^1]` and `[q^2]` of
  `F(Λ_π, q)` and the 1st-order (`des(π) = des(π⁻¹)`) & 2nd-order (`inv₂(π) = inv₂(π⁻¹)`)
  necessary conditions for rank symmetry.
* `WeakBruhat/Conjecture.lean` — certified sufficient families (separable, involutions,
  rc-involutions, direct/skew sum closure, cancellation laws `τ ⊕ τ⁻¹` & `τ ⊖ τ⁻¹`),
  certified no-go theorems & refutations (`35142`, `24153` non-heredity, `n = 8` non-closure on
  direct/skew summands, `24153` refutation of `DividesQFact ↔ IsSeparable`), and clean open-problem
  statements.
* `WeakBruhat/Family24153.lean` — exact closed-form `F(Λ_{24153[1,1,1,1,τ]}, q) = [m+1]_q [m+3]_q F(Λ_τ, q)`
  yielding simultaneous infinite non-separable families for Problems 26(a), 26(b), and 26(c).
* `WeakBruhat/Hierarchy.lean` — universal inclusion chain `IsSeparable → DividesQFact → IsCyclotomicProduct → IsRankSymmetric`,
  universal necessary condition `IsCyclotomicProduct p → p(-1) ≥ 0`, and the **Universal Prime-Degree
  Cyclotomic Obstruction** `prime_le_natDegree_add_one_of_isCyclotomicProduct`.
* `WeakBruhat/Family24153Mid.lean` — infinite non-cyclotomic rc-involution family `24153[1, id_b, 1, 1, 1]`
  (`omega24153Mid_eq_inflateIdPerm`) with `F(-1) = -⌊b/2⌋`, proving sharp separation `26(c) ⊊ 26(a)` for all `n ≥ 6`.
* `WeakBruhat/Family24153Master.lean` — full 3-parameter master formula
  `[k'+2]_q · F(Λ_{ω(k',a,c)}, q) = qBinom a (k'+1) · qBinom c (k'+1) · [a+c+k'+2]_q`
  (`omega24153KAC_eq_inflateIdPerm`), cyclotomic membership for all `(k', a, c)`, and sharp separation `26(b) ⊊ 26(c)` for all `n ≥ 7`.
* `WeakBruhat/StrictChain.lean` — unified flagship theorem `strict_hierarchy_26abc` combining all
  universal inclusions, all three sharp infinite strict separations (`n ≥ 5, 7, 6`), and the `n ≤ 4` collapse.
* `WeakBruhat/Unimodal.lean` — Stanley–Andrews convolution theorem (`symmetricUnimodalPoly_mul`),
  direct-sum closure of `IsRankSymmetricUnimodal`, and unimodality of `omega24153`,
  `inflate24153Last`, and the non-cyclotomic family `omega24153Mid`.
* `WeakBruhat/SelfDual.lean` — exact rank-1↔rank-2 covering-edge formula
  `rank12CoverCount π + adjValDescentCount π = 2 * (valDescentCount π).choose 2 + valInv2Count π`,
  the poset self-duality obstruction `adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`, and the
  **Refined Rank-1 Atom Up-Degree Profile Obstruction** `valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval`.
* `WeakBruhat/SpiralFamily.lean` — universal `not_isSeparable_of_isSimple` (`n ≥ 4`) and infinite simple spiral family `σ_k = (2,4,...,2k,1,2k+1,...,3) ∈ S_{2k+1}`
  with `F(Λ_{σ_k}, q) = ∏_{j=1}^k [2j]_q`, refined `r`-slice generating function `rankGenLower_spiralPerm_posZero_eq`,
  1st/2nd moment identities (`spiralMoment1`, `spiralMoment2`), and algebraic telescoping sums
  (`etaSum_eq_prod_qInt`, `rhoSum_eq_prod_qInt`, `alphaSum_eq_prod_qInt`).
* `WeakBruhat/RhoFamily.lean` — infinite simple non-self-dual family `ρ_k ∈ S_{2k+3}` generalizing
  `S_7` Orbits #6/#7 (`4627513`), with `F(Λ_{ρ_k}, q) = [2k+2]_q ∏_{j<k} [2j+4]_q`, proving
  **simple non-self-dual separation `26(b) ⊊ 26(c)`** for every `k ≥ 2` via `Φ_{2k+2}²` multiplicity (`isSimple_rhoPerm`, `not_isSeparable_rhoPerm`).
* `WeakBruhat/EvenSpiralFamily.lean` — infinite even-length simple non-self-dual family `η_k ∈ S_{2k+4}`
  generalizing both `S_8` simple `26(b)` orbits (`25713864`, `27361485`), with
  `F(Λ_{η_k}, q) = [2k+2]_q ∏_{j<k} [2j+3]_q`, upgrading simple non-self-dual `26(b)` unimodality
  to **EVERY `n ≥ 7` (both odd and even)** (`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven`).
* `WeakBruhat/AlphaFamily.lean` — infinite simple `26(b)` family `α_k ∈ S_{2k+5}` generalizing
  `S_7` Orbit #1 (`2417536`), with `F(Λ_{α_k}, q) = [2]_q ∏_{j=0}^k [2j+3]_q` via a uniform 4-element
  `insertFin` peeling bijection onto `lowerInterval (spiralPerm k)`, and `not_isSelfDualLowerInterval_alphaPerm` for all `k ≥ 1`.
* `WeakBruhat/OrbitFour.lean` — `S_7` Orbit #4 (`2614753`), the unique non-cyclotomic simple core
  at `n = 7`: structural peeling onto `lowerInterval perm3142` gives
  `F(Λ_{2614753}, q) = [2]_q[5]_q(1+q+2q²+q³) + q⁵[2]_q[4]_q`, proving it is simple, non-self-dual,
  rank-symmetric, rank-unimodal, satisfies `F(-1) = 0` (evading the `P(-1) ≥ 0` obstruction), yet
  `∉ 26(c)` via `prime_le_natDegree_add_one_of_isCyclotomicProduct` (`29 ∣ 58` while `29 > 9 + 1`).
* `WeakBruhat/UnimodalRefutation.lean` — certified refutation of `AllLowerIntervalUnimodalConjecture`
  at `n = 12` via `π₁₂ = (4,5,6,7,1,2,9,10,11,12,3,8)` (`[q^{10}, q^{11}, q^{12}] = 31, 30, 31`).
* `WeakBruhat/GenSpiralFamily.lean` — **Universal Separable-Core Spiral Invariance Theorem**:
  for EVERY separable core `τ ∈ S_k`, the generalized spiral shell `genSpiralPerm τ ∈ S_{2k+1}`
  satisfies `F(Λ_{genSpiralPerm τ}, q) = ∏_{j=1}^k [2j]_q` (independent of `τ`), proving
  `DividesQFact`, `IsCyclotomicProduct`, `IsRankSymmetric`, and `IsRankSymmetricUnimodal` uniformly
  (with full structural resolution of `S_7` Orbit #5 `2635174` via `τ = 132`), plus the generalized core family
  `genRhoPerm τ ∈ S_{2k+3}` with `F(Λ_{genRhoPerm τ}, q) = [2k+2]_q ∏_{j=0}^{k-1} [2j+4]_q`
  unifying BOTH `S_7` Orbit #6 (`3746152`, `τ = w₀ ∈ S_2`, with full structural certifications)
  and Orbit #7 (`4627513`, `τ = 1 ∈ S_2`) into a single non-`26(b)` cyclotomic theorem.
* `WeakBruhat/MuFamily.lean` — infinite simple `26(b)` family `μ_k ∈ S_{2k+5}` generalizing
  `S_7` Orbit #2 (`2517364`), with `F(Λ_{μ_k}, q) = [2k+3]_q ∏_{j=0}^k [2j+2]_q`, via an exact
  `r`-slice formula for the even-length spiral core `ε_k ∈ S_{2k+2}` and a uniform 3-element
  `insertFin` peeling bijection (`isSimple`, `¬ IsSeparable`, `¬ IsSelfDualLowerInterval` for all `k ≥ 1`).
* `WeakBruhat/OrbitFourInflation.lean` — infinite non-self-dual rank-symmetric rank-unimodal
  block-inflation family `ω₄(m) = perm2614753[id_1, id_1, id_1, id_{m+1}, id_1, id_1, id_1] ∈ S_{m+7}`
  (`omega4Perm_eq_inflateIdPerm`) generalizing `S_7` Orbit #4 (`2614753`), with
  `F(Λ_{ω₄(m)}, q) = [2]_q ([m+5]_q [m+3]_q + q² [m+5]_q [m+2]_q + q^{m+5} [m+4]_q)`,
  universal `F(-1) = 0` (evading the `P(-1) ≥ 0` obstruction), universal prime-degree
  non-cyclotomicity (`not_isCyclotomicProduct_omega4Perm_of_prime_dvd`, with certified concrete
  witnesses at `m = 0, 1, 2, 3, 5, 6, 7`), and unconditional infinite non-cyclotomicity
  `exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`, completing the full
  structural resolution of ALL 7 simple rank-symmetric orbits in `S_7`!
* `WeakBruhat/TypeB/Basic.lean` — Coxeter Type `B_n` (hyperoctahedral group `PermB n`), equivariant
  centrally-symmetric embedding `toCSPerm : PermB n →* Perm (Fin (2 * n))`, root inversion sets
  (`shortInvSetB`, `diffInvSetB`, `sumInvSetB`), Coxeter length `lengthB`, right-weak Bruhat order
  `≤ᴮ`, canonical anti-isomorphism, upper/lower interval generating functions `rankGenLowerB` /
  `rankGenUpperB`, Poincaré polynomial `poincareB n = ∏_{k=1}^n [2k]_q`, universal hierarchy
  inclusions `SplitsB → DividesPoincareB → IsCyclotomicProduct → IsRankSymmetricB`, and Type-`B`
  descent obstruction (`desB_eq_desB_inv_of_isRankSymmetricB`).
* `WeakBruhat/TypeB/Separable.lean` — Type-`B` direct/skew sums (`directSumB`, `skewSumB`), Type-`B`
  cross-inversion polynomial `crossPolyB a b` with Pascal recurrence and exact identity
  `crossPolyB a b * poincareB a * qFact b = poincareB (a + b)`, Type-`B` separating trees
  (`SeparatingTreeB`, `IsTreeSeparableB`), **Problem 26(d) Main Theorem**
  `rankGenB_mul_eq_poincareB_of_separatingTreeB` (`F(Λ_w, q) F(V_w, q) = W_{B_n}(q)`), and
  `isCSSeparableB_of_separatingTreeB` (connecting Type-`B` separating trees to centrally symmetric
  2413/3142-avoidance).
* `WeakBruhat/TypeB/Hierarchy.lean` — new universal `Φ₂`-quotient cyclotomic obstruction
  `eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`, exact small-rank collapse theorems
  `hierarchyB_collapse_zero` (`n = 0`), `hierarchyB_collapse_one` (`n = 1`), and `hierarchyB_two_exact` (`n = 2`),
  plus unified flagship theorem `strict_hierarchy_26B` establishing the complete sharp Type-`B` strict hierarchy:
  `26_B(b) ⊊ 26_B(c)` for ALL `n ≥ 2` (`chainZ m`), `SplitsB ⊊ 26_B(b)` for
  ALL `n ≥ 3` (`nonSepDivY m`) plus `B₃` polynomial-set separation (`permB3PolySep = (3, -2, 1)`),
  and `26_B(c) ⊊ 26_B(a)` for ALL `n ≥ 4` via the growing-degree `F(-1) = 0` (`Q_m(-1) = -(m² + 3m + 1) < 0`)
  rank-unimodal involution family `invFamilyI m = (1, …, m+1, -(m+4), m+3, -(m+2))`.
* `WeakBruhat/TypeB/UnimodalRefutation.lean` — certified refutation of
  `AllLowerIntervalUnimodalConjectureB 9` via the 210-element shifted-Young interval `Λ_{permB9}`
  (`permB9⁻¹ = (-9, -7, -5, -3, 1, 2, 4, 6, 8)`, strict partition `(9, 7, 5, 3)`), exhibiting the
  kernel-verified strict valley `17 > 16 < 17` at `[q^{16}, q^{17}, q^{18}]` (zero `native_decide`).
* `WeakBruhat/Intervals.lean` — rank-preserving translation of signed intervals to lower intervals.
* `WeakBruhat/TypeB/UnimodalThreshold.lean` — all weak intervals in `Bₙ` are unimodal iff `n ≤ 5`.
* `WeakBruhat/TypeB/RankSymUnimodalSeven.lean` — all rank-symmetric weak intervals in `Bₙ`
  are unimodal iff `n ≤ 7`. The counterexample in `B₈` is a signed involution.
-/
