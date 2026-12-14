/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Unimodal
public import WeakBruhat.SelfDual

/-!
# Infinite Simple Non-Self-Dual Spiral Family `σ_k ∈ S_{2k+1}` (Route B Breakthrough)

Motivated by deep structural dissection of the 7 simple non-involution, non-rc-involution
rank-symmetric orbits in `S_7` (in particular Orbit #3: `2461753`), this file introduces
and completely analyzes the infinite spiral simple permutation family for every `k : ℕ`:
$$\sigma_k = (2, 4, 6, \dots, 2k,\; 1,\; 2k+1, 2k-1, \dots, 5, 3) \in \mathfrak{S}_{2k+1}.$$

Main theorems proved in this file (with zero `sorry`, standard axioms only):
* `rankGenLower_spiralPerm`: exact closed-form rank generating function for every `k : ℕ`:
  $$F(\Lambda_{\sigma_k}, q) = \prod_{j=1}^{k} [2j]_q.$$
* **All four positive properties** (for all `k`):
  * `dividesQFact_spiralPerm` (Problem **26(b)**),
  * `isCyclotomicProduct_spiralPerm` (Problem **26(c)**),
  * `isRankSymmetric_spiralPerm` (Problem **26(a)**),
  * `isRankSymmetricUnimodal_spiralPerm` (**Rank-Symmetric Unimodality**).
* **All four structural non-triviality / No-Go properties** (for all `k ≥ 3`, i.e. odd `n ≥ 7`):
  * `isSimple_spiralPerm`: `σ_k` is **simple** (an irreducible atom of substitution decomposition),
  * `not_isSeparable_spiralPerm`: `σ_k` is non-separable (contains `2413`),
  * `not_involution_spiralPerm` & `not_rcInvolution_spiralPerm`: neither involution nor rc-involution,
  * `not_isSelfDualLowerInterval_spiralPerm`: the lower weak Bruhat poset `Λ_{σ_k}` is
    **NOT self-dual** (`Λ_{σ_k} ≇ Λ_{σ_k}^{op}`), proved universally via the covering-edge
    obstruction `adjValDescentCount = 0 ≠ k - 2 = adjPosDescentCount`.
* **Flagship Route B Theorem** (`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Pure algebraic telescoping proof of the spiral `q`-sum identity -/

/-- The `r`-th term in the linear-extension decomposition of `F(Λ_{σ_k}, q)`:
$$T(k, r) = q^{r(r+1)/2} \left(\prod_{t=0}^{k-r-1} [2t+1]_q\right)
  \left(\prod_{s=2k-2r+1}^{2k-r} [s]_q\right).$$ -/
public noncomputable def spiralTerm (k r : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (r * (r + 1) / 2) *
    (∏ t ∈ Finset.range (k - r), qInt (2 * t + 1)) *
    (∏ i ∈ Finset.range r, qInt (2 * k - 2 * r + 1 + i))

public lemma qInt_add_shift (a b : ℕ) :
    qInt a + Polynomial.X ^ a * qInt b = qInt (a + b) := by
  ext i
  rw [coeff_add, coeff_X_pow_mul', qInt, qInt, qInt,
    FlagMajor.coeff_sum_range_X_pow, FlagMajor.coeff_sum_range_X_pow,
    FlagMajor.coeff_sum_range_X_pow]
  split_ifs <;> omega

private lemma tri_succ (r : ℕ) : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  have h1 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

/-- Key 1-step recurrence for `spiralTerm`:
`spiralTerm (k + 1) (r + 1) = X ^ (r + 1) * qInt (2 * k + 1 - r) * spiralTerm k r` (`r ≤ k`). -/
public lemma spiralTerm_succ_succ {k r : ℕ} (hr : r ≤ k) :
    spiralTerm (k + 1) (r + 1) =
      Polynomial.X ^ (r + 1) * qInt (2 * k + 1 - r) * spiralTerm k r := by
  unfold spiralTerm
  have hsub1 : k + 1 - (r + 1) = k - r := by omega
  have hsub2 : 2 * (k + 1) - 2 * (r + 1) + 1 = 2 * k - 2 * r + 1 := by omega
  have hsub3 : 2 * k - 2 * r + 1 + r = 2 * k + 1 - r := by omega
  rw [tri_succ r, pow_add, hsub1, Finset.prod_range_succ]
  have hprod :
      (∏ i ∈ Finset.range r, qInt (2 * (k + 1) - 2 * (r + 1) + 1 + i)) =
      (∏ i ∈ Finset.range r, qInt (2 * k - 2 * r + 1 + i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hsub2]
  rw [hprod, hsub2, hsub3]
  ring

public lemma spiralTerm_succ_zero (k : ℕ) :
    spiralTerm (k + 1) 0 = qInt (2 * k + 1) * spiralTerm k 0 := by
  unfold spiralTerm
  simp only [Nat.sub_zero, Finset.prod_range_zero, zero_mul, Nat.zero_div, pow_zero,
    one_mul, Finset.prod_range_succ, mul_comm]

/-- Tail-collapsing weighted sum identity (backward induction from `r = m` down to `0`):
$$\sum_{j=r}^{m} [j+1]_q \cdot T(m, j) =
  q^{r(r+1)/2} \left(\prod_{t=0}^{m-r-1} [2t+1]_q\right)
  \left(\prod_{i=0}^{r} [2m - 2r + 1 + i]_q\right).$$ -/
public lemma spiralTerm_weighted_tail (m : ℕ) :
    ∀ r ≤ m,
      (∑ j ∈ Finset.Icc r m, qInt (j + 1) * spiralTerm m j) =
        Polynomial.X ^ (r * (r + 1) / 2) *
          (∏ t ∈ Finset.range (m - r), qInt (2 * t + 1)) *
          (∏ i ∈ Finset.range (r + 1), qInt (2 * m - 2 * r + 1 + i)) := by
  intro r hr
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - r = d := ⟨m - r, rfl⟩
  induction d generalizing r with
  | zero =>
    have hrm : r = m := by omega
    subst hrm
    simp only [Finset.Icc_self, Finset.sum_singleton, spiralTerm, Nat.sub_self,
      Finset.prod_range_zero, mul_one, Finset.prod_range_succ]
    have hlast : 0 + 1 + r = r + 1 := by omega
    rw [hlast]
    ring
  | succ d ih =>
    have hr1 : r + 1 ≤ m := by omega
    have hsplit : Finset.Icc r m = insert r (Finset.Icc (r + 1) m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : r ∉ Finset.Icc (r + 1) m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih (r + 1) hr1 (by omega)]
    -- Factor out common prefix `X^(r*(r+1)/2) * ∏_{t < d+1} [2t+1] * ∏_{i < r} [2m-2r+1+i]`!
    unfold spiralTerm
    have hmr : m - r = d + 1 := hd
    have hmr1 : m - (r + 1) = d := by omega
    rw [hmr, hmr1, tri_succ r, pow_add, Finset.prod_range_succ (fun t ↦ qInt (2 * t + 1)) d]
    -- Peel the first TWO factors (`i = 0` and `i = 1`) off the `range (r + 2)` product in the IH!
    have hpeel :
        (∏ i ∈ Finset.range (r + 1 + 1), qInt (2 * m - 2 * (r + 1) + 1 + i)) =
        qInt (2 * d + 1) * qInt (2 * m - 2 * r) *
          (∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i)) := by
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have h0 : 2 * m - 2 * (r + 1) + 1 + 0 = 2 * d + 1 := by omega
      have h1 : 2 * m - 2 * (r + 1) + 1 + (0 + 1) = 2 * m - 2 * r := by omega
      have hrest :
          (∏ k ∈ Finset.range r, qInt (2 * m - 2 * (r + 1) + 1 + (k + 1 + 1))) =
          (∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        congr 1; omega
      rw [hrest, h1, h0]
      ring
    rw [hpeel, Finset.prod_range_succ (fun i ↦ qInt (2 * m - 2 * r + 1 + i)) r]
    have hsum_q : qInt (r + 1) + Polynomial.X ^ (r + 1) * qInt (2 * m - 2 * r) =
        qInt (2 * m - 2 * r + 1 + r) := by
      rw [qInt_add_shift]
      congr 1; omega
    calc qInt (r + 1) * (Polynomial.X ^ (r * (r + 1) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 1)) * qInt (2 * d + 1)) *
            ∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i)) +
          Polynomial.X ^ (r * (r + 1) / 2) * Polynomial.X ^ (r + 1) *
            (∏ t ∈ Finset.range d, qInt (2 * t + 1)) *
            (qInt (2 * d + 1) * qInt (2 * m - 2 * r) *
              ∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i))
        = Polynomial.X ^ (r * (r + 1) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 1)) * qInt (2 * d + 1)) *
            (∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i)) *
            (qInt (r + 1) + Polynomial.X ^ (r + 1) * qInt (2 * m - 2 * r)) := by ring
      _ = Polynomial.X ^ (r * (r + 1) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 1)) * qInt (2 * d + 1)) *
            ((∏ i ∈ Finset.range r, qInt (2 * m - 2 * r + 1 + i)) *
              qInt (2 * m - 2 * r + 1 + r)) := by rw [hsum_q]; ring

/-- Specialization at `r = 0`: `∑_{j=0}^m [j+1]_q T(m, j) = [2m+1]_q T(m, 0)`. -/
public lemma spiralTerm_weighted_sum (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), qInt (j + 1) * spiralTerm m j) =
      qInt (2 * m + 1) * spiralTerm m 0 := by
  have hIcc : Finset.range (m + 1) = Finset.Icc 0 m := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hIcc, spiralTerm_weighted_tail m 0 (Nat.zero_le m)]
  unfold spiralTerm
  simp only [Nat.sub_zero, zero_mul, Nat.zero_div, pow_zero, one_mul, Finset.prod_range_zero,
    Finset.prod_range_succ, add_zero, mul_comm]

/-- **Main Algebraic Telescoping Theorem**:
$$\sum_{r=0}^{k} T(k, r) = \prod_{j=0}^{k-1} [2j + 2]_q.$$ -/
public theorem spiralSum_eq_prod_qInt (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), spiralTerm k r) =
      ∏ j ∈ Finset.range k, qInt (2 * (j + 1)) := by
  induction k with
  | zero =>
    simp [spiralTerm]
  | succ k ih =>
    rw [Finset.sum_range_succ', spiralTerm_succ_zero, Finset.prod_range_succ, ← ih]
    have hstep :
        ∑ r ∈ Finset.range (k + 1), spiralTerm (k + 1) (r + 1) =
        ∑ r ∈ Finset.range (k + 1),
          (qInt (2 * (k + 1)) - qInt (r + 1)) * spiralTerm k r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [spiralTerm_succ_succ (by omega)]
      have hq : qInt (r + 1) + Polynomial.X ^ (r + 1) * qInt (2 * k + 1 - r) = qInt (2 * (k + 1)) := by
        rw [qInt_add_shift]; congr 1; omega
      have hsub : Polynomial.X ^ (r + 1) * qInt (2 * k + 1 - r) =
          qInt (2 * (k + 1)) - qInt (r + 1) := by
        linear_combination hq
      rw [hsub]
    rw [hstep]
    have hexpand :
        (∑ r ∈ Finset.range (k + 1), (qInt (2 * (k + 1)) - qInt (r + 1)) * spiralTerm k r) =
        qInt (2 * (k + 1)) * (∑ r ∈ Finset.range (k + 1), spiralTerm k r) -
          ∑ r ∈ Finset.range (k + 1), qInt (r + 1) * spiralTerm k r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexpand, spiralTerm_weighted_sum k]
    ring

/-! ### Moment & Telescoping Identities for Derived Spiral Families (`η_k`, `ρ_k`, `α_k`) -/

public lemma one_sub_X_mul_qInt (m : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) * qInt m = 1 - Polynomial.X ^ m := by
  induction m with
  | zero => simp [qInt]
  | succ m ih =>
    rw [qInt, Finset.sum_range_succ, mul_add, ← qInt, ih]
    ring

public lemma one_sub_X_sq_mul_sum_X_sq (m : ℕ) :
    (1 - Polynomial.X ^ 2 : Polynomial ℤ) * (∑ t ∈ Finset.range m, Polynomial.X ^ (2 * t)) =
      1 - Polynomial.X ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, pow_add]; ring

private lemma spiralTerm_zero_eq_prod_odd (k : ℕ) :
    spiralTerm k 0 = ∏ j ∈ Finset.range k, qInt (2 * j + 1) := by
  unfold spiralTerm
  simp

/-- **Algebraic Telescoping Identity for the Even Spiral Family `η_k`**:
$$\sum_{r=0}^{k} q^r [r+2]_q [2k+1-r]_q T(k, r) = [2k+2]_q \prod_{j=0}^{k-1} [2j+3]_q.$$ -/
public theorem etaSum_eq_prod_qInt (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1),
        Polynomial.X ^ r * qInt (r + 2) * qInt (2 * k + 1 - r) * spiralTerm k r) =
      qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * j + 3) := by
  have hX : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX
  calc Polynomial.X * (∑ r ∈ Finset.range (k + 1),
          Polynomial.X ^ r * qInt (r + 2) * qInt (2 * k + 1 - r) * spiralTerm k r)
      = ∑ r ∈ Finset.range (k + 1), qInt ((r + 1) + 1) * spiralTerm (k + 1) (r + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [spiralTerm_succ_succ (by omega), pow_succ]
        ring
    _ = ∑ j ∈ Finset.Icc 1 (k + 1), qInt (j + 1) * spiralTerm (k + 1) j := by
        refine Finset.sum_nbij' (fun r ↦ r + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
        · intro r _; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro r _; rfl
    _ = Polynomial.X ^ (1 * (1 + 1) / 2) *
          (∏ t ∈ Finset.range (k + 1 - 1), qInt (2 * t + 1)) *
          (∏ i ∈ Finset.range (1 + 1), qInt (2 * (k + 1) - 2 * 1 + 1 + i)) :=
        spiralTerm_weighted_tail (k + 1) 1 (by omega)
    _ = Polynomial.X * (qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * j + 3)) := by
        have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := rfl
        have h2 : k + 1 - 1 = k := by omega
        have h3 : (∏ i ∈ Finset.range (1 + 1), qInt (2 * (k + 1) - 2 * 1 + 1 + i)) =
            qInt (2 * k + 1) * qInt (2 * k + 2) := by
          rw [Finset.prod_range_succ, Finset.prod_range_one]
          congr 1
        have h4 : (∏ t ∈ Finset.range k, qInt (2 * t + 1)) * qInt (2 * k + 1) =
            ∏ j ∈ Finset.range k, qInt (2 * j + 3) := by
          rw [← Finset.prod_range_succ (fun t ↦ qInt (2 * t + 1)) k, Finset.prod_range_succ']
          simp only [mul_zero, zero_add, qInt, Finset.sum_range_one, pow_zero, mul_one]
          rfl
        rw [h1, h2, h3, pow_one]
        calc Polynomial.X * (∏ t ∈ Finset.range k, qInt (2 * t + 1)) *
              (qInt (2 * k + 1) * qInt (2 * k + 2))
            = Polynomial.X * (qInt (2 * k + 2) *
                ((∏ t ∈ Finset.range k, qInt (2 * t + 1)) * qInt (2 * k + 1))) := by ring
          _ = Polynomial.X * (qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * j + 3)) := by
                rw [h4]

/-- **First Moment Identity** for `spiralTerm`:
`X * ∑_{r=0}^k X^r T(k, r) = ∏_{j=1}^k [2j]_q - (1 - X) * T(k+1, 0)`. -/
public theorem spiralMoment1 (k : ℕ) :
    Polynomial.X * (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ r * spiralTerm k r) =
      (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) - (1 - Polynomial.X) * spiralTerm (k + 1) 0 := by
  have h1 := congrArg ((1 - Polynomial.X) * ·) (spiralTerm_weighted_sum k)
  rw [Finset.mul_sum, ← spiralTerm_succ_zero] at h1
  have h2 : (∑ r ∈ Finset.range (k + 1), (1 - Polynomial.X) * (qInt (r + 1) * spiralTerm k r)) =
      (∑ r ∈ Finset.range (k + 1), spiralTerm k r) -
        Polynomial.X * (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ r * spiralTerm k r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc (1 - Polynomial.X) * (qInt (r + 1) * spiralTerm k r)
        = ((1 - Polynomial.X) * qInt (r + 1)) * spiralTerm k r := by ring
      _ = (1 - Polynomial.X ^ (r + 1)) * spiralTerm k r := by rw [one_sub_X_mul_qInt]
      _ = spiralTerm k r - Polynomial.X * (Polynomial.X ^ r * spiralTerm k r) := by
            rw [pow_succ]; ring
  rw [h2, spiralSum_eq_prod_qInt] at h1
  linear_combination -h1

/-- **Second Moment Identity** for `spiralTerm`:
`X^3 * ∑_{r=0}^k X^(2r) T(k, r) + (1 - X^2) * T(k+1, 0) = (1 - X^(2k+2) + X^(2k+3)) * ∏_{j=1}^k [2j]_q`. -/
public theorem spiralMoment2 (k : ℕ) :
    Polynomial.X ^ 3 * (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ (2 * r) * spiralTerm k r) +
        (1 - Polynomial.X ^ 2) * spiralTerm (k + 1) 0 =
      (1 - Polynomial.X ^ (2 * k + 2) + Polynomial.X ^ (2 * k + 3)) *
        (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) := by
  have hprod_eq : (∏ j ∈ Finset.range k, qInt (2 * j + 3)) = spiralTerm (k + 1) 0 := by
    rw [spiralTerm_zero_eq_prod_odd, Finset.prod_range_succ']
    simp only [mul_zero, zero_add, qInt, Finset.sum_range_one, pow_zero, mul_one]
    rfl
  have heta := congrArg ((1 - Polynomial.X) ^ 2 * ·) (etaSum_eq_prod_qInt k)
  rw [hprod_eq, Finset.mul_sum] at heta
  have hexp :
      (∑ r ∈ Finset.range (k + 1),
          (1 - Polynomial.X) ^ 2 *
            (Polynomial.X ^ r * qInt (r + 2) * qInt (2 * k + 1 - r) * spiralTerm k r)) =
      (1 + Polynomial.X ^ (2 * k + 3)) *
          (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ r * spiralTerm k r) -
        Polynomial.X ^ 2 * (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ (2 * r) * spiralTerm k r) -
        Polynomial.X ^ (2 * k + 1) * (∑ r ∈ Finset.range (k + 1), spiralTerm k r) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hr1 : r + (2 * k + 1 - r) = 2 * k + 1 := by omega
    have hr2 : r + (r + 2) = 2 * r + 2 := by omega
    have hr3 : r + (r + 2) + (2 * k + 1 - r) = (2 * k + 3) + r := by omega
    calc (1 - Polynomial.X) ^ 2 *
            (Polynomial.X ^ r * qInt (r + 2) * qInt (2 * k + 1 - r) * spiralTerm k r)
        = Polynomial.X ^ r * ((1 - Polynomial.X) * qInt (r + 2)) *
            ((1 - Polynomial.X) * qInt (2 * k + 1 - r)) * spiralTerm k r := by ring
      _ = Polynomial.X ^ r * (1 - Polynomial.X ^ (r + 2)) *
            (1 - Polynomial.X ^ (2 * k + 1 - r)) * spiralTerm k r := by
              rw [one_sub_X_mul_qInt, one_sub_X_mul_qInt]
      _ = (Polynomial.X ^ r - Polynomial.X ^ (r + (r + 2)) -
            Polynomial.X ^ (r + (2 * k + 1 - r)) +
            Polynomial.X ^ (r + (r + 2) + (2 * k + 1 - r))) * spiralTerm k r := by
              rw [pow_add, pow_add, pow_add, pow_add]; ring
      _ = (Polynomial.X ^ r - Polynomial.X ^ (2 * r + 2) - Polynomial.X ^ (2 * k + 1) +
            Polynomial.X ^ ((2 * k + 3) + r)) * spiralTerm k r := by rw [hr3, hr1, hr2]
      _ = (1 + Polynomial.X ^ (2 * k + 3)) * (Polynomial.X ^ r * spiralTerm k r) -
            Polynomial.X ^ 2 * (Polynomial.X ^ (2 * r) * spiralTerm k r) -
            Polynomial.X ^ (2 * k + 1) * spiralTerm k r := by rw [pow_add, pow_add]; ring
  rw [hexp, spiralSum_eq_prod_qInt] at heta
  have hetaX := congrArg (Polynomial.X * ·) heta
  have hm1 := spiralMoment1 k
  have hq2k2 : (1 - Polynomial.X) * qInt (2 * k + 2) = 1 - Polynomial.X ^ (2 * k + 2) :=
    one_sub_X_mul_qInt (2 * k + 2)
  have hpow2 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 3) =
      Polynomial.X * Polynomial.X ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = 1 + (2 * k + 2) by omega, pow_add, pow_one]
  have hpow1 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 2) =
      Polynomial.X * Polynomial.X ^ (2 * k + 1) := by
    rw [show 2 * k + 2 = 1 + (2 * k + 1) by omega, pow_add, pow_one]
  linear_combination -hetaX + (1 + Polynomial.X ^ (2 * k + 3)) * hm1 -
    Polynomial.X * (1 - Polynomial.X) * spiralTerm (k + 1) 0 * hq2k2 -
    (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) * hpow1 +
    (1 - Polynomial.X) * spiralTerm (k + 1) 0 * hpow2

/-- **Algebraic Telescoping Identity for the Simple Non-Self-Dual `26(c) \ 26(b)` Family `ρ_k`**:
$$\sum_{r=0}^{k} T(k, r) \sum_{j=r+1}^{2k+1} q^{j-1} [j+1]_q = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q.$$ -/
public theorem rhoSum_eq_prod_qInt (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1),
        spiralTerm k r *
          (∑ j ∈ Finset.Icc (r + 1) (2 * k + 1), Polynomial.X ^ (j - 1) * qInt (j + 1))) =
      qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 2)) := by
  have hfac_ne : (Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) : Polynomial ℤ) ≠ 0 := by
    have h1 : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
    have h2 : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    have h3 : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  apply mul_left_cancel₀ hfac_ne
  -- First compute `(1 - X) * inner_sum` for each `r ≤ k`
  have hinner : ∀ r ≤ k,
      (1 - Polynomial.X) *
          (∑ j ∈ Finset.Icc (r + 1) (2 * k + 1), Polynomial.X ^ (j - 1) * qInt (j + 1)) =
        Polynomial.X ^ r * qInt (2 * k + 1 - r) -
          Polynomial.X ^ (2 * r + 2) *
            (∑ t ∈ Finset.range (2 * k + 1 - r), Polynomial.X ^ (2 * t)) := by
    intro r hr
    rw [Finset.mul_sum]
    have hrew :
        (∑ j ∈ Finset.Icc (r + 1) (2 * k + 1),
            (1 - Polynomial.X) * (Polynomial.X ^ (j - 1) * qInt (j + 1))) =
        (∑ t ∈ Finset.range (2 * k + 1 - r), Polynomial.X ^ (r + t)) -
          (∑ t ∈ Finset.range (2 * k + 1 - r), Polynomial.X ^ (2 * r + 2 + 2 * t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nbij' (fun j ↦ j - (r + 1)) (fun t ↦ r + 1 + t) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro t ht; rw [Finset.mem_range] at ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro t _; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : (1 - Polynomial.X) * qInt (j + 1) = 1 - Polynomial.X ^ (j + 1) :=
          one_sub_X_mul_qInt (j + 1)
        have he1 : j - 1 = r + (j - (r + 1)) := by omega
        have he2 : (j - 1) + (j + 1) = 2 * r + 2 + 2 * (j - (r + 1)) := by omega
        calc (1 - Polynomial.X) * (Polynomial.X ^ (j - 1) * qInt (j + 1))
            = Polynomial.X ^ (j - 1) * ((1 - Polynomial.X) * qInt (j + 1)) := by ring
          _ = Polynomial.X ^ (j - 1) * (1 - Polynomial.X ^ (j + 1)) := by rw [h1]
          _ = Polynomial.X ^ (j - 1) - Polynomial.X ^ ((j - 1) + (j + 1)) := by rw [pow_add]; ring
          _ = Polynomial.X ^ (r + (j - (r + 1))) -
                Polynomial.X ^ (2 * r + 2 + 2 * (j - (r + 1))) := by rw [he2, he1]
    rw [hrew]
    congr 1
    · rw [qInt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_add]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_add]
  -- Now multiply by `X * (1 - X^2)` and sum over `r`!
  have h1 :
      Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) *
        (∑ r ∈ Finset.range (k + 1),
          spiralTerm k r *
            (∑ j ∈ Finset.Icc (r + 1) (2 * k + 1), Polynomial.X ^ (j - 1) * qInt (j + 1))) =
      (1 - Polynomial.X ^ 2) * (∑ r ∈ Finset.range (k + 1), spiralTerm (k + 1) (r + 1)) -
        Polynomial.X ^ 3 * (∑ r ∈ Finset.range (k + 1), Polynomial.X ^ (2 * r) * spiralTerm k r) +
        Polynomial.X ^ (4 * k + 5) * (∑ r ∈ Finset.range (k + 1), spiralTerm k r) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hi := hinner r (by omega)
    have hsq := one_sub_X_sq_mul_sum_X_sq (2 * k + 1 - r)
    have hsuc := spiralTerm_succ_succ (k := k) (r := r) (by omega)
    have he4 : 2 * r + 2 + 2 * (2 * k + 1 - r) = 4 * k + 4 := by omega
    calc Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) *
            (spiralTerm k r *
              ∑ j ∈ Finset.Icc (r + 1) (2 * k + 1), Polynomial.X ^ (j - 1) * qInt (j + 1))
        = Polynomial.X * (1 - Polynomial.X ^ 2) * spiralTerm k r *
            ((1 - Polynomial.X) *
              ∑ j ∈ Finset.Icc (r + 1) (2 * k + 1), Polynomial.X ^ (j - 1) * qInt (j + 1)) := by ring
      _ = Polynomial.X * (1 - Polynomial.X ^ 2) * spiralTerm k r *
            (Polynomial.X ^ r * qInt (2 * k + 1 - r) -
              Polynomial.X ^ (2 * r + 2) *
                ∑ t ∈ Finset.range (2 * k + 1 - r), Polynomial.X ^ (2 * t)) := by rw [hi]
      _ = (1 - Polynomial.X ^ 2) * (Polynomial.X ^ (r + 1) * qInt (2 * k + 1 - r) * spiralTerm k r) -
            Polynomial.X * Polynomial.X ^ (2 * r + 2) *
              ((1 - Polynomial.X ^ 2) * ∑ t ∈ Finset.range (2 * k + 1 - r), Polynomial.X ^ (2 * t)) *
              spiralTerm k r := by rw [pow_succ]; ring
      _ = (1 - Polynomial.X ^ 2) * spiralTerm (k + 1) (r + 1) -
            Polynomial.X * Polynomial.X ^ (2 * r + 2) *
              (1 - Polynomial.X ^ (2 * (2 * k + 1 - r))) * spiralTerm k r := by rw [← hsuc, hsq]
      _ = (1 - Polynomial.X ^ 2) * spiralTerm (k + 1) (r + 1) -
            Polynomial.X ^ 3 * (Polynomial.X ^ (2 * r) * spiralTerm k r) +
            Polynomial.X * Polynomial.X ^ (2 * r + 2 + 2 * (2 * k + 1 - r)) * spiralTerm k r := by
              rw [pow_add, pow_add]; ring
      _ = (1 - Polynomial.X ^ 2) * spiralTerm (k + 1) (r + 1) -
            Polynomial.X ^ 3 * (Polynomial.X ^ (2 * r) * spiralTerm k r) +
            Polynomial.X ^ (4 * k + 5) * spiralTerm k r := by
              rw [he4, ← pow_succ']
  rw [h1, spiralSum_eq_prod_qInt]
  have hshift : (∑ r ∈ Finset.range (k + 1), spiralTerm (k + 1) (r + 1)) =
      (∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1))) - spiralTerm (k + 1) 0 := by
    have hsum := spiralSum_eq_prod_qInt (k + 1)
    rw [Finset.sum_range_succ'] at hsum
    linear_combination hsum
  rw [hshift, Finset.prod_range_succ]
  -- Relate `qInt 2 * (∏ j < k, qInt (2*(j+2))) = qInt (2*k+2) * (∏ j < k, qInt (2*(j+1)))`
  have hprod_rel :
      qInt 2 * (∏ j ∈ Finset.range k, qInt (2 * (j + 2))) =
        qInt (2 * k + 2) * (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) := by
    have hL : qInt 2 * (∏ j ∈ Finset.range k, qInt (2 * (j + 2))) =
        ∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1)) := by
      rw [Finset.prod_range_succ']
      ring
    rw [hL, Finset.prod_range_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  have hq2 : qInt 2 = 1 + Polynomial.X := by
    simp [qInt, Finset.sum_range_succ]
  have hq2k2 : (1 - Polynomial.X) * qInt (2 * k + 2) = 1 - Polynomial.X ^ (2 * k + 2) :=
    one_sub_X_mul_qInt (2 * k + 2)
  have hm2 := spiralMoment2 k
  have hpow4 : (Polynomial.X : Polynomial ℤ) ^ (4 * k + 5) =
      Polynomial.X * Polynomial.X ^ (2 * k + 2) * Polynomial.X ^ (2 * k + 2) := by
    rw [show 4 * k + 5 = 1 + (2 * k + 2) + (2 * k + 2) by omega, pow_add, pow_add, pow_one]
  have hpow3 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 3) =
      Polynomial.X * Polynomial.X ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = 1 + (2 * k + 2) by omega, pow_add, pow_one]
  have hfac_rhs :
      Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) *
          (qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 2))) =
        Polynomial.X * (1 - Polynomial.X) ^ 2 * qInt (2 * k + 2) ^ 2 *
          (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) := by
    have h1x2 : (1 - Polynomial.X ^ 2 : Polynomial ℤ) = (1 - Polynomial.X) * qInt 2 := by
      rw [hq2]; ring
    calc Polynomial.X * (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) *
            (qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 2)))
        = Polynomial.X * (1 - Polynomial.X) ^ 2 * qInt (2 * k + 2) *
            (qInt 2 * ∏ j ∈ Finset.range k, qInt (2 * (j + 2))) := by rw [h1x2]; ring
      _ = Polynomial.X * (1 - Polynomial.X) ^ 2 * qInt (2 * k + 2) *
            (qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 1))) := by rw [hprod_rel]
      _ = Polynomial.X * (1 - Polynomial.X) ^ 2 * qInt (2 * k + 2) ^ 2 *
            (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) := by ring
  rw [hfac_rhs]
  set S := ∏ j ∈ Finset.range k, qInt (2 * (j + 1))
  linear_combination -hm2 + S * hpow4 - S * hpow3 +
    (1 + Polynomial.X) * S * hq2k2 -
    Polynomial.X * ((1 - Polynomial.X) * qInt (2 * k + 2) + (1 - Polynomial.X ^ (2 * k + 2))) * S * hq2k2

/-- **Algebraic Telescoping Identity for Orbit #1 Family `α_k`**:
$$\sum_{r=0}^{k} T(k, r) \left([3]_q [2k+2]_q + [2]_q \sum_{t=1}^{r} q^{2t+1} [2k+2-t]_q\right)
  = [2]_q \prod_{j=0}^{k} [2j+3]_q.$$ -/
public theorem alphaSum_eq_prod_qInt (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1),
        spiralTerm k r *
          (qInt 3 * qInt (2 * k + 2) +
            qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t))) =
      qInt 2 * ∏ j ∈ Finset.range (k + 1), qInt (2 * j + 3) := by
  have hfac_ne : (Polynomial.X ^ 3 * (1 - Polynomial.X) ^ 2 : Polynomial ℤ) ≠ 0 := by
    have h1 : (Polynomial.X ^ 3 : Polynomial ℤ) ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
    have h2 : ((1 - Polynomial.X) ^ 2 : Polynomial ℤ) ≠ 0 := by
      apply pow_ne_zero 2
      intro h; have := congrArg (Polynomial.eval 0) h; simp at this
    exact mul_ne_zero h1 h2
  apply mul_left_cancel₀ hfac_ne
  -- Compute `(1 - X)^2 * (qInt 2 * ∑_{t=1}^r X^(2t+1) * qInt (2k+2-t))`
  have hinner : ∀ r ≤ k,
      (1 - Polynomial.X) ^ 2 *
          (qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t)) =
        Polynomial.X ^ 3 * (1 - Polynomial.X ^ (2 * r)) -
          qInt 2 * Polynomial.X ^ (2 * k + 4) * (1 - Polynomial.X ^ r) := by
    intro r hr
    have hq2 : qInt 2 = 1 + Polynomial.X := by simp [qInt, Finset.sum_range_succ]
    have hsum1 : (1 - Polynomial.X) *
        (∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t)) =
        Polynomial.X ^ 3 * (∑ j ∈ Finset.range r, Polynomial.X ^ (2 * j)) -
          Polynomial.X ^ (2 * k + 4) * (∑ j ∈ Finset.range r, Polynomial.X ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nbij' (fun t ↦ t - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht; omega
      · intro j _; omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        have he1 : 2 * t + 1 = 3 + 2 * (t - 1) := by omega
        have he2 : (2 * t + 1) + (2 * k + 2 - t) = (2 * k + 4) + (t - 1) := by omega
        calc (1 - Polynomial.X) * (Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t))
            = Polynomial.X ^ (2 * t + 1) * ((1 - Polynomial.X) * qInt (2 * k + 2 - t)) := by ring
          _ = Polynomial.X ^ (2 * t + 1) * (1 - Polynomial.X ^ (2 * k + 2 - t)) := by
                rw [one_sub_X_mul_qInt]
          _ = Polynomial.X ^ (2 * t + 1) - Polynomial.X ^ ((2 * t + 1) + (2 * k + 2 - t)) := by
                rw [pow_add]; ring
          _ = Polynomial.X ^ (3 + 2 * (t - 1)) - Polynomial.X ^ ((2 * k + 4) + (t - 1)) := by
                rw [he2, he1]
          _ = Polynomial.X ^ 3 * Polynomial.X ^ (2 * (t - 1)) -
                Polynomial.X ^ (2 * k + 4) * Polynomial.X ^ (t - 1) := by rw [pow_add, pow_add]
    have h1x2 : (1 - Polynomial.X) * qInt 2 = 1 - Polynomial.X ^ 2 := by rw [hq2]; ring
    calc (1 - Polynomial.X) ^ 2 *
            (qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t))
        = ((1 - Polynomial.X) * qInt 2) *
            ((1 - Polynomial.X) *
              ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t)) := by ring
      _ = ((1 - Polynomial.X) * qInt 2) *
            (Polynomial.X ^ 3 * (∑ j ∈ Finset.range r, Polynomial.X ^ (2 * j)) -
              Polynomial.X ^ (2 * k + 4) * qInt r) := by rw [hsum1]; rfl
      _ = Polynomial.X ^ 3 * ((1 - Polynomial.X ^ 2) * ∑ j ∈ Finset.range r, Polynomial.X ^ (2 * j)) -
            qInt 2 * Polynomial.X ^ (2 * k + 4) * ((1 - Polynomial.X) * qInt r) := by
              rw [h1x2]; rw [show (1 - Polynomial.X ^ 2 : Polynomial ℤ) = (1 - Polynomial.X) * qInt 2 from h1x2.symm]; ring
      _ = Polynomial.X ^ 3 * (1 - Polynomial.X ^ (2 * r)) -
            qInt 2 * Polynomial.X ^ (2 * k + 4) * (1 - Polynomial.X ^ r) := by
              rw [one_sub_X_sq_mul_sum_X_sq, one_sub_X_mul_qInt]
  have hsum_lhs :
      Polynomial.X ^ 3 * (1 - Polynomial.X) ^ 2 *
        (∑ r ∈ Finset.range (k + 1),
          spiralTerm k r *
            (qInt 3 * qInt (2 * k + 2) +
              qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t))) =
      Polynomial.X ^ 3 * ((1 - Polynomial.X) ^ 2 * qInt 3 * qInt (2 * k + 2) +
          Polynomial.X ^ 3 - qInt 2 * Polynomial.X ^ (2 * k + 4)) *
          (∑ r ∈ Finset.range (k + 1), spiralTerm k r) -
        Polynomial.X ^ 3 * (Polynomial.X ^ 3 *
          ∑ r ∈ Finset.range (k + 1), Polynomial.X ^ (2 * r) * spiralTerm k r) +
        qInt 2 * Polynomial.X ^ (2 * k + 6) *
          (Polynomial.X * ∑ r ∈ Finset.range (k + 1), Polynomial.X ^ r * spiralTerm k r) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hi := hinner r (by omega)
    have hp6 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 6) * Polynomial.X =
        Polynomial.X ^ 3 * Polynomial.X ^ (2 * k + 4) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc Polynomial.X ^ 3 * (1 - Polynomial.X) ^ 2 *
            (spiralTerm k r *
              (qInt 3 * qInt (2 * k + 2) +
                qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t)))
        = Polynomial.X ^ 3 * ((1 - Polynomial.X) ^ 2 * qInt 3 * qInt (2 * k + 2)) * spiralTerm k r +
            Polynomial.X ^ 3 *
              ((1 - Polynomial.X) ^ 2 *
                (qInt 2 * ∑ t ∈ Finset.Icc 1 r, Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t))) *
              spiralTerm k r := by ring
      _ = Polynomial.X ^ 3 * ((1 - Polynomial.X) ^ 2 * qInt 3 * qInt (2 * k + 2)) * spiralTerm k r +
            Polynomial.X ^ 3 *
              (Polynomial.X ^ 3 * (1 - Polynomial.X ^ (2 * r)) -
                qInt 2 * Polynomial.X ^ (2 * k + 4) * (1 - Polynomial.X ^ r)) *
              spiralTerm k r := by rw [hi]
      _ = Polynomial.X ^ 3 * ((1 - Polynomial.X) ^ 2 * qInt 3 * qInt (2 * k + 2) +
            Polynomial.X ^ 3 - qInt 2 * Polynomial.X ^ (2 * k + 4)) * spiralTerm k r -
          Polynomial.X ^ 3 * (Polynomial.X ^ 3 * (Polynomial.X ^ (2 * r) * spiralTerm k r)) +
          qInt 2 * (Polynomial.X ^ 3 * Polynomial.X ^ (2 * k + 4)) *
            (Polynomial.X ^ r * spiralTerm k r) := by ring
      _ = _ := by rw [← hp6]; ring
  rw [hsum_lhs, spiralSum_eq_prod_qInt]
  have hprod_rhs : (∏ j ∈ Finset.range (k + 1), qInt (2 * j + 3)) =
      qInt (2 * k + 3) * spiralTerm (k + 1) 0 := by
    rw [Finset.prod_range_succ, mul_comm]
    congr 1
    rw [spiralTerm_zero_eq_prod_odd, Finset.prod_range_succ']
    simp only [mul_zero, zero_add, qInt, Finset.sum_range_one, pow_zero, mul_one]
    rfl
  rw [hprod_rhs]
  have hq2 : qInt 2 = 1 + Polynomial.X := by simp [qInt, Finset.sum_range_succ]
  have hq3 : qInt 3 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    simp [qInt, Finset.sum_range_succ]
  have hq2k2 : (1 - Polynomial.X) * qInt (2 * k + 2) = 1 - Polynomial.X ^ (2 * k + 2) :=
    one_sub_X_mul_qInt (2 * k + 2)
  have hq2k3 : (1 - Polynomial.X) * qInt (2 * k + 3) = 1 - Polynomial.X ^ (2 * k + 3) :=
    one_sub_X_mul_qInt (2 * k + 3)
  have hm1 := spiralMoment1 k
  have hm2 := spiralMoment2 k
  have hp3 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 3) =
      Polynomial.X * Polynomial.X ^ (2 * k + 2) := by
    rw [show 2 * k + 3 = 1 + (2 * k + 2) by omega, pow_add, pow_one]
  have hp4 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 4) =
      Polynomial.X ^ 2 * Polynomial.X ^ (2 * k + 2) := by
    rw [show 2 * k + 4 = 2 + (2 * k + 2) by omega, pow_add]
  have hp6 : (Polynomial.X : Polynomial ℤ) ^ (2 * k + 6) =
      Polynomial.X ^ 4 * Polynomial.X ^ (2 * k + 2) := by
    rw [show 2 * k + 6 = 4 + (2 * k + 2) by omega, pow_add]
  set S := ∏ j ∈ Finset.range k, qInt (2 * (j + 1))
  set T0 := spiralTerm (k + 1) 0
  rw [hq2, hq3, hp3, hp4, hp6] at *
  linear_combination -Polynomial.X ^ 3 * hm2 + (1 + Polynomial.X) * Polynomial.X ^ 4 * Polynomial.X ^ (2 * k + 2) * hm1 +
    Polynomial.X ^ 3 * (1 - Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) * S * hq2k2 -
    Polynomial.X ^ 3 * (1 - Polynomial.X) * (1 + Polynomial.X) * T0 * hq2k3

/-! ## Section 2: Definition and structural properties of `spiralPerm k` -/

/-- A permutation `π : Perm (Fin n)` is **simple** if it contains no proper nontrivial
contiguous interval block mapping onto a contiguous value interval. -/
public def IsSimple {n : ℕ} (π : Perm (Fin n)) : Prop :=
  ∀ (i j lo : ℕ), i < j → j < n → j - i + 1 < n →
    ¬ (∀ t : Fin n, (i ≤ t.val ∧ t.val ≤ j) ↔ (lo ≤ (π t).val ∧ (π t).val ≤ lo + (j - i)))

private lemma separatingTree_pos {n : ℕ} : SeparatingTree n → 0 < n
  | .leaf => by omega
  | .directSum t₁ t₂ => Nat.add_pos_left (separatingTree_pos t₁) _
  | .skewSum t₁ t₂ => Nat.add_pos_left (separatingTree_pos t₁) _

/-- Every simple permutation of size `n ≥ 4` is non-separable (`¬ IsSeparable π`). -/
public theorem not_isSeparable_of_isSimple {n : ℕ} (hn : 4 ≤ n) {π : Perm (Fin n)}
    (hsim : IsSimple π) : ¬ IsSeparable π := by
  intro hsep
  obtain ⟨t, ht⟩ := exists_separatingTree (by omega) hsep
  rw [← ht] at hsim
  cases t with
  | leaf => omega
  | @directSum a b t₁ t₂ =>
    have ha : 0 < a := separatingTree_pos t₁
    have hb : 0 < b := separatingTree_pos t₂
    dsimp [SeparatingTree.toPerm] at hsim
    rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with ha2 | hb2
    · refine hsim 0 (a - 1) 0 (by omega) (by omega) (by omega) fun x ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · have hi : i.val ≤ a - 1 := by omega
        have hvi : ((directSumPerm t₁.toPerm t₂.toPerm) (Fin.castAdd b i)).val ≤ a - 1 := by
          rw [directSumPerm_castAdd]; simp only [Fin.val_castAdd]; omega
        simp only [Fin.val_castAdd, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
        exact ⟨fun _ ↦ hvi, fun _ ↦ hi⟩
      · have hj : ¬ a + j.val ≤ a - 1 := by omega
        have hvj : ¬ ((directSumPerm t₁.toPerm t₂.toPerm) (Fin.natAdd a j)).val ≤ a - 1 := by
          rw [directSumPerm_natAdd]; simp only [Fin.val_natAdd]; omega
        simp only [Fin.val_natAdd, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
        exact ⟨fun h ↦ (hj h).elim, fun h ↦ (hvj h).elim⟩
    · refine hsim a (a + b - 1) a (by omega) (by omega) (by omega) fun x ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · have hi : ¬ a ≤ i.val := by omega
        have hvi : ¬ a ≤ ((directSumPerm t₁.toPerm t₂.toPerm) (Fin.castAdd b i)).val := by
          rw [directSumPerm_castAdd]; simp only [Fin.val_castAdd]; omega
        simp only [Fin.val_castAdd]
        exact ⟨fun h ↦ (hi h.1).elim, fun h ↦ (hvi h.1).elim⟩
      · have hj1 : a ≤ a + j.val := by omega
        have hj2 : a + j.val ≤ a + b - 1 := by omega
        have hvj1 : a ≤ ((directSumPerm t₁.toPerm t₂.toPerm) (Fin.natAdd a j)).val := by
          rw [directSumPerm_natAdd]; simp only [Fin.val_natAdd]; omega
        have hvj2 : ((directSumPerm t₁.toPerm t₂.toPerm) (Fin.natAdd a j)).val ≤
            a + (a + b - 1 - a) := by
          rw [directSumPerm_natAdd]; simp only [Fin.val_natAdd]; omega
        simp only [Fin.val_natAdd]
        exact ⟨fun _ ↦ ⟨hvj1, hvj2⟩, fun _ ↦ ⟨hj1, hj2⟩⟩
  | @skewSum a b t₁ t₂ =>
    have ha : 0 < a := separatingTree_pos t₁
    have hb : 0 < b := separatingTree_pos t₂
    dsimp [SeparatingTree.toPerm] at hsim
    rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with ha2 | hb2
    · refine hsim 0 (a - 1) b (by omega) (by omega) (by omega) fun x ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · have hi : i.val ≤ a - 1 := by omega
        have hvi1 : b ≤ ((skewSumPerm t₁.toPerm t₂.toPerm) (Fin.castAdd b i)).val := by
          rw [skewSumPerm_castAdd]; simp
        have hvi2 : ((skewSumPerm t₁.toPerm t₂.toPerm) (Fin.castAdd b i)).val ≤ b + (a - 1) := by
          rw [skewSumPerm_castAdd]; simp; omega
        simp only [Fin.val_castAdd, Nat.zero_le, true_and, Nat.sub_zero]
        exact ⟨fun _ ↦ ⟨hvi1, hvi2⟩, fun _ ↦ hi⟩
      · have hj : ¬ a + j.val ≤ a - 1 := by omega
        have hvj : ¬ b ≤ ((skewSumPerm t₁.toPerm t₂.toPerm) (Fin.natAdd a j)).val := by
          rw [skewSumPerm_natAdd]; simp
        simp only [Fin.val_natAdd, Nat.zero_le, true_and, Nat.sub_zero]
        exact ⟨fun h ↦ (hj h).elim, fun h ↦ (hvj h.1).elim⟩
    · refine hsim a (a + b - 1) 0 (by omega) (by omega) (by omega) fun x ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · have hi : ¬ a ≤ i.val := by omega
        have hvi : ¬ ((skewSumPerm t₁.toPerm t₂.toPerm) (Fin.castAdd b i)).val ≤
            0 + (a + b - 1 - a) := by
          rw [skewSumPerm_castAdd]; simp; omega
        simp only [Fin.val_castAdd]
        exact ⟨fun h ↦ (hi h.1).elim, fun h ↦ (hvi h.2).elim⟩
      · have hj1 : a ≤ a + j.val := by omega
        have hj2 : a + j.val ≤ a + b - 1 := by omega
        have hvj : ((skewSumPerm t₁.toPerm t₂.toPerm) (Fin.natAdd a j)).val ≤
            0 + (a + b - 1 - a) := by
          rw [skewSumPerm_natAdd]; simp; omega
        simp only [Fin.val_natAdd, Nat.zero_le, true_and]
        exact ⟨fun _ ↦ hvj, fun _ ↦ ⟨hj1, hj2⟩⟩

/-- The infinite spiral simple permutation
`σ_k = (2, 4, 6, ..., 2k, 1, 2k+1, 2k-1, ..., 5, 3) ∈ S_{2k+1}`
(0-indexed: `i < k ↦ 2*i + 1`, `i = k ↦ 0`, `k < i ↦ 2*(2*k - i + 1)`). -/
public def spiralPerm (k : ℕ) : Perm (Fin (2 * k + 1)) where
  toFun i :=
    if h1 : i.val < k then ⟨2 * i.val + 1, by omega⟩
    else if h2 : i.val = k then ⟨0, by omega⟩
    else ⟨2 * (2 * k - i.val + 1), by have := i.isLt; omega⟩
  invFun v :=
    if h0 : v.val = 0 then ⟨k, by omega⟩
    else if h1 : v.val % 2 = 1 then ⟨v.val / 2, by have := v.isLt; omega⟩
    else ⟨2 * k + 1 - v.val / 2, by have := v.isLt; omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
      have ha : 2 * i.val + 1 ≠ 0 := by omega
      have hb : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [ha, hb, ↓reduceDIte]
      omega
    · by_cases h2 : i.val = k
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte]
        have ha : 2 * (2 * k - i.val + 1) ≠ 0 := by omega
        have hb : ¬ (2 * (2 * k - i.val + 1)) % 2 = 1 := by omega
        simp only [ha, hb, ↓reduceDIte]
        omega
  right_inv v := by
    have hv := v.isLt
    ext; dsimp only
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceDIte]
      simp
    · by_cases h1 : v.val % 2 = 1
      · simp only [h0, h1, ↓reduceDIte]
        have ha : v.val / 2 < k := by omega
        simp only [ha, ↓reduceDIte]
        omega
      · simp only [h0, h1, ↓reduceDIte]
        have ha : ¬ 2 * k + 1 - v.val / 2 < k := by omega
        have hb : ¬ 2 * k + 1 - v.val / 2 = k := by omega
        simp only [ha, hb, ↓reduceDIte]
        omega

public lemma spiralPerm_apply_val (k : ℕ) (i : Fin (2 * k + 1)) :
    (spiralPerm k i).val =
      if i.val < k then 2 * i.val + 1
      else if i.val = k then 0
      else 2 * (2 * k - i.val + 1) := by
  change (if h1 : i.val < k then (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 1))
    else if h2 : i.val = k then ⟨0, by omega⟩
    else ⟨2 * (2 * k - i.val + 1), by have := i.isLt; omega⟩).val = _
  split_ifs <;> rfl

public lemma spiralPerm_symm_val (k : ℕ) (v : Fin (2 * k + 1)) :
    ((spiralPerm k).symm v).val =
      if v.val = 0 then k
      else if v.val % 2 = 1 then v.val / 2
      else 2 * k + 1 - v.val / 2 := by
  change (if h0 : v.val = 0 then (⟨k, by omega⟩ : Fin (2 * k + 1))
    else if h1 : v.val % 2 = 1 then ⟨v.val / 2, by have := v.isLt; omega⟩
    else ⟨2 * k + 1 - v.val / 2, by have := v.isLt; omega⟩).val = _
  split_ifs <;> rfl

/-- Exact one-line inversion set characterization of `spiralPerm k`:
`(a, b) ∈ invSet (spiralPerm k) ↔ a < b ∧ ((a = 0 ∧ b % 2 = 1) ∨ (0 < a ∧ a % 2 = 0))`. -/
public lemma mem_invSet_spiralPerm (k : ℕ) {a b : Fin (2 * k + 1)} :
    (a, b) ∈ invSet (spiralPerm k) ↔
      a.val < b.val ∧ ((a.val = 0 ∧ b.val % 2 = 1) ∨ (0 < a.val ∧ a.val % 2 = 0)) := by
  rw [mem_invSet_mk, Fin.lt_def, Fin.lt_def, spiralPerm_symm_val, spiralPerm_symm_val]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs <;> omega

/-- **Simplicity Theorem**: `spiralPerm k` is simple (an irreducible atom of substitution
decomposition) for every `k ≥ 2`. -/
public theorem isSimple_spiralPerm {k : ℕ} (hk : 2 ≤ k) : IsSimple (spiralPerm k) := by
  intro i j lo hij hjn hlen hblk
  -- Case 1: `k ∈ [i, j]`
  by_cases hk_in : i ≤ k ∧ k ≤ j
  · -- Position `k` maps to `0`, so `lo = 0`
    have h0_in : lo ≤ (spiralPerm k ⟨k, by omega⟩).val ∧
        (spiralPerm k ⟨k, by omega⟩).val ≤ lo + (j - i) := (hblk ⟨k, by omega⟩).mp hk_in
    rw [spiralPerm_apply_val] at h0_in
    simp only [lt_self_iff_false, ↓reduceIte] at h0_in
    have hlo0 : lo = 0 := by omega
    subst hlo0
    -- Value `1` lies in `[0, j - i]` (since `j - i ≥ 1`), so its preimage position `0` is in `[i, j]`
    have h1_in : i ≤ (0 : Fin (2 * k + 1)).val ∧ (0 : Fin (2 * k + 1)).val ≤ j := by
      apply (hblk ⟨0, by omega⟩).mpr
      rw [spiralPerm_apply_val]
      simp only [show (0 : ℕ) < k by omega, ↓reduceIte]
      omega
    have hi0 : i = 0 := by exact Nat.eq_zero_of_le_zero h1_in.1
    subst hi0
    by_cases hjk : j = k
    · -- Then `V = [0, k]` contains `2` (since `k ≥ 2`), whose preimage position is `2*k > k = j`!
      have h2_in : 0 ≤ (⟨2 * k, by omega⟩ : Fin (2 * k + 1)).val ∧
          (⟨2 * k, by omega⟩ : Fin (2 * k + 1)).val ≤ j := by
        apply (hblk ⟨2 * k, by omega⟩).mpr
        rw [spiralPerm_apply_val]
        simp only [show ¬ 2 * k < k by omega, show ¬ 2 * k = k by omega, ↓reduceIte]
        omega
      dsimp only at h2_in; omega
    · -- Then `k + 1 ≤ j`, so position `k + 1 ∈ [0, j]` maps to value `2 * k ∈ [0, j]`, forcing `j ≥ 2 * k`!
      have hmax := (hblk ⟨k + 1, by omega⟩).mp ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [spiralPerm_apply_val] at hmax
      simp only [show ¬ k + 1 < k by omega, show ¬ k + 1 = k by omega, ↓reduceIte] at hmax
      omega
  · -- Either `j < k` or `k < i`
    by_cases hjk : j < k
    · -- Positions `i` and `i + 1` map to `2*i + 1` and `2*i + 3`, so `2*i + 2 ∈ [lo, lo + (j - i)]`!
      have h1 := (hblk ⟨i, by omega⟩).mp ⟨le_rfl, by dsimp only; omega⟩
      have h2 := (hblk ⟨i + 1, by omega⟩).mp ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [spiralPerm_apply_val] at h1 h2
      simp only [show i < k by omega, show i + 1 < k by omega, ↓reduceIte] at h1 h2
      -- Value `2 * i + 2` sits at position `2 * k - i > k > j`!
      have hmid := (hblk ⟨2 * k - i, by omega⟩).mpr (by
        rw [spiralPerm_apply_val]
        simp only [show ¬ 2 * k - i < k by omega, show ¬ 2 * k - i = k by omega, ↓reduceIte]
        omega)
      dsimp only at hmid; omega
    · -- `k < i`: positions `i` and `i + 1` map to `2*(2*k - i + 1)` and `2*(2*k - i)`,
      -- so odd value `2*(2*k - i) + 1` lies between them, whose position `2*k - i < k < i`!
      have hki : k < i := by omega
      have h1 := (hblk ⟨i, by omega⟩).mp ⟨le_rfl, by dsimp only; omega⟩
      have h2 := (hblk ⟨i + 1, by omega⟩).mp ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [spiralPerm_apply_val] at h1 h2
      simp only [show ¬ i < k by omega, show ¬ i = k by omega,
        show ¬ i + 1 < k by omega, show ¬ i + 1 = k by omega, ↓reduceIte] at h1 h2
      have hmid := (hblk ⟨2 * k - i, by omega⟩).mpr (by
        rw [spiralPerm_apply_val]
        simp only [show 2 * k - i < k by omega, ↓reduceIte]
        omega)
      dsimp only at hmid; omega

/-- `spiralPerm k` contains the pattern `2413` (at positions `0 < 1 < k < 2*k`), hence is
never separable for any `k ≥ 2`. -/
public theorem not_isSeparable_spiralPerm {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSeparable (spiralPerm k) := by
  intro hsep
  apply hsep.1
  let f : Fin 4 → Fin (2 * k + 1) :=
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k, by omega⟩, ⟨2 * k, by omega⟩]
  have hf_mono : StrictMono f := by
    intro a b hab
    change (f a).val < (f b).val
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab ⊢ <;> simp at hab ⊢ <;> omega
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  have hv0 : (spiralPerm k (f 0)).val = 1 := by
    rw [spiralPerm_apply_val]; simp [f, show 0 < k by omega]
  have hv1 : (spiralPerm k (f 1)).val = 3 := by
    rw [spiralPerm_apply_val]; simp [f, show 1 < k by omega]
  have hv2 : (spiralPerm k (f 2)).val = 0 := by
    rw [spiralPerm_apply_val]; simp [f]
  have hv3 : (spiralPerm k (f 3)).val = 2 := by
    rw [spiralPerm_apply_val]
    have h1 : ¬ 2 * k < k := by omega
    have h2 : ¬ 2 * k = k := by omega
    simp [f, h1, h2]
  change (spiralPerm k (f a)).val < (spiralPerm k (f b)).val ↔
    (pattern2413 a).val < (pattern2413 b).val
  fin_cases a <;> fin_cases b <;>
    simp [hv0, hv1, hv2, hv3, pattern2413_apply]

/-- `spiralPerm k` is NOT an involution for any `k ≥ 2`. -/
public theorem not_involution_spiralPerm {k : ℕ} (hk : 2 ≤ k) :
    (spiralPerm k)⁻¹ ≠ spiralPerm k := by
  intro h
  have hv := congrArg (fun p : Perm (Fin (2 * k + 1)) ↦ (p ⟨1, by omega⟩).val) h
  change ((spiralPerm k).symm ⟨1, by omega⟩).val = (spiralPerm k ⟨1, by omega⟩).val at hv
  rw [spiralPerm_symm_val, spiralPerm_apply_val] at hv
  simp [show 1 < k by omega] at hv

/-- `spiralPerm k` is NOT a reverse-complement involution for any `k ≥ 3`. -/
public theorem not_rcInvolution_spiralPerm {k : ℕ} (hk : 3 ≤ k) :
    (spiralPerm k)⁻¹ ≠ reversePerm * spiralPerm k * reversePerm := by
  intro h
  have hv := congrArg (fun p : Perm (Fin (2 * k + 1)) ↦ (p ⟨0, by omega⟩).val) h
  change ((spiralPerm k).symm ⟨0, by omega⟩).val =
    (reversePerm (spiralPerm k (reversePerm ⟨0, by omega⟩))).val at hv
  rw [spiralPerm_symm_val, reversePerm_apply, Fin.val_rev, spiralPerm_apply_val,
    reversePerm_apply, Fin.val_rev] at hv
  simp only [↓reduceIte] at hv
  have h1 : ¬ 2 * k + 1 - (0 + 1) < k := by omega
  have h2 : ¬ 2 * k + 1 - (0 + 1) = k := by omega
  simp only [h1, h2, ↓reduceIte] at hv
  omega

/-- `spiralPerm k` has ZERO adjacent value-descents (`adjValDescentCount = 0`). -/
public theorem adjValDescentCount_spiralPerm (k : ℕ) :
    adjValDescentCount (spiralPerm k) = 0 := by
  unfold adjValDescentCount adjValDescentSet
  rw [Finset.card_eq_zero]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hi, h1, h2⟩
  rw [mem_invSet_spiralPerm] at h1 h2
  dsimp only at h1 h2
  omega

/-- `spiralPerm k` has EXACTLY `k - 2` adjacent position-descents (`k ≥ 2`),
arising from the contiguous descending odd block `2k+1 > 2k-1 > ⋯ > 3`. -/
public theorem adjPosDescentCount_spiralPerm {k : ℕ} (hk : 2 ≤ k) :
    adjPosDescentCount (spiralPerm k) = k - 2 := by
  rw [adjPosDescentCount_eq]
  have hfilt :
      (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
        ∃ hi : i.val + 2 < 2 * k + 1,
          spiralPerm k ⟨i.val + 1, by omega⟩ < spiralPerm k i ∧
          spiralPerm k ⟨i.val + 2, hi⟩ < spiralPerm k ⟨i.val + 1, by omega⟩) =
      Finset.univ.filter fun i : Fin (2 * k + 1) ↦ k + 1 ≤ i.val ∧ i.val + 2 < 2 * k + 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, spiralPerm_apply_val]
    constructor
    · rintro ⟨hi, h1, h2⟩
      split_ifs at h1 h2 <;> omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨hhi, ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
  rw [hfilt]
  have hbij :
      (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ k + 1 ≤ i.val ∧ i.val + 2 < 2 * k + 1).card =
      (Finset.Ico (k + 1) (2 * k - 1)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
      exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- **Universal Non-Self-Duality Theorem**: for EVERY `k ≥ 3` (all odd `n = 2k + 1 ≥ 7`),
the lower weak Bruhat poset `Λ_{σ_k}` is **NOT self-dual** (`Λ_{σ_k} ≇ Λ_{σ_k}^{op}`). -/
public theorem not_isSelfDualLowerInterval_spiralPerm {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsSelfDualLowerInterval (spiralPerm k) := by
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  rw [adjPosDescentCount_spiralPerm (by omega), adjValDescentCount_spiralPerm] at heq
  omega

/-! ## Section 3: Exact linear-extension bijection and `rankGenLower_spiralPerm` -/

/-- Inversion count of a finite sequence `f : Fin M → Fin N`. -/
public def funcInv {M N : ℕ} (f : Fin M → Fin N) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin M × Fin M ↦ p.1 < p.2 ∧ f p.2 < f p.1).card

public lemma funcInv_perm {n : ℕ} (u : Perm (Fin n)) : funcInv u = length u := by
  unfold funcInv length
  refine Finset.card_bij (fun p _ ↦ (u p.2, u p.1)) ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨h12, hgt⟩
    rw [mem_invSet_mk, u.symm_apply_apply, u.symm_apply_apply]
    exact ⟨hgt, h12⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (u.injective heq.2) (u.injective heq.1)
  · intro q hq
    rw [mem_invSet_mk] at hq
    refine ⟨(u.symm q.2, u.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2, ?_⟩, ?_⟩
    · rw [u.apply_symm_apply, u.apply_symm_apply]; exact hq.1
    · exact Prod.ext (u.apply_symm_apply q.1) (u.apply_symm_apply q.2)

public lemma succAbove_lt_iff {M : ℕ} (idx : Fin (M + 1)) (i : Fin M) :
    idx.succAbove i < idx ↔ i.val < idx.val := by
  rw [Fin.succAbove]
  split_ifs with h
  · have h' : i.val < idx.val := h
    simp [Fin.lt_def, h']
  · have h' : idx.val ≤ i.val := by
      have : ¬ i.val < idx.val := h
      omega
    simp only [Fin.lt_def, Fin.val_succ]
    omega

public lemma lt_succAbove_iff {M : ℕ} (idx : Fin (M + 1)) (i : Fin M) :
    idx < idx.succAbove i ↔ idx.val ≤ i.val := by
  have hne : idx.succAbove i ≠ idx := Fin.succAbove_ne idx i
  have hlt := succAbove_lt_iff idx i
  constructor
  · intro h
    by_contra h1
    exact lt_asymm h (hlt.mpr (by omega))
  · intro h
    rcases lt_trichotomy idx (idx.succAbove i) with h1 | h1 | h1
    · exact h1
    · exact absurd h1.symm hne
    · exact absurd (hlt.mp h1) (by omega)

/-- Non-dependent insertion at position `idx` into `f : Fin M → Fin N`. -/
public def insertFin {M N : ℕ} (idx : Fin (M + 1)) (v : Fin N) (f : Fin M → Fin N) :
    Fin (M + 1) → Fin N :=
  Fin.insertNth (α := fun _ ↦ Fin N) idx v f

/-- Non-dependent removal of position `idx` from `g : Fin (M + 1) → Fin N`. -/
public def removeFin {M N : ℕ} (idx : Fin (M + 1)) (g : Fin (M + 1) → Fin N) : Fin M → Fin N :=
  fun i ↦ g (idx.succAbove i)

public lemma insertFin_apply_same {M N : ℕ} (idx : Fin (M + 1)) (v : Fin N) (f : Fin M → Fin N) :
    insertFin idx v f idx = v :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin N) idx v f

public lemma insertFin_apply_succAbove {M N : ℕ} (idx : Fin (M + 1)) (v : Fin N)
    (f : Fin M → Fin N) (i : Fin M) :
    insertFin idx v f (idx.succAbove i) = f i :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N) idx v f i

public lemma removeFin_insertFin {M N : ℕ} (idx : Fin (M + 1)) (v : Fin N) (f : Fin M → Fin N) :
    removeFin idx (insertFin idx v f) = f := by
  funext i; exact insertFin_apply_succAbove idx v f i

public lemma insertFin_self_removeFin {M N : ℕ} (idx : Fin (M + 1)) (g : Fin (M + 1) → Fin N) :
    insertFin idx (g idx) (removeFin idx g) = g := by
  funext p
  by_cases h : p = idx
  · rw [h]; exact insertFin_apply_same idx (g idx) (removeFin idx g)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
    exact insertFin_apply_succAbove idx (g idx) (removeFin idx g) i

/-- Exact inversion increment formula for `insertFin`:
inserting `v` at position `idx` into `f : Fin M → Fin N` adds inversions with larger values
before `idx` and smaller values at/after `idx`. -/
public lemma funcInv_insertFin {M N : ℕ} (f : Fin M → Fin N) (idx : Fin (M + 1)) (v : Fin N) :
    funcInv (insertFin idx v f) =
      funcInv f +
        ((Finset.univ : Finset (Fin M)).filter fun i ↦ i.val < idx.val ∧ v < f i).card +
        ((Finset.univ : Finset (Fin M)).filter fun i ↦ idx.val ≤ i.val ∧ f i < v).card := by
  let g := insertFin idx v f
  let S := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (M + 1) × Fin (M + 1) ↦
    p.1 < p.2 ∧ g p.2 < g p.1
  let S₀ := S.filter fun p ↦ p.1 ≠ idx ∧ p.2 ≠ idx
  let S₁ := S.filter fun p ↦ p.2 = idx
  let S₂ := S.filter fun p ↦ p.1 = idx
  have hpart : S = S₀ ∪ S₁ ∪ S₂ := by
    ext p
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
      by_cases h1 : p.1 = idx
      · exact Or.inr ⟨hp, h1⟩
      · by_cases h2 : p.2 = idx
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  have hd02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2] at hlt
    exact lt_irrefl _ hlt
  have hS₀ : S₀.card = funcInv f := by
    unfold funcInv
    symm
    refine Finset.card_bij (fun p _ ↦ (idx.succAbove p.1, idx.succAbove p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h12, hgt⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Fin.succAbove_ne idx p.1, Fin.succAbove_ne idx p.2⟩
      · exact Fin.succAbove_lt_succAbove_iff.mpr h12
      · simp only [g, insertFin_apply_succAbove]; exact hgt
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.succAbove_right_injective heq.1) (Fin.succAbove_right_injective heq.2)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, h1, h2⟩
      rcases (Finset.mem_filter.mp hqS).2 with ⟨hlt, hgt⟩
      obtain ⟨i, hi_eq⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨j, hj_eq⟩ := Fin.exists_succAbove_eq h2
      have hq_eq : q = (idx.succAbove i, idx.succAbove j) := Prod.ext hi_eq.symm hj_eq.symm
      rw [hq_eq] at hlt hgt
      simp only [g, insertFin_apply_succAbove] at hgt
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.succAbove_lt_succAbove_iff.mp hlt, hgt⟩, hq_eq.symm⟩
  have hS₁ : S₁.card = ((Finset.univ : Finset (Fin M)).filter fun i ↦ i.val < idx.val ∧ v < f i).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ (idx.succAbove i, idx)) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact (succAbove_lt_iff idx i).mpr hlt
      · simp only [g, insertFin_apply_same, insertFin_apply_succAbove]; exact hv
    · intro i₁ _ i₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Fin.succAbove_right_injective heq.1
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, h2⟩
      rcases (Finset.mem_filter.mp hqS).2 with ⟨hlt, hgt⟩
      have h1 : q.1 ≠ idx := by intro h; rw [h, h2] at hlt; exact lt_irrefl _ hlt
      obtain ⟨i, hi_eq⟩ := Fin.exists_succAbove_eq h1
      have hq_eq : q = (idx.succAbove i, idx) := Prod.ext hi_eq.symm h2
      rw [hq_eq] at hlt hgt
      simp only [g, insertFin_apply_same, insertFin_apply_succAbove] at hgt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (succAbove_lt_iff idx i).mp hlt, hgt⟩, hq_eq.symm⟩
  have hS₂ : S₂.card = ((Finset.univ : Finset (Fin M)).filter fun i ↦ idx.val ≤ i.val ∧ f i < v).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ (idx, idx.succAbove i)) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hle, hv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact (lt_succAbove_iff idx i).mpr hle
      · simp only [g, insertFin_apply_same, insertFin_apply_succAbove]; exact hv
    · intro i₁ _ i₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Fin.succAbove_right_injective heq.2
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, h1⟩
      rcases (Finset.mem_filter.mp hqS).2 with ⟨hlt, hgt⟩
      have h2 : q.2 ≠ idx := by intro h; rw [h1, h] at hlt; exact lt_irrefl _ hlt
      obtain ⟨i, hi_eq⟩ := Fin.exists_succAbove_eq h2
      have hq_eq : q = (idx, idx.succAbove i) := Prod.ext h1 hi_eq.symm
      rw [hq_eq] at hlt hgt
      simp only [g, insertFin_apply_same, insertFin_apply_succAbove] at hgt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_succAbove_iff idx i).mp hlt, hgt⟩, hq_eq.symm⟩
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01, hS₀, hS₁, hS₂]

/-- Downward-closed subset lemma on `Fin M`: if every element of `P` is strictly less than every
element outside `P`, then `P = {p : Fin M | p.val < P.card}`. -/
private lemma finset_eq_Iio_card_of_lt_outside {M : ℕ} (P : Finset (Fin M))
    (hdown : ∀ p ∈ P, ∀ q ∉ P, p < q) :
    ∀ p : Fin M, p ∈ P ↔ p.val < P.card := by
  let I : Finset (Fin M) := Finset.univ.filter fun p ↦ p.val < P.card
  have hI_card : I.card = P.card := by
    have hle : P.card ≤ M := by
      simpa using Finset.card_le_univ P
    calc I.card = (Finset.range P.card).card := by
          symm
          refine Finset.card_bij (fun t ht ↦ ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hle⟩)
            ?_ ?_ ?_
          · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
          · intro t₁ _ t₂ _ h; exact congrArg Fin.val h
          · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, by ext; rfl⟩
      _ = P.card := Finset.card_range _
  have hsub : I ⊆ P := by
    intro q hq
    by_contra hq_not
    have hex : ∃ p ∈ P, p ∉ I := by
      by_contra hall
      push Not at hall
      have hPI : P ⊆ I := hall
      have hss : P ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hPI, fun h ↦ hq_not (h ▸ hq)⟩
      exact absurd (Finset.card_lt_card hss) (by omega)
    rcases hex with ⟨p, hpP, hpI⟩
    have hlt := hdown p hpP q hq_not
    have hq_val : q.val < P.card := (Finset.mem_filter.mp hq).2
    have hp_val : ¬ p.val < P.card := fun h ↦ hpI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have : p.val < q.val := hlt
    omega
  have hEq : P = I := (Finset.eq_of_subset_of_card_le hsub hI_card.ge).symm
  intro p
  conv_lhs => rw [hEq]
  simp [I]

/-- Partial linear extension of `spiralPerm k` with `0` placed after `r` odd values (`r ≤ k`)
and the `m` largest positive even values `{2*(k-m+1), ..., 2*k}` already inserted (`m ≤ k`). -/
private structure ValidPartial (k r m : ℕ) (f : Fin (k + 1 + m) → Fin (2 * k + 1)) : Prop where
  inj : Function.Injective f
  range_iff : ∀ x : Fin (2 * k + 1),
    (∃ p, f p = x) ↔ x.val = 0 ∨ x.val % 2 = 1 ∨ 2 * (k - m + 1) ≤ x.val
  odds_mono : ∀ p₁ p₂, (f p₁).val % 2 = 1 → (f p₂).val % 2 = 1 → f p₁ < f p₂ → p₁ < p₂
  zero_split : ∀ p₀ p₁, (f p₀).val = 0 → (f p₁).val % 2 = 1 → (p₁ < p₀ ↔ (f p₁).val < 2 * r)
  even_right : ∀ pe px, 0 < (f pe).val → (f pe).val % 2 = 0 →
    ((f px).val = 0 ∨ ((f px).val % 2 = 1 ∧ f px < f pe)) → px < pe

private noncomputable def preZero {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) : Fin (k + 1 + m) :=
  ((hf.range_iff ⟨0, by omega⟩).mpr (Or.inl rfl)).choose

private lemma apply_preZero {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) : f (preZero hf) = ⟨0, by omega⟩ :=
  ((hf.range_iff ⟨0, by omega⟩).mpr (Or.inl rfl)).choose_spec

private lemma val_apply_preZero {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) : (f (preZero hf)).val = 0 :=
  congrArg Fin.val (apply_preZero hf)

private noncomputable def preOdd {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) (a : ℕ) (ha : a < k) : Fin (k + 1 + m) :=
  ((hf.range_iff ⟨2 * a + 1, by omega⟩).mpr (Or.inr (Or.inl (by dsimp only; omega)))).choose

private lemma apply_preOdd {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) (a : ℕ) (ha : a < k) :
    f (preOdd hf a ha) = ⟨2 * a + 1, by omega⟩ :=
  ((hf.range_iff ⟨2 * a + 1, by omega⟩).mpr (Or.inr (Or.inl (by dsimp only; omega)))).choose_spec

private lemma val_apply_preOdd {k r m : ℕ} {f : Fin (k + 1 + m) → Fin (2 * k + 1)}
    (hf : ValidPartial k r m f) (a : ℕ) (ha : a < k) :
    (f (preOdd hf a ha)).val = 2 * a + 1 :=
  congrArg Fin.val (apply_preOdd hf a ha)

/-- Key Anchor Lemma: for `ValidPartial k r m f` (`r ≤ k`, `m < k`, `j = k - 1 - m`),
the indices `p.val ≤ max r (j + 1)` are precisely `{p | f p = 0 ∨ (f p odd ∧ f p < 2 * max r (j + 1))}`. -/
private lemma validPartial_anchor_iff {k r m : ℕ} (hr : r ≤ k) (hm : m < k)
    {f : Fin (k + 1 + m) → Fin (2 * k + 1)} (hf : ValidPartial k r m f)
    (p : Fin (k + 1 + m)) :
    p.val ≤ max r (k - m) ↔
      (f p).val = 0 ∨ ((f p).val % 2 = 1 ∧ (f p).val < 2 * max r (k - m)) := by
  let A : ℕ := max r (k - m)
  have hA_le : A ≤ k := by dsimp [A]; omega
  let P : Finset (Fin (k + 1 + m)) := Finset.univ.filter fun x ↦
    (f x).val = 0 ∨ ((f x).val % 2 = 1 ∧ (f x).val < 2 * A)
  -- Step 1: `P` is downward-closed
  have hdown : ∀ x ∈ P, ∀ y ∉ P, x < y := by
    intro x hx y hy
    have hx' : (f x).val = 0 ∨ ((f x).val % 2 = 1 ∧ (f x).val < 2 * A) := (Finset.mem_filter.mp hx).2
    have hy' : (f y).val ≠ 0 ∧ ¬ ((f y).val % 2 = 1 ∧ (f y).val < 2 * A) := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hy
      exact hy
    by_cases hy_odd : (f y).val % 2 = 1
    · have hy_ge : 2 * A ≤ (f y).val := by omega
      rcases hx' with hx0 | ⟨hx_odd, hx_lt⟩
      · have hnot : ¬ y < x := by
          rw [hf.zero_split x y hx0 hy_odd]
          have : 2 * r ≤ 2 * A := by dsimp [A]; omega
          omega
        have hne : x ≠ y := fun h ↦ hy'.1 (h ▸ hx0)
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      · exact hf.odds_mono x y hx_odd hy_odd (Fin.lt_def.mpr (by omega))
    · have hy_even : (f y).val % 2 = 0 := by omega
      have hy_pos : 0 < (f y).val := by omega
      have hy_in := (hf.range_iff (f y)).mp ⟨y, rfl⟩
      have hy_ge : 2 * (k - m + 1) ≤ (f y).val := by omega
      rcases hx' with hx0 | ⟨hx_odd, hx_lt⟩
      · exact hf.even_right y x hy_pos hy_even (Or.inl hx0)
      · by_cases hxr : (f x).val < 2 * r
        · have hxp0 : x < preZero hf := (hf.zero_split (preZero hf) x (val_apply_preZero hf) hx_odd).mpr hxr
          have hp0y : preZero hf < y := hf.even_right y (preZero hf) hy_pos hy_even (Or.inl (val_apply_preZero hf))
          exact lt_trans hxp0 hp0y
        · have hx_lt2 : (f x).val < 2 * (k - m) := by dsimp [A] at hx_lt; omega
          exact hf.even_right y x hy_pos hy_even (Or.inr ⟨hx_odd, Fin.lt_def.mpr (by omega)⟩)
  -- Step 2: `P.card = A + 1`
  have hcard : P.card = A + 1 := by
    have hvals : P.card = (Finset.range (A + 1)).card := by
      symm
      refine Finset.card_bij
        (fun t ht ↦
          if ht0 : t = 0 then preZero hf
          else preOdd hf (t - 1) (by rw [Finset.mem_range] at ht; omega)) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_range] at ht
        split_ifs with ht0
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (val_apply_preZero hf)⟩
        · have hv := val_apply_preOdd hf (t - 1) (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by omega, by omega⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_range] at ht₁ ht₂
        have hf_eq := congrArg (fun p ↦ (f p).val) heq
        split_ifs at hf_eq with h1 h2 h2
        · omega
        · rw [val_apply_preZero hf, val_apply_preOdd hf] at hf_eq; omega
        · rw [val_apply_preOdd hf, val_apply_preZero hf] at hf_eq; omega
        · rw [val_apply_preOdd hf, val_apply_preOdd hf] at hf_eq; omega
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with hx0 | ⟨hx_odd, hx_lt⟩
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [↓reduceDIte]
          apply hf.inj; rw [apply_preZero hf]; exact Fin.ext hx0.symm
        · refine ⟨(f x).val / 2 + 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hne0 : (f x).val / 2 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          apply hf.inj; rw [apply_preOdd hf]; exact Fin.ext (by dsimp only; omega)
    rw [hvals, Finset.card_range]
  have hiff := finset_eq_Iio_card_of_lt_outside P hdown p
  rw [hcard] at hiff
  have hle_iff : p.val ≤ A ↔ p.val < A + 1 := by omega
  change p.val ≤ A ↔ (f p).val = 0 ∨ ((f p).val % 2 = 1 ∧ (f p).val < 2 * A)
  rw [hle_iff, ← hiff]
  simp [P]

/-- Bound on insertion slots when inserting `2 * (k - m)` at step `m` (`0 ≤ m < k`):
`spiralBound k r m = (k + 1 + m) - max r (k - m)`. -/
private def spiralStepBound (k r m : ℕ) : ℕ :=
  (k + 1 + m) - max r (k - m)

private lemma spiralStepBound_eq {k r m : ℕ} (hr : r ≤ k) (hm : m < k) :
    spiralStepBound k r m =
      if k - 1 - m < r then 2 * k - r - (k - 1 - m) else 2 * m + 1 := by
  unfold spiralStepBound
  split_ifs <;> omega

/-- One-step insertion bijection:
`ValidPartial k r (m + 1)` bijects with `ValidPartial k r m × Fin (spiralStepBound k r m)`
with exact inversion increment `(r - (k - m)) + d`. -/
private lemma validPartial_step_sum {k r m : ℕ} (hr : r ≤ k) (hm : m < k) :
    open Classical in
    (∑ f ∈ Finset.univ.filter (ValidPartial k r (m + 1)),
        (Polynomial.X : Polynomial ℤ) ^ funcInv f) =
      (Polynomial.X : Polynomial ℤ) ^ (r - (k - m)) * qInt (spiralStepBound k r m) *
      (∑ f ∈ Finset.univ.filter (ValidPartial k r m),
        (Polynomial.X : Polynomial ℤ) ^ funcInv f) := by
  classical
  let A : ℕ := max r (k - m)
  let B : ℕ := spiralStepBound k r m
  let v : Fin (2 * k + 1) := ⟨2 * (k - m), by omega⟩
  have hA_lt : A < k + 1 + m := by dsimp [A]; omega
  have hAB : A + B = k + 1 + m := by dsimp [A, B, spiralStepBound]; omega
  -- Helper: inserting `v` at `idx` (`A < idx.val`) preserves `ValidPartial` and increments `funcInv` by `(r - (k - m)) + (idx.val - (A + 1))`
  have hins_valid : ∀ (f : Fin (k + 1 + m) → Fin (2 * k + 1)) (d : Fin B),
      ValidPartial k r m f →
      ValidPartial k r (m + 1) (insertFin (⟨A + 1 + d.val, by have := d.isLt; omega⟩ : Fin (k + 1 + m + 1)) v f) := by
    intro f d hf
    let idx : Fin (k + 1 + m + 1) := ⟨A + 1 + d.val, by have := d.isLt; omega⟩
    have hv_not_mem : ∀ i : Fin (k + 1 + m), f i ≠ v := by
      intro i hi
      have hmem := (hf.range_iff v).mp ⟨i, hi⟩
      dsimp only [v] at hmem
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- injectivity
      intro p₁ p₂ heq
      by_cases h1 : p₁ = idx
      · subst h1
        by_cases h2 : p₂ = idx
        · exact h2.symm
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h2
          rw [insertFin_apply_same, insertFin_apply_succAbove] at heq
          exact absurd heq.symm (hv_not_mem i)
      · obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq h1
        by_cases h2 : p₂ = idx
        · subst h2
          rw [insertFin_apply_same, insertFin_apply_succAbove] at heq
          exact absurd heq (hv_not_mem i₁)
        · obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq h2
          rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at heq
          rw [hf.inj heq]
    · -- range_iff
      intro x
      constructor
      · rintro ⟨p, hp⟩
        by_cases h1 : p = idx
        · subst h1
          rw [insertFin_apply_same] at hp
          have hvx : x.val = 2 * (k - m) := by rw [← hp]
          right; right; omega
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h1
          rw [insertFin_apply_succAbove] at hp
          have hmem := (hf.range_iff x).mp ⟨i, hp⟩
          rcases hmem with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by omega))
      · intro hx
        by_cases hxv : x = v
        · exact ⟨idx, by rw [hxv, insertFin_apply_same]⟩
        · have hx' : x.val = 0 ∨ x.val % 2 = 1 ∨ 2 * (k - m + 1) ≤ x.val := by
            have hne : x.val ≠ 2 * (k - m) := fun h ↦ hxv (Fin.ext h)
            rcases hx with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hodd : x.val % 2 = 1
              · exact Or.inr (Or.inl hodd)
              · exact Or.inr (Or.inr (by omega))
          obtain ⟨i, hi⟩ := (hf.range_iff x).mpr hx'
          exact ⟨idx.succAbove i, by rw [insertFin_apply_succAbove, hi]⟩
    · -- odds_mono
      intro p₁ p₂ ho1 ho2 hlt
      have h1 : p₁ ≠ idx := by intro h; subst h; rw [insertFin_apply_same] at ho1; dsimp only [v] at ho1; omega
      have h2 : p₂ ≠ idx := by intro h; subst h; rw [insertFin_apply_same] at ho2; dsimp only [v] at ho2; omega
      obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq h2
      rw [insertFin_apply_succAbove] at ho1 ho2
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at hlt
      exact Fin.succAbove_lt_succAbove_iff.mpr (hf.odds_mono i₁ i₂ ho1 ho2 hlt)
    · -- zero_split
      intro p₀ p₁ hz ho
      have h0 : p₀ ≠ idx := by intro h; subst h; rw [insertFin_apply_same] at hz; dsimp only [v] at hz; omega
      have h1 : p₁ ≠ idx := by intro h; subst h; rw [insertFin_apply_same] at ho; dsimp only [v] at ho; omega
      obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq h0
      obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq h1
      rw [insertFin_apply_succAbove] at hz ho ⊢
      rw [Fin.succAbove_lt_succAbove_iff]
      exact hf.zero_split i₀ i₁ hz ho
    · -- even_right
      intro pe px hpos hev hx
      have hx_ne : px ≠ idx := by
        intro h; subst h
        rw [insertFin_apply_same] at hx
        dsimp only [v] at hx
        omega
      obtain ⟨ix, rfl⟩ := Fin.exists_succAbove_eq hx_ne
      rw [insertFin_apply_succAbove] at hx
      by_cases he : pe = idx
      · subst he
        rw [insertFin_apply_same] at hx
        have hix_le : ix.val ≤ A := by
          rw [validPartial_anchor_iff hr hm hf]
          rcases hx with h | ⟨hodd, hlt⟩
          · exact Or.inl h
          · exact Or.inr ⟨hodd, by dsimp only [A, v] at hlt ⊢; have : (f ix).val < 2 * (k - m) := hlt; omega⟩
        exact (succAbove_lt_iff idx ix).mpr (by dsimp only [idx]; omega)
      · obtain ⟨ie, rfl⟩ := Fin.exists_succAbove_eq he
        rw [insertFin_apply_succAbove] at hpos hev hx
        exact Fin.succAbove_lt_succAbove_iff.mpr (hf.even_right ie ix hpos hev hx)
  -- Helper: exact `funcInv` increment!
  have hins_inv : ∀ (f : Fin (k + 1 + m) → Fin (2 * k + 1)) (d : Fin B),
      ValidPartial k r m f →
      funcInv (insertFin (⟨A + 1 + d.val, by have := d.isLt; omega⟩ : Fin (k + 1 + m + 1)) v f) =
        funcInv f + (r - (k - m)) + d.val := by
    intro f d hf
    let idx : Fin (k + 1 + m + 1) := ⟨A + 1 + d.val, by have := d.isLt; omega⟩
    rw [funcInv_insertFin f idx v]
    -- Every `i` with `A < i.val` has `v < f i`!
    have hgt_after : ∀ i : Fin (k + 1 + m), A < i.val → v < f i := by
      intro i hi
      have hnot := (validPartial_anchor_iff hr hm hf i).not.mp (by omega)
      push Not at hnot
      have hmem := (hf.range_iff (f i)).mp ⟨i, rfl⟩
      exact Fin.lt_def.mpr (by dsimp only [v, A] at hnot ⊢; omega)
    -- Second filter (`idx.val ≤ i.val ∧ f i < v`) is EMPTY!
    have h2 : ((Finset.univ : Finset (Fin (k + 1 + m))).filter fun i ↦ idx.val ≤ i.val ∧ f i < v).card = 0 := by
      rw [Finset.card_eq_zero]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hle hlt
      exact lt_asymm hlt (hgt_after i (by dsimp only [idx] at hle; omega))
    -- First filter (`i.val < idx.val ∧ v < f i`) splits at `i.val ≤ A` vs `A < i.val < idx.val`!
    let F_lo := (Finset.univ : Finset (Fin (k + 1 + m))).filter fun i ↦ i.val ≤ A ∧ v < f i
    let F_hi := (Finset.univ : Finset (Fin (k + 1 + m))).filter fun i ↦ A < i.val ∧ i.val < idx.val
    have h1_eq :
        ((Finset.univ : Finset (Fin (k + 1 + m))).filter fun i ↦ i.val < idx.val ∧ v < f i) =
        F_lo ∪ F_hi := by
      ext i
      simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hv⟩
        by_cases hle : i.val ≤ A
        · exact Or.inl ⟨hle, hv⟩
        · exact Or.inr ⟨by omega, hlt⟩
      · rintro (⟨hle, hv⟩ | ⟨hgt, hlt⟩)
        · exact ⟨by dsimp only [idx]; omega, hv⟩
        · exact ⟨hlt, hgt_after i hgt⟩
    have hdisj : Disjoint F_lo F_hi := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hF_hi : F_hi.card = d.val := by
      calc F_hi.card = (Finset.range d.val).card := by
            symm
            refine Finset.card_bij (fun t ht ↦ ⟨A + 1 + t, by rw [Finset.mem_range] at ht; have := d.isLt; omega⟩) ?_ ?_ ?_
            · intro t ht; rw [Finset.mem_range] at ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only [idx]; omega⟩
            · intro t₁ _ t₂ _ h; have := congrArg Fin.val h; dsimp only at this; omega
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨hgt, hlt⟩
              exact ⟨i.val - (A + 1), Finset.mem_range.mpr (by dsimp only [idx] at hlt; omega),
                Fin.ext (by dsimp only; omega)⟩
        _ = d.val := Finset.card_range _
    have hF_lo : F_lo.card = r - (k - m) := by
      calc F_lo.card = (Finset.Ico (k - m) r).card := by
            symm
            refine Finset.card_bij
              (fun a ha ↦ preOdd hf a (by rw [Finset.mem_Ico] at ha; omega)) ?_ ?_ ?_
            · intro a ha
              rw [Finset.mem_Ico] at ha
              have hval := val_apply_preOdd hf a (by omega)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Fin.lt_def.mpr (by change 2 * (k - m) < _; omega)⟩
              rw [validPartial_anchor_iff hr hm hf]
              exact Or.inr ⟨by omega, by omega⟩
            · intro a₁ _ a₂ _ heq
              have hv := congrArg (fun p ↦ (f p).val) heq
              rw [val_apply_preOdd hf, val_apply_preOdd hf] at hv
              omega
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨hle, hgt⟩
              have hanc := (validPartial_anchor_iff hr hm hf i).mp hle
              have hgt' : 2 * (k - m) < (f i).val := hgt
              rcases hanc with hz | ⟨hodd, hltA⟩
              · omega
              · have ha_lo : k - m ≤ (f i).val / 2 := by omega
                have ha_hi : (f i).val / 2 < r := by omega
                refine ⟨(f i).val / 2, Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩, ?_⟩
                apply hf.inj; rw [apply_preOdd hf]; exact Fin.ext (by change 2 * ((f i).val / 2) + 1 = (f i).val; omega)
        _ = r - (k - m) := Nat.card_Ico _ _
    rw [h2, add_zero, h1_eq, Finset.card_union_of_disjoint hdisj, hF_lo, hF_hi]
    omega
  -- Now establish the exact bijection on Finsets!
  have hsum_eq :
      (∑ g ∈ Finset.univ.filter (ValidPartial k r (m + 1)),
        (Polynomial.X : Polynomial ℤ) ^ funcInv g) =
      ∑ p ∈ (Finset.univ.filter (ValidPartial k r m)) ×ˢ (Finset.univ : Finset (Fin B)),
        (Polynomial.X : Polynomial ℤ) ^ (funcInv p.1 + (r - (k - m)) + p.2.val) := by
    symm
    refine Finset.sum_nbij'
      (fun p ↦ insertFin (⟨A + 1 + p.2.val, by have := p.2.isLt; omega⟩ : Fin (k + 1 + m + 1)) v p.1)
      (fun g ↦
        if hg : ValidPartial k r (m + 1) g then
          let idx := ((hg.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose
          (removeFin idx g, ⟨idx.val - (A + 1), by have := idx.isLt; omega⟩)
        else (fun _ ↦ ⟨0, by omega⟩, ⟨0, by dsimp only [B, spiralStepBound]; omega⟩))
      ?_ ?_ ?_ ?_ ?_
    · -- forward maps into `ValidPartial k r (m + 1)`
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hf, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_valid p.1 p.2 (Finset.mem_filter.mp hf).2⟩
    · -- backward maps into `ValidPartial k r m × Fin B`
      intro g hg
      have hgv : ValidPartial k r (m + 1) g := (Finset.mem_filter.mp hg).2
      simp only [hgv, ↓reduceDIte]
      let idx := ((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose
      have hidx_eq : g idx = v := ((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose_spec
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ h; exact Fin.succAbove_right_injective (hgv.inj h)
      · intro x
        constructor
        · rintro ⟨i, hi⟩
          have hne_v : x ≠ v := fun h ↦ Fin.succAbove_ne idx i (hgv.inj (hi.trans (h.trans hidx_eq.symm)))
          have hmem := (hgv.range_iff x).mp ⟨idx.succAbove i, hi⟩
          rcases hmem with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · by_cases hodd : x.val % 2 = 1
            · exact Or.inr (Or.inl hodd)
            · have hne : x.val ≠ 2 * (k - m) := fun he ↦ hne_v (Fin.ext he)
              exact Or.inr (Or.inr (by omega))
        · intro hx
          obtain ⟨p, hp⟩ := (hgv.range_iff x).mpr (by
            rcases hx with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (by omega)))
          have hp_ne : p ≠ idx := by
            intro h; subst h; rw [hidx_eq] at hp
            have hvx : x.val = 2 * (k - m) := by rw [← hp]
            omega
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
          exact ⟨i, hp⟩
      · intro i₁ i₂ ho1 ho2 hlt
        exact Fin.succAbove_lt_succAbove_iff.mp (hgv.odds_mono _ _ ho1 ho2 hlt)
      · intro i₀ i₁ hz ho
        rw [← Fin.succAbove_lt_succAbove_iff (p := idx)]
        exact hgv.zero_split _ _ hz ho
      · intro ie ix hpos hev hx
        exact Fin.succAbove_lt_succAbove_iff.mp (hgv.even_right _ _ hpos hev hx)
    · -- left inverse
      intro p hp
      have hf : ValidPartial k r m p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hgv := hins_valid p.1 p.2 hf
      simp only [hgv, ↓reduceDIte]
      let idx0 : Fin (k + 1 + m + 1) := ⟨A + 1 + p.2.val, by have := p.2.isLt; omega⟩
      have hidx_eq : ((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose = idx0 := by
        apply hgv.inj
        rw [((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose_spec,
            insertFin_apply_same]
      apply Prod.ext
      · change removeFin (((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose)
          (insertFin idx0 v p.1) = p.1
        rw [hidx_eq]; exact removeFin_insertFin idx0 v p.1
      · apply Fin.ext
        change (((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose).val - (A + 1) = p.2.val
        rw [hidx_eq]; dsimp only [idx0]; omega
    · -- right inverse
      intro g hg
      have hgv : ValidPartial k r (m + 1) g := (Finset.mem_filter.mp hg).2
      simp only [hgv, ↓reduceDIte]
      let idx := ((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose
      have hidx_eq : g idx = v := ((hgv.range_iff v).mpr (Or.inr (Or.inr (by dsimp only [v]; omega)))).choose_spec
      have hidx_ge : A + 1 ≤ idx.val := by
        let f := removeFin idx g
        have hf : ValidPartial k r m f := by
          refine ⟨fun i₁ i₂ h ↦ Fin.succAbove_right_injective (hgv.inj h), ?_, ?_, ?_, ?_⟩
          · intro x; constructor
            · rintro ⟨i, hi⟩
              have hne_v : x ≠ v := fun h ↦ Fin.succAbove_ne idx i (hgv.inj (hi.trans (h.trans hidx_eq.symm)))
              have hmem := (hgv.range_iff x).mp ⟨idx.succAbove i, hi⟩
              rcases hmem with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · by_cases hodd : x.val % 2 = 1
                · exact Or.inr (Or.inl hodd)
                · have hne : x.val ≠ 2 * (k - m) := fun he ↦ hne_v (Fin.ext he)
                  exact Or.inr (Or.inr (by omega))
            · intro hx
              obtain ⟨p, hp⟩ := (hgv.range_iff x).mpr (by
                rcases hx with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by omega)))
              have hp_ne : p ≠ idx := by
                intro h; subst h; rw [hidx_eq] at hp
                have hvx : x.val = 2 * (k - m) := by rw [← hp]
                omega
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
              exact ⟨i, hp⟩
          · intro i₁ i₂ ho1 ho2 hlt
            exact Fin.succAbove_lt_succAbove_iff.mp (hgv.odds_mono _ _ ho1 ho2 hlt)
          · intro i₀ i₁ hz ho
            rw [← Fin.succAbove_lt_succAbove_iff (p := idx)]
            exact hgv.zero_split _ _ hz ho
          · intro ie ix hpos hev hx
            exact Fin.succAbove_lt_succAbove_iff.mp (hgv.even_right _ _ hpos hev hx)
        have hall_lt : ∀ i : Fin (k + 1 + m), i.val ≤ A → i.val < idx.val := by
          intro i hi
          rw [← succAbove_lt_iff idx i]
          have hanc := (validPartial_anchor_iff hr hm hf i).mp hi
          rcases hanc with hz | ⟨hodd, hltA⟩
          · exact hgv.even_right idx (idx.succAbove i) (by rw [hidx_eq]; dsimp [v]; omega)
              (by rw [hidx_eq]; dsimp [v]; omega) (Or.inl hz)
          · by_cases hlt : (f i).val < 2 * (k - m)
            · exact hgv.even_right idx (idx.succAbove i) (by rw [hidx_eq]; dsimp [v]; omega)
                (by rw [hidx_eq]; dsimp [v]; omega)
                (Or.inr ⟨hodd, Fin.lt_def.mpr (by rw [hidx_eq]; exact hlt)⟩)
            · have h1 : idx.succAbove i < preZero hgv :=
                (hgv.zero_split (preZero hgv) (idx.succAbove i) (val_apply_preZero hgv) hodd).mpr (by
                  have hltA' : (g (idx.succAbove i)).val < 2 * A := hltA
                  have hlt' : ¬ (g (idx.succAbove i)).val < 2 * (k - m) := hlt
                  dsimp only [A] at hltA'
                  omega)
              have h2 : preZero hgv < idx := hgv.even_right idx (preZero hgv)
                (by rw [hidx_eq]; dsimp [v]; omega)
                (by rw [hidx_eq]; dsimp [v]; omega) (Or.inl (val_apply_preZero hgv))
              exact lt_trans h1 h2
        have hA_inst := hall_lt ⟨A, hA_lt⟩ le_rfl
        dsimp only at hA_inst
        omega
      have hidx_fin : (⟨A + 1 + (idx.val - (A + 1)), by have := idx.isLt; omega⟩ : Fin (k + 1 + m + 1)) = idx :=
        Fin.ext (by dsimp only; omega)
      change insertFin (⟨A + 1 + (idx.val - (A + 1)), by have := idx.isLt; omega⟩ : Fin (k + 1 + m + 1))
        v (removeFin idx g) = g
      rw [hidx_fin, ← hidx_eq, insertFin_self_removeFin]
    · -- weight match
      intro p hp
      have hf : ValidPartial k r m p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      rw [hins_inv p.1 p.2 hf]
  rw [hsum_eq, Finset.sum_product]
  have hinner :
      ∑ f ∈ Finset.univ.filter (ValidPartial k r m),
        ∑ d : Fin B, (Polynomial.X : Polynomial ℤ) ^ (funcInv f + (r - (k - m)) + d.val) =
      ∑ f ∈ Finset.univ.filter (ValidPartial k r m),
        (Polynomial.X : Polynomial ℤ) ^ (r - (k - m)) * qInt B *
          (Polynomial.X : Polynomial ℤ) ^ funcInv f := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hqB : qInt B = ∑ d : Fin B, (Polynomial.X : Polynomial ℤ) ^ d.val := by
      rw [qInt, Fin.sum_univ_eq_sum_range]
    rw [hqB, mul_comm _ ((Polynomial.X : Polynomial ℤ) ^ funcInv f), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← pow_add, ← pow_add]
  rw [hinner, ← Finset.mul_sum]

/-- Base case `m = 0`: `ValidPartial k r 0` is a singleton with `funcInv = r`. -/
private lemma validPartial_zero_sum {k r : ℕ} (hr : r ≤ k) :
    open Classical in
    (∑ f ∈ Finset.univ.filter (ValidPartial k r 0),
        (Polynomial.X : Polynomial ℤ) ^ funcInv f) =
      (Polynomial.X : Polynomial ℤ) ^ r := by
  classical
  let f₀ : Fin (k + 1 + 0) → Fin (2 * k + 1) := fun i ↦
    if h1 : i.val < r then ⟨2 * i.val + 1, by omega⟩
    else if h2 : i.val = r then ⟨0, by omega⟩
    else ⟨2 * (i.val - 1) + 1, by have := i.isLt; omega⟩
  have hf₀_val : ∀ i : Fin (k + 1 + 0), (f₀ i).val =
      if i.val < r then 2 * i.val + 1
      else if i.val = r then 0
      else 2 * (i.val - 1) + 1 := fun i ↦ by
    dsimp only [f₀]; split_ifs <;> rfl
  have hf₀ : ValidPartial k r 0 f₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ h
      have hv := congrArg Fin.val h
      rw [hf₀_val, hf₀_val] at hv
      ext; split_ifs at hv <;> omega
    · intro x
      have hx := x.isLt
      constructor
      · rintro ⟨i, rfl⟩
        rw [hf₀_val]; split_ifs <;> omega
      · intro h
        have h' : x.val = 0 ∨ x.val % 2 = 1 := by omega
        rcases h' with hz | hodd
        · refine ⟨⟨r, by omega⟩, Fin.ext ?_⟩
          rw [hf₀_val]; simp [hz]
        · by_cases hxr : x.val < 2 * r
          · refine ⟨⟨x.val / 2, by omega⟩, Fin.ext ?_⟩
            rw [hf₀_val]; simp only [show x.val / 2 < r by omega, ↓reduceIte]; omega
          · refine ⟨⟨x.val / 2 + 1, by omega⟩, Fin.ext ?_⟩
            rw [hf₀_val]
            simp only [show ¬ x.val / 2 + 1 < r by omega, show ¬ x.val / 2 + 1 = r by omega, ↓reduceIte]
            omega
    · intro i₁ i₂ ho1 ho2 hlt
      rw [hf₀_val] at ho1 ho2
      have hlt' : (f₀ i₁).val < (f₀ i₂).val := hlt
      rw [hf₀_val, hf₀_val] at hlt'
      exact Fin.lt_def.mpr (by split_ifs at ho1 ho2 hlt' <;> omega)
    · intro i₀ i₁ hz ho
      rw [hf₀_val] at hz ho
      have hi0 : i₀.val = r := by split_ifs at hz; all_goals omega
      have hval1 : (f₀ i₁).val = if i₁.val < r then 2 * i₁.val + 1 else 2 * (i₁.val - 1) + 1 := by
        rw [hf₀_val]; split_ifs at ho ⊢ <;> omega
      rw [Fin.lt_def, hi0, hval1]
      split_ifs at ho ⊢ <;> omega
    · intro ie _ hpos hev _
      rw [hf₀_val] at hpos hev
      split_ifs at hpos hev <;> omega
  have huniq : Finset.univ.filter (ValidPartial k r 0) = {f₀} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hf
      funext i
      -- Every `i` has `(f i).val = (f₀ i).val` because `f` is uniquely determined!
      -- Show `f` is monotone on `0..r-1` and `r+1..k`, with `f r = 0`:
      obtain ⟨p₀, hp₀⟩ := (hf.range_iff ⟨0, by omega⟩).mpr (Or.inl rfl)
      have hp₀_val : (f p₀).val = 0 := congrArg Fin.val hp₀
      have hp₀_eq : p₀.val = r := by
        -- Count `{q | q < p₀} = {q | (f q).val % 2 = 1 ∧ (f q).val < 2*r}` has card `r`!
        let L := (Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q < p₀
        have hL1 : L.card = p₀.val := by
          calc L.card = (Finset.range p₀.val).card := by
                symm
                refine Finset.card_bij (fun t ht ↦ ⟨t, by rw [Finset.mem_range] at ht; have := p₀.isLt; omega⟩) ?_ ?_ ?_
                · intro t ht; rw [Finset.mem_range] at ht
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ht⟩
                · intro t₁ _ t₂ _ h; exact congrArg Fin.val h
                · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, by ext; rfl⟩
            _ = p₀.val := Finset.card_range _
        have hL2 : L.card = r := by
          calc L.card = (Finset.range r).card := by
                symm
                refine Finset.card_bij
                  (fun a ha ↦ preOdd hf a (by rw [Finset.mem_range] at ha; omega)) ?_ ?_ ?_
                · intro a ha; rw [Finset.mem_range] at ha
                  have hs := val_apply_preOdd hf a (by omega)
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf.zero_split p₀ _ hp₀_val (by omega)).mpr (by omega)⟩
                · intro a₁ _ a₂ _ h
                  have hv := congrArg (fun q ↦ (f q).val) h
                  rw [val_apply_preOdd hf, val_apply_preOdd hf] at hv
                  omega
                · intro q hq
                  have hlt : q < p₀ := (Finset.mem_filter.mp hq).2
                  have hne0 : (f q).val ≠ 0 := fun h ↦ ne_of_lt hlt (hf.inj (Fin.ext (h.trans hp₀_val.symm)))
                  have hodd : (f q).val % 2 = 1 := by
                    have hm := (hf.range_iff (f q)).mp ⟨q, rfl⟩; omega
                  have hlt2r := (hf.zero_split p₀ q hp₀_val hodd).mp hlt
                  refine ⟨(f q).val / 2, Finset.mem_range.mpr (by omega), ?_⟩
                  apply hf.inj; rw [apply_preOdd hf]; exact Fin.ext (by dsimp only; omega)
            _ = r := Finset.card_range _
        omega
      -- Every `q ≠ p₀` has odd value, and `f` is strictly increasing on odds, so `f i = f₀ i`!
      by_cases hir : i.val = r
      · have hip0 : i = p₀ := Fin.ext (hir.trans hp₀_eq.symm)
        rw [hip0]; apply Fin.ext
        rw [hp₀_val, hf₀_val]
        simp [hp₀_eq]
      · have hne : i ≠ p₀ := fun h ↦ hir (by rw [h, hp₀_eq])
        have hodd_all : ∀ q : Fin (k + 1 + 0), q ≠ p₀ → (f q).val % 2 = 1 := by
          intro q hq
          have hm := (hf.range_iff (f q)).mp ⟨q, rfl⟩
          have hne0 : (f q).val ≠ 0 := fun h ↦ hq (hf.inj (Fin.ext (h.trans hp₀_val.symm)))
          omega
        have hodd_i := hodd_all i hne
        -- Count odds strictly below `f i`: equals `{q ≠ p₀ | q < i}`!
        let B := (Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q ≠ p₀ ∧ q < i
        have hB1 : B.card = (f i).val / 2 := by
          calc B.card = (Finset.range ((f i).val / 2)).card := by
                symm
                refine Finset.card_bij
                  (fun a ha ↦ preOdd hf a (by rw [Finset.mem_range] at ha; have := (f i).isLt; omega)) ?_ ?_ ?_
                · intro a ha; rw [Finset.mem_range] at ha
                  have hs := val_apply_preOdd hf a (by have := (f i).isLt; omega)
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h ↦ by rw [h, hp₀_val] at hs; omega,
                    hf.odds_mono _ i (by omega) hodd_i (Fin.lt_def.mpr (by omega))⟩
                · intro a₁ _ a₂ _ h
                  have hv := congrArg (fun q ↦ (f q).val) h
                  rw [val_apply_preOdd hf, val_apply_preOdd hf] at hv
                  omega
                · intro q hq
                  rcases (Finset.mem_filter.mp hq).2 with ⟨hqne, hqlt⟩
                  have hqodd := hodd_all q hqne
                  have hlt_val : f q < f i := by
                    by_contra hge
                    have hle : f i ≤ f q := not_lt.mp hge
                    have hlt' : f i < f q := lt_of_le_of_ne hle (fun h ↦ ne_of_lt hqlt (hf.inj h).symm)
                    exact lt_asymm hqlt (hf.odds_mono i q hodd_i hqodd hlt')
                  have hlt_v : (f q).val < (f i).val := hlt_val
                  refine ⟨(f q).val / 2, Finset.mem_range.mpr (by omega), ?_⟩
                  apply hf.inj; rw [apply_preOdd hf]; exact Fin.ext (by dsimp only; omega)
            _ = (f i).val / 2 := Finset.card_range _
        have hB2 : B.card = if i.val < r then i.val else i.val - 1 := by
          have hAll : ((Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q < i).card = i.val := by
            calc _ = (Finset.range i.val).card := by
                  symm
                  refine Finset.card_bij (fun t ht ↦ ⟨t, by rw [Finset.mem_range] at ht; have := i.isLt; omega⟩) ?_ ?_ ?_
                  · intro t ht; rw [Finset.mem_range] at ht
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ht⟩
                  · intro t₁ _ t₂ _ h; exact congrArg Fin.val h
                  · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, by ext; rfl⟩
              _ = i.val := Finset.card_range _
          by_cases hlt : i.val < r
          · have hBeq : B = (Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q < i := by
              ext q; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              constructor
              · exact fun h ↦ h.2
              · intro h; exact ⟨fun he ↦ by rw [he, hp₀_eq] at h; omega, h⟩
            simp [hlt, hBeq, hAll]
          · have hBeq : B = ((Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q < i).erase p₀ := by
              ext q; simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            have hp0_in : p₀ ∈ (Finset.univ : Finset (Fin (k + 1 + 0))).filter fun q ↦ q < i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega)⟩
            simp only [hlt, ↓reduceIte, hBeq, Finset.card_erase_of_mem hp0_in, hAll]
        apply Fin.ext
        rw [hf₀_val]
        split_ifs at hB2 ⊢ <;> omega
    · rintro rfl; exact hf₀
  have hinv_f0 : funcInv f₀ = r := by
    unfold funcInv
    calc _ = (Finset.range r).card := by
          symm
          refine Finset.card_bij (fun t ht ↦ (⟨t, by rw [Finset.mem_range] at ht; omega⟩, ⟨r, by omega⟩)) ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_range] at ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
            rw [Fin.lt_def, hf₀_val, hf₀_val]
            simp only [show t < r by omega, lt_self_iff_false, ↓reduceIte]
            omega
          · intro t₁ _ t₂ _ h; have := congrArg (fun p : Fin (k + 1 + 0) × Fin (k + 1 + 0) ↦ p.1.val) h
            dsimp only at this; exact this
          · intro p hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨h12, hgt⟩
            have h12' : p.1.val < p.2.val := h12
            have hgt' : (f₀ p.2).val < (f₀ p.1).val := hgt
            rw [hf₀_val, hf₀_val] at hgt'
            have hp2 : p.2.val = r := by split_ifs at hgt' <;> omega
            have hp1 : p.1.val < r := by omega
            exact ⟨p.1.val, Finset.mem_range.mpr hp1, Prod.ext (by ext; rfl) (Fin.ext hp2.symm)⟩
      _ = r := Finset.card_range _
  rw [huniq, Finset.sum_singleton, hinv_f0]

/-- Inductive product formula for `ValidPartial k r m` (`m ≤ k`). -/
private lemma validPartial_sum_eq {k r : ℕ} (hr : r ≤ k) :
    ∀ m ≤ k,
      (open Classical in
        ∑ f ∈ Finset.univ.filter (ValidPartial k r m),
          (Polynomial.X : Polynomial ℤ) ^ funcInv f) =
      (Polynomial.X : Polynomial ℤ) ^ (r + ∑ t ∈ Finset.range m, (r - (k - t))) *
        ∏ t ∈ Finset.range m, qInt (spiralStepBound k r t) := by
  intro m hm
  induction m with
  | zero =>
    simp [validPartial_zero_sum hr]
  | succ m ih =>
    rw [validPartial_step_sum hr (by omega), ih (by omega), Finset.sum_range_succ,
      Finset.prod_range_succ, pow_add, pow_add]
    ring

/-- At `m = k`, the `r`-slice polynomial equals `spiralTerm k r`. -/
private lemma validPartial_full_eq_spiralTerm {k r : ℕ} (hr : r ≤ k) :
    (open Classical in
      ∑ f ∈ Finset.univ.filter (ValidPartial k r k),
        (Polynomial.X : Polynomial ℤ) ^ funcInv f) =
      spiralTerm k r := by
  rw [validPartial_sum_eq hr k le_rfl]
  unfold spiralTerm
  -- Step 1: Exponent `r + ∑_{t < k} (r - (k - t)) = r * (r + 1) / 2`!
  have hexp : r + ∑ t ∈ Finset.range k, (r - (k - t)) = r * (r + 1) / 2 := by
    have hsplit : ∑ t ∈ Finset.range k, (r - (k - t)) = ∑ j ∈ Finset.range r, j := by
      -- Only `t ∈ [k - r, k)` is nonzero, giving `r - (k - t) = t - (k - r) ∈ 0 .. r - 1`!
      rw [show Finset.range k = Finset.range (k - r) ∪ Finset.Ico (k - r) k by
        ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; intro t h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
      have hz : ∑ t ∈ Finset.range (k - r), (r - (k - t)) = 0 := by
        apply Finset.sum_eq_zero; intro t ht; rw [Finset.mem_range] at ht; omega
      rw [hz, zero_add]
      refine Finset.sum_nbij' (fun t ↦ t - (k - r)) (fun j ↦ k - r + j) ?_ ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t ht; rw [Finset.mem_Ico] at ht; omega
      · intro j _; omega
      · intro t ht; rw [Finset.mem_Ico] at ht; omega
    rw [hsplit]
    -- `r + ∑_{j < r} j = r * (r + 1) / 2`
    clear hsplit hr k
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, tri_succ r]; omega
  -- Step 2: Product `∏_{t < k} [spiralStepBound k r t]_q = (∏_{t < k-r} [2t+1]_q) * (∏_{i < r} [2k-2r+1+i]_q)`!
  have hprod :
      (∏ t ∈ Finset.range k, qInt (spiralStepBound k r t)) =
      (∏ t ∈ Finset.range (k - r), qInt (2 * t + 1)) *
      (∏ i ∈ Finset.range r, qInt (2 * k - 2 * r + 1 + i)) := by
    rw [show Finset.range k = Finset.range (k - r) ∪ Finset.Ico (k - r) k by
      ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega]
    rw [Finset.prod_union (by
      rw [Finset.disjoint_left]; intro t h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    congr 1
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [spiralStepBound_eq hr (by omega)]
      simp only [show ¬ k - 1 - t < r by omega, ↓reduceIte]
    · refine Finset.prod_nbij' (fun t ↦ t - (k - r)) (fun i ↦ k - r + i) ?_ ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t ht; rw [Finset.mem_Ico] at ht; omega
      · intro i _; omega
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [spiralStepBound_eq hr (by omega)]
        simp only [show k - 1 - t < r by omega, ↓reduceIte]
        congr 1; omega
  rw [hexp, hprod, mul_assoc]

/-- For every `u ∈ lowerInterval (spiralPerm k)`, the 0-indexed position `(u.symm 0).val`
of value `0` is at most `k` and equals the number of odd values appearing before `0`. -/
public lemma posZero_le_of_mem_lowerInterval_spiralPerm {k : ℕ}
    {u : Perm (Fin (2 * k + 1))} (hu : u ∈ lowerInterval (spiralPerm k)) :
    (u.symm ⟨0, by omega⟩).val ≤ k := by
  have hsub : invSet u ⊆ invSet (spiralPerm k) := mem_lowerInterval.mp hu
  have hlt_even : ∀ x : Fin (2 * k + 1), 0 < x.val → x.val % 2 = 0 →
      u.symm ⟨0, by omega⟩ < u.symm x := by
    intro x hxpos hxeven
    have hnot : (⟨0, by omega⟩, x) ∉ invSet (spiralPerm k) := by
      rw [mem_invSet_spiralPerm]; dsimp; omega
    have hnot_u : (⟨0, by omega⟩, x) ∉ invSet u := fun h ↦ hnot (hsub h)
    rw [mem_invSet_mk] at hnot_u
    have hle : u.symm ⟨0, by omega⟩ ≤ u.symm x :=
      not_lt.mp fun hlt ↦ hnot_u ⟨Fin.lt_def.mpr hxpos, hlt⟩
    exact lt_of_le_of_ne hle (u.symm.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr hxpos)))
  have hcard :
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun i ↦ i < u.symm ⟨0, by omega⟩).card ≤
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun x ↦ x.val % 2 = 1).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ u i) ?_ ?_
    · intro i hi
      have hilt : i < u.symm ⟨0, by omega⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnotodd
      dsimp only at hnotodd
      by_cases h0 : (u i).val = 0
      · have : u i = ⟨0, by omega⟩ := Fin.ext h0
        have hi0 : i = u.symm ⟨0, by omega⟩ := by rw [← this, u.symm_apply_apply]
        exact lt_irrefl _ (hi0 ▸ hilt)
      · have hgt := hlt_even (u i) (by omega) (by omega)
        rw [u.symm_apply_apply] at hgt
        exact lt_asymm hilt hgt
    · intro i₁ _ i₂ _ h; exact u.injective h
  have hlhs :
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun i ↦ i < u.symm ⟨0, by omega⟩).card =
      (u.symm ⟨0, by omega⟩).val := by
    calc _ = (Finset.range (u.symm ⟨0, by omega⟩).val).card := by
          symm
          refine Finset.card_bij (fun a ha ↦ ⟨a, by
            rw [Finset.mem_range] at ha; have := (u.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
          · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
          · intro i hi
            have hilt : i.val < (u.symm ⟨0, by omega⟩).val := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
            exact ⟨i.val, Finset.mem_range.mpr hilt, Fin.ext rfl⟩
      _ = (u.symm ⟨0, by omega⟩).val := Finset.card_range _
  have hrhs :
      ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun x ↦ x.val % 2 = 1).card = k := by
    calc _ = (Finset.range k).card := by
          symm
          refine Finset.card_bij (fun a ha ↦ ⟨2 * a + 1, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro a₁ _ a₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
          · intro x hx; have ho := (Finset.mem_filter.mp hx).2; have hxlt := x.isLt
            exact ⟨x.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      _ = k := Finset.card_range _
  omega

/-- **Refined `r`-Slice Generating Function Theorem for `spiralPerm k`**:
for every `k : ℕ` and every `r ≤ k`, the elements `u ∈ Λ_{σ_k}` having value `0` at
0-indexed position `r` contribute exactly `spiralTerm k r`. -/
public theorem rankGenLower_spiralPerm_posZero_eq (k r : ℕ) (hr : r ≤ k) :
    (∑ u ∈ (lowerInterval (spiralPerm k)).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = r),
        (Polynomial.X : Polynomial ℤ) ^ length u) =
      spiralTerm k r := by
  classical
  let eFin : Fin (k + 1 + k) ≃ Fin (2 * k + 1) := finCongr (by omega)
  rw [← validPartial_full_eq_spiralTerm (k := k) (r := r) hr]
  refine Finset.sum_nbij'
    (fun u ↦ fun i : Fin (k + 1 + k) ↦ u (eFin i))
    (fun f ↦
      if hf : Function.Bijective (fun x : Fin (2 * k + 1) ↦ f (eFin.symm x)) then
        Equiv.ofBijective _ hf
      else 1)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_low, hr_eq⟩
    have hsub : invSet u ⊆ invSet (spiralPerm k) := mem_lowerInterval.mp hu_low
    have hnot_inv : ∀ a b : Fin (2 * k + 1), a < b →
        (a, b) ∉ invSet (spiralPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i₁ i₂ h; exact eFin.injective (u.injective h)
    · intro x
      have hxlt := x.isLt
      constructor
      · intro _; omega
      · intro _; exact ⟨eFin.symm (u.symm x), by simp⟩
    · intro p₁ p₂ ho1 ho2 hlt
      have hnot : (u (eFin p₁), u (eFin p₂)) ∉ invSet (spiralPerm k) := by
        rw [mem_invSet_spiralPerm]; omega
      have h1 := hnot_inv _ _ hlt hnot
      rw [u.symm_apply_apply, u.symm_apply_apply] at h1
      exact Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp h1)
    · intro p₀ p₁ hz ho
      have hp₀_eq : eFin p₀ = u.symm ⟨0, by omega⟩ :=
        u.injective (by rw [u.apply_symm_apply]; exact Fin.ext hz)
      have hlt_iff : p₁ < p₀ ↔ u.symm (u (eFin p₁)) < u.symm ⟨0, by omega⟩ := by
        rw [u.symm_apply_apply, ← hp₀_eq, Fin.lt_def, Fin.lt_def]
        simp [eFin]
      rw [hlt_iff]
      let O_left := (Finset.univ : Finset (Fin k)).filter fun a ↦
        u.symm ⟨2 * a.val + 1, by omega⟩ < u.symm ⟨0, by omega⟩
      have hO_card : O_left.card = r := by
        rw [← hr_eq]
        have hlt_even : ∀ x : Fin (2 * k + 1), 0 < x.val → x.val % 2 = 0 →
            u.symm ⟨0, by omega⟩ < u.symm x := by
          intro x hxpos hxeven
          exact hnot_inv _ _ (Fin.lt_def.mpr hxpos) (by rw [mem_invSet_spiralPerm]; dsimp; omega)
        calc O_left.card
            = ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun i ↦ i < u.symm ⟨0, by omega⟩).card := by
              refine Finset.card_bij (fun a _ ↦ u.symm ⟨2 * a.val + 1, by omega⟩) ?_ ?_ ?_
              · intro a ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
              · intro a₁ _ a₂ _ h
                have := congrArg Fin.val (u.symm.injective h); dsimp at this; exact Fin.ext (by omega)
              · intro i hi
                have hilt : i < u.symm ⟨0, by omega⟩ := (Finset.mem_filter.mp hi).2
                have hodd : (u i).val % 2 = 1 := by
                  by_contra hnotodd
                  by_cases h0 : (u i).val = 0
                  · have hi0 : i = u.symm ⟨0, by omega⟩ := u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h0)
                    exact lt_irrefl _ (hi0 ▸ hilt)
                  · have hgt := hlt_even (u i) (by omega) (by omega)
                    rw [u.symm_apply_apply] at hgt
                    exact lt_asymm hilt hgt
                have hlti := (u i).isLt
                have hxeq : (⟨2 * ((u i).val / 2) + 1, by omega⟩ : Fin (2 * k + 1)) = u i :=
                  Fin.ext (by dsimp; omega)
                refine ⟨⟨(u i).val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simpa [hxeq] using hilt
                · rw [hxeq, u.symm_apply_apply]
          _ = (u.symm ⟨0, by omega⟩).val := by
              calc _ = (Finset.range (u.symm ⟨0, by omega⟩).val).card := by
                    symm
                    refine Finset.card_bij (fun a ha ↦ ⟨a, by
                      rw [Finset.mem_range] at ha; have := (u.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
                    · intro a ha; rw [Finset.mem_range] at ha
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
                    · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
                    · intro i hi
                      exact ⟨i.val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2), Fin.ext rfl⟩
                _ = (u.symm ⟨0, by omega⟩).val := Finset.card_range _
      have hO_down : ∀ a ∈ O_left, ∀ b ∉ O_left, a < b := by
        intro a ha b hb
        have ha' : u.symm ⟨2 * a.val + 1, by omega⟩ < u.symm ⟨0, by omega⟩ := (Finset.mem_filter.mp ha).2
        have hb' : u.symm ⟨0, by omega⟩ ≤ u.symm ⟨2 * b.val + 1, by omega⟩ :=
          not_lt.mp fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hpos : u.symm ⟨2 * a.val + 1, by omega⟩ < u.symm ⟨2 * b.val + 1, by omega⟩ := lt_of_lt_of_le ha' hb'
        by_contra hge
        have hba : b < a := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hb (h ▸ ha))
        have hnot : (⟨2 * b.val + 1, by omega⟩, ⟨2 * a.val + 1, by omega⟩) ∉ invSet (spiralPerm k) := by
          rw [mem_invSet_spiralPerm]; dsimp; omega
        exact lt_asymm hpos (hnot_inv _ _ (Fin.lt_def.mpr (by dsimp; omega)) hnot)
      have ha_mem := finset_eq_Iio_card_of_lt_outside O_left hO_down
        ⟨(u (eFin p₁)).val / 2, by have := (u (eFin p₁)).isLt; omega⟩
      rw [hO_card] at ha_mem
      have hxeq : (⟨2 * ((u (eFin p₁)).val / 2) + 1, by have := (u (eFin p₁)).isLt; omega⟩ : Fin (2 * k + 1)) =
          u (eFin p₁) := Fin.ext (by dsimp; omega)
      simp only [O_left, Finset.mem_filter, Finset.mem_univ, true_and, hxeq] at ha_mem
      rw [ha_mem]
      omega
    · intro pe px hpos hev hx
      have hlt_val : u (eFin px) < u (eFin pe) := by
        rcases hx with hz | ⟨_, hlt⟩
        · exact Fin.lt_def.mpr (by omega)
        · exact hlt
      have hnot : (u (eFin px), u (eFin pe)) ∉ invSet (spiralPerm k) := by
        rw [mem_invSet_spiralPerm]
        rcases hx with hz | ⟨hodd, _⟩ <;> omega
      have h1 := hnot_inv _ _ hlt_val hnot
      rw [u.symm_apply_apply, u.symm_apply_apply] at h1
      exact Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp h1)
  · intro f hf_mem
    have hf : ValidPartial k r k f := (Finset.mem_filter.mp hf_mem).2
    have hbij : Function.Bijective (fun x : Fin (2 * k + 1) ↦ f (eFin.symm x)) :=
      (Finite.injective_iff_bijective).mp (hf.inj.comp eFin.symm.injective)
    simp only [hbij, ↓reduceDIte]
    let u : Perm (Fin (2 * k + 1)) := Equiv.ofBijective _ hbij
    have hu_apply : ∀ i : Fin (k + 1 + k), u (eFin i) = f i := fun i ↦ by simp [u]
    refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_⟩
    · intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab
      rw [mem_invSet_spiralPerm]
      refine ⟨hab.1, ?_⟩
      by_contra hnot
      let pa := eFin.symm (u.symm a)
      let pb := eFin.symm (u.symm b)
      have hfa : f pa = a := by rw [← hu_apply]; simp [pa]
      have hfb : f pb = b := by rw [← hu_apply]; simp [pb]
      have hpb_lt_pa : pb < pa := by
        have : (eFin pb).val < (eFin pa).val := by simpa [pa, pb] using Fin.lt_def.mp hab.2
        exact Fin.lt_def.mpr (by simpa [eFin] using this)
      have hpa_lt_pb : pa < pb := by
        by_cases ha0 : a.val = 0
        · have hb_even : b.val % 2 = 0 := by omega
          have hb_pos : 0 < b.val := by have := Fin.lt_def.mp hab.1; omega
          exact hf.even_right pb pa (by rw [hfb]; exact hb_pos) (by rw [hfb]; exact hb_even)
            (Or.inl (by rw [hfa]; exact ha0))
        · have ha_odd : a.val % 2 = 1 := by omega
          by_cases hb_odd : b.val % 2 = 1
          · exact hf.odds_mono pa pb (by rw [hfa]; exact ha_odd) (by rw [hfb]; exact hb_odd)
              (by rw [hfa, hfb]; exact hab.1)
          · have hb_pos : 0 < b.val := by have := Fin.lt_def.mp hab.1; omega
            exact hf.even_right pb pa (by rw [hfb]; exact hb_pos) (by rw [hfb]; omega)
              (Or.inr ⟨by rw [hfa]; exact ha_odd, by rw [hfa, hfb]; exact hab.1⟩)
      exact lt_asymm hpb_lt_pa hpa_lt_pb
    · -- `(u.symm 0).val = r`
      have h0 : (f (eFin.symm (u.symm ⟨0, by omega⟩))).val = 0 := by
        rw [← hu_apply]; simp
      have hlt_iff : ∀ i : Fin (2 * k + 1),
          i < u.symm ⟨0, by omega⟩ ↔ (u i).val % 2 = 1 ∧ (u i).val < 2 * r := by
        intro i
        have hi : f (eFin.symm i) = u i := by rw [← hu_apply]; simp
        constructor
        · intro hilt
          have hodd : (u i).val % 2 = 1 := by
            by_contra hnotodd
            by_cases hu0 : (u i).val = 0
            · have : i = u.symm ⟨0, by omega⟩ := u.injective (by rw [u.apply_symm_apply]; exact Fin.ext hu0)
              exact lt_irrefl _ (this ▸ hilt)
            · have hev := hf.even_right (eFin.symm i) (eFin.symm (u.symm ⟨0, by omega⟩))
                (by rw [hi]; omega) (by rw [hi]; omega) (Or.inl h0)
              have : (u.symm ⟨0, by omega⟩).val < i.val := by simpa [eFin] using Fin.lt_def.mp hev
              exact lt_asymm hilt (Fin.lt_def.mpr this)
          refine ⟨hodd, ?_⟩
          have hlt' : eFin.symm i < eFin.symm (u.symm ⟨0, by omega⟩) :=
            Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp hilt)
          have h := (hf.zero_split _ _ h0 (by rw [hi]; exact hodd)).mp hlt'
          rwa [hi] at h
        · rintro ⟨hodd, hlt2r⟩
          have hlt' := (hf.zero_split _ _ h0 (by rw [hi]; exact hodd)).mpr (by rw [hi]; exact hlt2r)
          exact Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp hlt')
      calc (u.symm ⟨0, by omega⟩).val
          = ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun i ↦ i < u.symm ⟨0, by omega⟩).card := by
            symm
            calc _ = (Finset.range (u.symm ⟨0, by omega⟩).val).card := by
                  symm
                  refine Finset.card_bij (fun a ha ↦ ⟨a, by
                    rw [Finset.mem_range] at ha; have := (u.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
                  · intro a ha; rw [Finset.mem_range] at ha
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
                  · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
                  · intro i hi
                    exact ⟨i.val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2), Fin.ext rfl⟩
              _ = (u.symm ⟨0, by omega⟩).val := Finset.card_range _
        _ = (Finset.range r).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ u.symm ⟨2 * a + 1, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_iff _).mpr ?_⟩
              rw [u.apply_symm_apply]; dsimp; omega
            · intro a₁ _ a₂ _ h
              have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
            · intro i hi
              rcases (hlt_iff i).mp (Finset.mem_filter.mp hi).2 with ⟨hodd, hlt2r⟩
              have hxeq : (⟨2 * ((u i).val / 2) + 1, by have := (u i).isLt; omega⟩ : Fin (2 * k + 1)) = u i :=
                Fin.ext (by dsimp; omega)
              exact ⟨(u i).val / 2, Finset.mem_range.mpr (by omega), by rw [hxeq, u.symm_apply_apply]⟩
        _ = r := Finset.card_range _
  · intro u _
    have hbij : Function.Bijective (fun x : Fin (2 * k + 1) ↦ u (eFin (eFin.symm x))) := by simp
    simp only [hbij, ↓reduceDIte]
    apply Equiv.Perm.ext; intro x; simp
  · intro f hf_mem
    have hf : ValidPartial k r k f := (Finset.mem_filter.mp hf_mem).2
    have hbij : Function.Bijective (fun x : Fin (2 * k + 1) ↦ f (eFin.symm x)) :=
      (Finite.injective_iff_bijective).mp (hf.inj.comp eFin.symm.injective)
    simp only [hbij, ↓reduceDIte]
    funext i; simp
  · intro u _
    congr 1
    rw [← funcInv_perm u]
    unfold funcInv
    symm
    refine Finset.card_bij (fun p _ ↦ (eFin p.1, eFin p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h12, hgt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp h12), hgt⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (eFin.injective h.1) (eFin.injective h.2)
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨h12, hgt⟩
      refine ⟨(eFin.symm q.1, eFin.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by simpa [eFin] using Fin.lt_def.mp h12), by simpa using hgt⟩, by simp⟩

/-- **Main Exact Generating Function Theorem for the Infinite Spiral Simple Family**:
for EVERY `k : ℕ`,
$$F(\Lambda_{\sigma_k}, q) = \prod_{j=1}^{k} [2j]_q.$$ -/
public theorem rankGenLower_spiralPerm (k : ℕ) :
    rankGenLower (spiralPerm k) = ∏ j ∈ Finset.range k, qInt (2 * (j + 1)) := by
  classical
  rw [← spiralSum_eq_prod_qInt k, rankGenLower]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Perm (Fin (2 * k + 1)) ↦ (u.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 1))]
  · exact Finset.sum_congr rfl fun r hr ↦
      rankGenLower_spiralPerm_posZero_eq k r (by rw [Finset.mem_range] at hr; omega)
  · intro u hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_spiralPerm hu))

/-! ## Section 4: Positive memberships & Flagship Route B Theorem -/

/-- `spiralPerm k` belongs to Problem **26(b)** (`F(Λ_{σ_k}, q) ∣ [2k+1]!_q`) for every `k : ℕ`. -/
public theorem dividesQFact_spiralPerm (k : ℕ) : DividesQFact (spiralPerm k) := by
  rw [DividesQFact, rankGenLower_spiralPerm]
  induction k with
  | zero => simp [qFact]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hq : qFact (2 * (k + 1) + 1) =
        qFact (2 * k + 1) * qInt (2 * (k + 1)) * qInt (2 * (k + 1) + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, qFact, qFact]
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2]
    rw [hq]
    rcases ih with ⟨c, hc⟩
    refine ⟨c * qInt (2 * (k + 1) + 1), ?_⟩
    rw [hc]; ring

/-- `spiralPerm k` belongs to Problem **26(c)** (`IsCyclotomicProduct`) for every `k : ℕ`. -/
public theorem isCyclotomicProduct_spiralPerm (k : ℕ) :
    IsCyclotomicProduct (rankGenLower (spiralPerm k)) :=
  isCyclotomicProduct_of_dividesQFact (dividesQFact_spiralPerm k)

/-- `spiralPerm k` belongs to Problem **26(a)** (`IsRankSymmetric`) for every `k : ℕ`. -/
public theorem isRankSymmetric_spiralPerm (k : ℕ) :
    IsRankSymmetric (spiralPerm k) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_spiralPerm k)

/-- `spiralPerm k` is **rank-symmetric AND rank-unimodal** for every `k : ℕ`. -/
public theorem isRankSymmetricUnimodal_spiralPerm (k : ℕ) :
    IsRankSymmetricUnimodal (spiralPerm k) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_spiralPerm]
  exact (symmetricUnimodalPoly_prod_qInt (Finset.range k) (fun j ↦ 2 * (j + 1))
    (fun _ _ ↦ by omega)).1

/-- **Flagship Route B Structural Theorem**:
For EVERY `k ≥ 3` (i.e. every odd `n = 2k + 1 ≥ 7`), there exists a permutation
`π ∈ S_{2k + 1}` (namely `spiralPerm k`) which is:
1. **Simple** (irreducible atom of the substitution decomposition tree),
2. **Non-separable**, **not an involution**, and **not a reverse-complement involution**,
3. **NOT poset-self-dual** (`Λ_π ≇ Λ_π^{op}`),
YET simultaneously satisfies:
4. `DividesQFact π` (**Problem 26(b)**),
5. `IsCyclotomicProduct (rankGenLower π)` (**Problem 26(c)**),
6. `IsRankSymmetric π` (**Problem 26(a)**), and
7. `IsRankSymmetricUnimodal π` (**Rank-Symmetric Unimodality**). -/
public theorem exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ π : Perm (Fin (2 * k + 1)),
      IsSimple π ∧
      ¬ IsSeparable π ∧
      π⁻¹ ≠ π ∧
      π⁻¹ ≠ reversePerm * π * reversePerm ∧
      ¬ IsSelfDualLowerInterval π ∧
      DividesQFact π ∧
      IsCyclotomicProduct (rankGenLower π) ∧
      IsRankSymmetric π ∧
      IsRankSymmetricUnimodal π :=
  ⟨spiralPerm k,
   isSimple_spiralPerm (by omega),
   not_isSeparable_spiralPerm (by omega),
   not_involution_spiralPerm (by omega),
   not_rcInvolution_spiralPerm hk,
   not_isSelfDualLowerInterval_spiralPerm hk,
   dividesQFact_spiralPerm k,
   isCyclotomicProduct_spiralPerm k,
   isRankSymmetric_spiralPerm k,
   isRankSymmetricUnimodal_spiralPerm k⟩

end WeakBruhat
