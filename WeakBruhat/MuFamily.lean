/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily

/-!
# Infinite Simple Family `μ_k ∈ S_{2k+5}` Generalizing Orbit #2 (`2517364`)

This file cracks and generalizes **Orbit #2** (`2517364`, 0-based `(1, 4, 0, 6, 2, 5, 3)`) of the
7 simple rank-symmetric orbits in `S_7` to the explicit infinite simple family for every `k : ℕ`:
$$\mu_k = (2,\; 5, 7, \dots, 2k+3,\; 1,\; 2k+5,\; 3,\; 2k+4, 2k+2, \dots, 6,\; 4) \in \mathfrak{S}_{2k+5}.$$
At `k = 1`, `muPerm 1` is literally Orbit #2 (`2517364`).

### Proof Architecture (1-to-1 Even-Spiral Core + Uniform 3-Element Peeling)
1. **Even-Spiral Core `evenSpiralPerm k ∈ S_{2k+2}`**:
   $$\varepsilon_k = (2, 4, \dots, 2k+2,\; 1,\; 2k+1, 2k-1, \dots, 3).$$
   Peeling `{1, 2}` from `evenSpiralPerm (k + 1)` yields a **1-to-1 fiber recurrence** onto
   `evenSpiralPerm k`, giving the exact closed form `evenSpiralTerm k r` for every `0 ≤ r ≤ k + 1`.
2. **Uniform 3-Element Peeling `{3, 1, 0}` onto `evenSpiralPerm k`**:
   Deleting `{0, 1, 3}` from `muPerm k` produces `evenSpiralPerm k` (`liftMuVal`: `0 ↦ 2, x ≥ 1 ↦ x + 3`).
   Every `u ∈ lowerInterval (muPerm k)` factors uniquely with `r = (v.symm 0).val ∈ [0, k + 1]`,
   `r < j ≤ 2k + 2` (insertion position of `3`), `0 ≤ t ≤ min r k + 1` (insertion position of `0`,
   with `1` inserted at `0`), and uniform weight `length u = length v + (j - 1) + t`.
3. **1-Line Backward Telescoping Identity (`muSum_eq_prod_qInt`)**:
   Using only `qInt_add_shift` (`[a]_q + q^a [b]_q = [a+b]_q`), the weighted sum over `evenSpiralTerm`
   collapses directly to
   $$F(\Lambda_{\mu_k}, q) = [2k+3]_q \prod_{j=1}^{k+1} [2j]_q.$$

Main theorems proved with zero `sorry`, zero `native_decide`, standard axioms only:
* `rankGenLower_evenSpiralPerm_posZero_eq` (`∀ k, ∀ r ≤ k + 1`)
* `rankGenLower_muPerm` (`∀ k`)
* `dividesQFact_muPerm`, `isCyclotomicProduct_muPerm`, `isRankSymmetric_muPerm`,
  `isRankSymmetricUnimodal_muPerm` (`∀ k`)
* `isSimple_muPerm` (`k ≥ 1`), `not_isSeparable_muPerm` (`k ≥ 1`),
  `not_involution_muPerm` (`k ≥ 1`), `not_rcInvolution_muPerm` (`k ≥ 1`),
  `not_isSelfDualLowerInterval_muPerm` (`k ≥ 1`: `k = 1` via rank-1 up-degree profile at
  degree `4`; `k ≥ 2` via `adjPosDescentCount = k - 1 ≠ 0 = adjValDescentCount`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Pure Algebraic Telescoping for `evenSpiralTerm` and `muSum` -/

/-- Exact `r`-slice rank generating polynomial of `evenSpiralPerm k`:
* `r = 0`: `∏_{t < k} [2t + 2]_q`
* `1 ≤ r ≤ k + 1`: `X^{r(r+1)/2} * (∏_{t < k + 1 - r} [2t + 2]_q) * (∏_{i < r - 1} [2k + 3 - 2r + i]_q)`. -/
public noncomputable def evenSpiralTerm (k r : ℕ) : Polynomial ℤ :=
  if r = 0 then
    ∏ t ∈ Finset.range k, qInt (2 * t + 2)
  else
    Polynomial.X ^ (r * (r + 1) / 2) *
      (∏ t ∈ Finset.range (k + 1 - r), qInt (2 * t + 2)) *
      (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i))

private lemma tri_succ' (r : ℕ) : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  have h1 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_shift_succ (r : ℕ) : (r + 1) * (r + 4) / 2 = r * (r + 3) / 2 + (r + 2) := by
  have h1 : (r + 1) * (r + 4) = r * (r + 3) + 2 * (r + 2) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_plus_self (r : ℕ) : r * (r + 1) / 2 + r = r * (r + 3) / 2 := by
  have h1 : r * (r + 3) = r * (r + 1) + 2 * r := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

public lemma evenSpiralTerm_succ_zero (k : ℕ) :
    evenSpiralTerm (k + 1) 0 = qInt (2 * k + 2) * evenSpiralTerm k 0 := by
  simp only [evenSpiralTerm, ↓reduceIte, Finset.prod_range_succ, mul_comm]

public lemma evenSpiralTerm_succ_one (k : ℕ) :
    evenSpiralTerm (k + 1) 1 = Polynomial.X * qInt (2 * k + 2) * evenSpiralTerm k 0 := by
  simp only [evenSpiralTerm, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Finset.prod_range_zero,
    mul_one, show k + 1 + 1 - 1 = k + 1 by omega, Finset.prod_range_succ]
  have : 1 * (1 + 1) / 2 = 1 := rfl
  rw [this, pow_one]; ring

public lemma evenSpiralTerm_succ_succ {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k + 1) :
    evenSpiralTerm (k + 1) (s + 1) =
      Polynomial.X ^ (s + 1) * qInt (2 * k + 2 - s) * evenSpiralTerm k s := by
  have hs0 : s ≠ 0 := by omega
  have hs10 : s + 1 ≠ 0 := by omega
  simp only [evenSpiralTerm, hs0, hs10, ↓reduceIte]
  have hsub1 : k + 1 + 1 - (s + 1) = k + 1 - s := by omega
  have hsub2 : s + 1 - 1 = (s - 1) + 1 := by omega
  have hbase : 2 * (k + 1) + 3 - 2 * (s + 1) = 2 * k + 3 - 2 * s := by omega
  have hlast : 2 * k + 3 - 2 * s + (s - 1) = 2 * k + 2 - s := by omega
  rw [tri_succ' s, pow_add, hsub1, hsub2, Finset.prod_range_succ]
  have hprod : (∏ i ∈ Finset.range (s - 1), qInt (2 * (k + 1) + 3 - 2 * (s + 1) + i)) =
      ∏ i ∈ Finset.range (s - 1), qInt (2 * k + 3 - 2 * s + i) := by
    refine Finset.prod_congr rfl fun i _ ↦ by rw [hbase]
  rw [hprod, hbase, hlast]; ring

/-- Backward tail-collapsing identity for `muPerm k` (`1 ≤ r ≤ k + 1`):
$$\sum_{j=r}^{k+1} E(k, j)\, q^j [\min(j, k) + 2]_q [2k + 2 - j]_q
  = q^{r(r+3)/2} \left(\prod_{t=0}^{k-r} [2t+2]_q\right)
    \left(\prod_{i=0}^{r} [2k+3-2r+i]_q\right).$$ -/
public lemma muSum_tail (k : ℕ) :
    ∀ r, 1 ≤ r → r ≤ k + 1 →
      (∑ j ∈ Finset.Icc r (k + 1),
          evenSpiralTerm k j * Polynomial.X ^ j * qInt (min j k + 2) * qInt (2 * k + 2 - j)) =
        Polynomial.X ^ (r * (r + 3) / 2) *
          (∏ t ∈ Finset.range (k + 1 - r), qInt (2 * t + 2)) *
          (∏ i ∈ Finset.range (r + 1), qInt (2 * k + 3 - 2 * r + i)) := by
  intro r hr1 hrk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k + 1 - r = d := ⟨k + 1 - r, rfl⟩
  induction d generalizing r with
  | zero =>
    have hr_eq : r = k + 1 := by omega
    subst hr_eq
    simp only [Finset.Icc_self, Finset.sum_singleton, evenSpiralTerm, Nat.succ_ne_zero, ↓reduceIte,
      Nat.sub_self, Finset.prod_range_zero, mul_one, show min (k + 1) k = k by omega,
      show 2 * k + 2 - (k + 1) = k + 1 by omega, show k + 1 - 1 = k by omega]
    have hprod_expand :
        (∏ i ∈ Finset.range (k + 1 + 1), qInt (2 * k + 3 - 2 * (k + 1) + i)) =
        (∏ i ∈ Finset.range k, qInt (2 * k + 3 - 2 * (k + 1) + i)) *
          qInt (k + 1) * qInt (k + 2) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : 2 * k + 3 - 2 * (k + 1) + k = k + 1 := by omega
      have h2 : 2 * k + 3 - 2 * (k + 1) + (k + 1) = k + 2 := by omega
      rw [h1, h2]
    rw [hprod_expand, ← tri_plus_self (k + 1), pow_add]
    ring
  | succ d ih =>
    have hr1' : r + 1 ≤ k + 1 := by omega
    have hsplit : Finset.Icc r (k + 1) = insert r (Finset.Icc (r + 1) (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (r + 1) (by omega) hr1' (by omega)]
    have hr0 : r ≠ 0 := by omega
    have hmin : min r k = r := by omega
    have hk_sub : k + 1 - r = d + 1 := hd
    have hk_sub1 : k + 1 - (r + 1) = d := by omega
    simp only [evenSpiralTerm, hr0, ↓reduceIte, hmin, hk_sub, hk_sub1]
    rw [tri_shift_succ r, pow_add, Finset.prod_range_succ (fun t ↦ qInt (2 * t + 2)) d]
    -- Peel first 2 factors (`i = 0, 1`) and last factor (`i = r + 1`) from the IH product!
    have hpeel :
        (∏ i ∈ Finset.range (r + 1 + 1), qInt (2 * k + 3 - 2 * (r + 1) + i)) =
        qInt (2 * k + 1 - 2 * r) * qInt (2 * d + 2) *
          (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
          qInt (2 * k + 2 - r) := by
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have h0 : 2 * k + 3 - 2 * (r + 1) + 0 = 2 * k + 1 - 2 * r := by omega
      have h1 : 2 * k + 3 - 2 * (r + 1) + (0 + 1) = 2 * d + 2 := by omega
      have hrest :
          (∏ j ∈ Finset.range r, qInt (2 * k + 3 - 2 * (r + 1) + (j + 1 + 1))) =
          (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) * qInt (2 * k + 2 - r) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hr_eq]
        rw [Finset.prod_range_succ]
        have hlast : 2 * k + 3 - 2 * (r + 1) + (r - 1 + 1 + 1) = 2 * k + 2 - r := by omega
        rw [hlast]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
      rw [hrest, h1, h0]; ring
    have hprod_rhs :
        (∏ i ∈ Finset.range (r + 1), qInt (2 * k + 3 - 2 * r + i)) =
        (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
          qInt (2 * k + 2 - r) * qInt (2 * k + 3 - r) := by
      have hr_eq : r + 1 = (r - 1) + 1 + 1 := by omega
      conv_lhs => arg 1; rw [hr_eq]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : 2 * k + 3 - 2 * r + (r - 1) = 2 * k + 2 - r := by omega
      have h2 : 2 * k + 3 - 2 * r + (r - 1 + 1) = 2 * k + 3 - r := by omega
      rw [h1, h2]
    have hq : qInt (r + 2) + Polynomial.X ^ (r + 2) * qInt (2 * k + 1 - 2 * r) =
        qInt (2 * k + 3 - r) := by
      rw [qInt_add_shift]; congr 1; omega
    have hpow : Polynomial.X ^ (r * (r + 1) / 2) * Polynomial.X ^ r =
        (Polynomial.X : Polynomial ℤ) ^ (r * (r + 3) / 2) := by
      rw [← pow_add, tri_plus_self]
    rw [hpeel, hprod_rhs]
    calc Polynomial.X ^ (r * (r + 1) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 2)) * qInt (2 * d + 2)) *
            (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
            Polynomial.X ^ r * qInt (r + 2) * qInt (2 * k + 2 - r) +
          Polynomial.X ^ (r * (r + 3) / 2) * Polynomial.X ^ (r + 2) *
            (∏ t ∈ Finset.range d, qInt (2 * t + 2)) *
            (qInt (2 * k + 1 - 2 * r) * qInt (2 * d + 2) *
              (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
              qInt (2 * k + 2 - r))
        = (Polynomial.X ^ (r * (r + 1) / 2) * Polynomial.X ^ r) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 2)) * qInt (2 * d + 2)) *
            (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
            qInt (2 * k + 2 - r) * qInt (r + 2) +
          Polynomial.X ^ (r * (r + 3) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 2)) * qInt (2 * d + 2)) *
            (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
            qInt (2 * k + 2 - r) * (Polynomial.X ^ (r + 2) * qInt (2 * k + 1 - 2 * r)) := by ring
      _ = Polynomial.X ^ (r * (r + 3) / 2) *
            ((∏ t ∈ Finset.range d, qInt (2 * t + 2)) * qInt (2 * d + 2)) *
            (∏ i ∈ Finset.range (r - 1), qInt (2 * k + 3 - 2 * r + i)) *
            qInt (2 * k + 2 - r) *
            (qInt (r + 2) + Polynomial.X ^ (r + 2) * qInt (2 * k + 1 - 2 * r)) := by
            rw [hpow]; ring
      _ = _ := by rw [hq]; ring

/-- **Main Algebraic Telescoping Theorem for `muPerm k`**:
$$\sum_{r=0}^{k+1} E(k, r)\, q^r [\min(r, k) + 2]_q [2k + 2 - r]_q
  = [2k+3]_q \prod_{j=0}^{k} [2j+2]_q.$$ -/
public theorem muSum_eq_prod_qInt (k : ℕ) :
    (∑ r ∈ Finset.range (k + 2),
        evenSpiralTerm k r * Polynomial.X ^ r * qInt (min r k + 2) * qInt (2 * k + 2 - r)) =
      qInt (2 * k + 3) * ∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1)) := by
  have hsplit : Finset.range (k + 2) = insert 0 (Finset.Icc 1 (k + 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), muSum_tail k 1 le_rfl (by omega)]
  simp only [evenSpiralTerm, ↓reduceIte, pow_zero, mul_one, Nat.zero_min, zero_add, Nat.sub_zero,
    show k + 1 - 1 = k by omega, show 1 * (1 + 3) / 2 = 2 by rfl]
  have hprod2 : (∏ i ∈ Finset.range 2, qInt (2 * k + 3 - 2 * 1 + i)) =
      qInt (2 * k + 1) * qInt (2 * k + 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    have h1 : 2 * k + 3 - 2 * 1 + 0 = 2 * k + 1 := by omega
    have h2 : 2 * k + 3 - 2 * 1 + 1 = 2 * k + 2 := by omega
    rw [h1, h2]
  rw [hprod2, Finset.prod_range_succ]
  have hprod_eq : (∏ j ∈ Finset.range k, qInt (2 * (j + 1))) =
      ∏ t ∈ Finset.range k, qInt (2 * t + 2) :=
    Finset.prod_congr rfl fun t _ ↦ by congr 1
  rw [hprod_eq, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hq : qInt 2 + Polynomial.X ^ 2 * qInt (2 * k + 1) = qInt (2 * k + 3) := by
    rw [qInt_add_shift]; congr 1; omega
  linear_combination (∏ t ∈ Finset.range k, qInt (2 * t + 2)) * qInt (2 * k + 2) * hq

/-! ## Section 2: Even-Spiral Core `evenSpiralPerm k` and Exact 1-to-1 `{1, 2}` Peeling -/

public def evenSpiralFunVal (k i : ℕ) : ℕ :=
  if i < k + 1 then 2 * i + 1
  else if i = k + 1 then 0
  else 2 * (2 * k + 2 - i)

public def evenSpiralInvVal (k v : ℕ) : ℕ :=
  if v = 0 then k + 1
  else if v % 2 = 1 then v / 2
  else 2 * k + 2 - v / 2

/-- The even-length spiral core permutation
`ε_k = (2, 4, ..., 2k+2, 1, 2k+1, 2k-1, ..., 3) ∈ S_{2k+2}`
(0-indexed: `i ≤ k ↦ 2*i + 1`, `i = k + 1 ↦ 0`, `k + 1 < i ↦ 2 * (2*k + 2 - i)`). -/
public def evenSpiralPerm (k : ℕ) : Perm (Fin (2 * k + 2)) where
  toFun i := ⟨evenSpiralFunVal k i.val, by have := i.isLt; unfold evenSpiralFunVal; split_ifs <;> omega⟩
  invFun v := ⟨evenSpiralInvVal k v.val, by have := v.isLt; unfold evenSpiralInvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt; ext; change evenSpiralInvVal k (evenSpiralFunVal k i.val) = i.val
    unfold evenSpiralFunVal
    by_cases h1 : i.val < k + 1
    · simp only [h1, ↓reduceIte, evenSpiralInvVal]
      have ha : 2 * i.val + 1 ≠ 0 := by omega
      have hb : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [ha, hb, ↓reduceIte]; omega
    · by_cases h2 : i.val = k + 1
      · simp [h2, evenSpiralInvVal]
      · simp only [h1, h2, ↓reduceIte, evenSpiralInvVal]
        have ha : 2 * (2 * k + 2 - i.val) ≠ 0 := by omega
        have hb : ¬ (2 * (2 * k + 2 - i.val)) % 2 = 1 := by omega
        simp only [ha, hb, ↓reduceIte]; omega
  right_inv v := by
    have hv := v.isLt; ext; change evenSpiralFunVal k (evenSpiralInvVal k v.val) = v.val
    unfold evenSpiralInvVal
    by_cases h0 : v.val = 0
    · simp [h0, evenSpiralFunVal]
    · by_cases h1 : v.val % 2 = 1
      · simp only [h0, h1, ↓reduceIte, evenSpiralFunVal]
        have ha : v.val / 2 < k + 1 := by omega
        simp only [ha, ↓reduceIte]; omega
      · simp only [h0, h1, ↓reduceIte, evenSpiralFunVal]
        have ha : ¬ 2 * k + 2 - v.val / 2 < k + 1 := by omega
        have hb : 2 * k + 2 - v.val / 2 ≠ k + 1 := by omega
        simp only [ha, hb, ↓reduceIte]; omega

private lemma evenSpiralPerm_symm_val (k : ℕ) (v : Fin (2 * k + 2)) :
    ((evenSpiralPerm k).symm v).val = evenSpiralInvVal k v.val := rfl

public lemma mem_invSet_evenSpiralPerm (k : ℕ) (a b : Fin (2 * k + 2)) :
    (a, b) ∈ invSet (evenSpiralPerm k) ↔
      a < b ∧ ((a.val = 0 ∧ b.val % 2 = 1) ∨ (0 < a.val ∧ a.val % 2 = 0)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    have hplt := Fin.lt_def.mp hpos
    rw [evenSpiralPerm_symm_val, evenSpiralPerm_symm_val] at hplt
    unfold evenSpiralInvVal at hplt; split_ifs at hplt <;> omega
  · rintro ⟨hab, hcond⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, evenSpiralPerm_symm_val, evenSpiralPerm_symm_val]
    unfold evenSpiralInvVal; split_ifs <;> omega

/-- Value lift `{0, ..., 2k+1} ↪ {0, ..., 2k+3}` skipping `1` and `2`: `0 ↦ 0, x ≥ 1 ↦ x + 2`. -/
private def liftESVal {k : ℕ} (x : Fin (2 * k + 2)) : Fin (2 * k + 4) :=
  if x.val = 0 then ⟨0, by omega⟩ else ⟨x.val + 2, by have := x.isLt; omega⟩

private lemma liftESVal_val {k : ℕ} (x : Fin (2 * k + 2)) :
    (liftESVal x).val = if x.val = 0 then 0 else x.val + 2 := by
  unfold liftESVal; split_ifs <;> rfl

private lemma liftESVal_strictMono {k : ℕ} {x y : Fin (2 * k + 2)} :
    liftESVal x < liftESVal y ↔ x < y := by
  simp only [Fin.lt_def, liftESVal_val]; split_ifs <;> omega

private lemma liftESVal_injective {k : ℕ} : Function.Injective (@liftESVal k) := by
  intro x y h; have hv := congrArg Fin.val h; simp only [liftESVal_val] at hv
  apply Fin.ext; split_ifs at hv <;> omega

private lemma liftESVal_ne_one {k : ℕ} (x : Fin (2 * k + 2)) :
    liftESVal x ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftESVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftESVal_ne_two {k : ℕ} (x : Fin (2 * k + 2)) :
    liftESVal x ≠ ⟨2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftESVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma exists_liftESVal_of_ne {k : ℕ} {v : Fin (2 * k + 4)}
    (h1 : v ≠ ⟨1, by omega⟩) (h2 : v ≠ ⟨2, by omega⟩) :
    ∃ x : Fin (2 * k + 2), liftESVal x = v := by
  have hv1 : v.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  have hv2 : v.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
  have hvlt := v.isLt
  by_cases hv0 : v.val = 0
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftESVal_val, hv0])⟩
  · exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by
      simp only [liftESVal_val, show v.val - 2 ≠ 0 by omega, ↓reduceIte]; omega)⟩

private lemma mem_invSet_evenSpiralPerm_liftESVal (k : ℕ) (x y : Fin (2 * k + 2)) :
    (liftESVal x, liftESVal y) ∈ invSet (evenSpiralPerm (k + 1)) ↔ (x, y) ∈ invSet (evenSpiralPerm k) := by
  rw [mem_invSet_evenSpiralPerm, mem_invSet_evenSpiralPerm, liftESVal_strictMono]
  simp only [liftESVal_val]
  have hx := x.isLt; have hy := y.isLt
  constructor
  · rintro ⟨hxy, h⟩; refine ⟨hxy, ?_⟩; have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte] at h
      left; rcases h with ⟨_, hyo⟩ | ⟨h0, _⟩
      · exact ⟨hx0, by omega⟩
      · omega
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte] at h
      right; rcases h with ⟨h0, _⟩ | ⟨_, hxe⟩
      · omega
      · exact ⟨by omega, by omega⟩
  · rintro ⟨hxy, h⟩; refine ⟨hxy, ?_⟩; have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      left; rcases h with ⟨_, hyo⟩ | ⟨h0, _⟩
      · exact ⟨trivial, by omega⟩
      · omega
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      right; rcases h with ⟨h0, _⟩ | ⟨_, hxe⟩
      · omega
      · exact ⟨by omega, by omega⟩

/-- Every `u ∈ lowerInterval (evenSpiralPerm k)` places `0` at position `≤ k + 1`. -/
public lemma posZero_le_of_mem_lowerInterval_evenSpiralPerm {k : ℕ} {u : Perm (Fin (2 * k + 2))}
    (hu : u ∈ lowerInterval (evenSpiralPerm k)) :
    (u.symm ⟨0, by omega⟩).val ≤ k + 1 := by
  have hsub : invSet u ⊆ invSet (evenSpiralPerm k) := mem_lowerInterval.mp hu
  let P := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p < u.symm ⟨0, by omega⟩
  have hP_card : P.card = (u.symm ⟨0, by omega⟩).val := by
    calc P.card = (Finset.range (u.symm ⟨0, by omega⟩).val).card := by
          symm
          refine Finset.card_bij
            (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := (u.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
          · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
          · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
      _ = (u.symm ⟨0, by omega⟩).val := Finset.card_range _
  have hodd_P : ∀ p ∈ P, (u p).val % 2 = 1 := by
    intro p hp
    have hplt : p < u.symm ⟨0, by omega⟩ := (Finset.mem_filter.mp hp).2
    have hne0 : (u p).val ≠ 0 := fun h0 ↦
      ne_of_lt hplt (u.injective ((Fin.ext h0).trans (u.apply_symm_apply _).symm))
    have h0lt : (⟨0, by omega⟩ : Fin (2 * k + 2)) < u p := Fin.lt_def.mpr (by dsimp; omega)
    have hinv := hsub (mem_invSet_mk.mpr ⟨h0lt, by rwa [u.symm_apply_apply]⟩)
    rcases (mem_invSet_evenSpiralPerm k _ _).mp hinv with ⟨_, h⟩
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h1
    · exfalso; change (0 : ℕ) < 0 at h1; omega
  have hP_le : P.card ≤ (Finset.range (k + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (u p).val / 2) ?_ ?_
    · intro p hp; have := hodd_P p hp; have := (u p).isLt
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show (u p).val / 2 < k + 1 by omega))
    · intro p₁ hp₁ p₂ hp₂ heq
      have := hodd_P p₁ hp₁; have := hodd_P p₂ hp₂
      change (u p₁).val / 2 = (u p₂).val / 2 at heq
      exact u.injective (Fin.ext (by omega))
  rw [hP_card, Finset.card_range] at hP_le; exact hP_le

/-- Key structural property of `evenSpiralPerm k`: in ANY `v ∈ lowerInterval (evenSpiralPerm k)`,
the maximum value `2*k + 1` appears at position `≥ k` (since all `k` smaller odd values precede it). -/
public lemma posMax_ge_of_mem_lowerInterval_evenSpiralPerm {k : ℕ} {v : Perm (Fin (2 * k + 2))}
    (hv : v ∈ lowerInterval (evenSpiralPerm k)) :
    k ≤ (v.symm ⟨2 * k + 1, by omega⟩).val := by
  have hsub : invSet v ⊆ invSet (evenSpiralPerm k) := mem_lowerInterval.mp hv
  let Q := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p < v.symm ⟨2 * k + 1, by omega⟩
  have hQ_card : Q.card = (v.symm ⟨2 * k + 1, by omega⟩).val := by
    calc Q.card = (Finset.range (v.symm ⟨2 * k + 1, by omega⟩).val).card := by
          symm
          refine Finset.card_bij
            (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := (v.symm ⟨2 * k + 1, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
          · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
          · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
      _ = (v.symm ⟨2 * k + 1, by omega⟩).val := Finset.card_range _
  have hle : (Finset.range k).card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun a ↦ v.symm ⟨min (2 * a + 1) (2 * k + 1), by omega⟩) ?_ ?_
    · intro a ha; rw [Finset.mem_coe, Finset.mem_range] at ha
      have hmin : min (2 * a + 1) (2 * k + 1) = 2 * a + 1 := by omega
      have hnot_inv : (⟨2 * a + 1, by omega⟩, ⟨2 * k + 1, by omega⟩) ∉ invSet (evenSpiralPerm k) := by
        rw [mem_invSet_evenSpiralPerm]
        rintro ⟨_, h⟩
        rcases h with ⟨h0, _⟩ | ⟨_, h2⟩
        · change 2 * a + 1 = 0 at h0; omega
        · change (2 * a + 1) % 2 = 0 at h2; omega
      have hnot_v : (⟨2 * a + 1, by omega⟩, ⟨2 * k + 1, by omega⟩) ∉ invSet v :=
        fun h ↦ hnot_inv (hsub h)
      rw [mem_invSet_mk] at hnot_v
      have hlt_val : (⟨2 * a + 1, by omega⟩ : Fin (2 * k + 2)) < ⟨2 * k + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hle_pos : v.symm ⟨2 * a + 1, by omega⟩ ≤ v.symm ⟨2 * k + 1, by omega⟩ :=
        not_lt.mp fun hlt ↦ hnot_v ⟨hlt_val, hlt⟩
      have hlt_pos : v.symm ⟨2 * a + 1, by omega⟩ < v.symm ⟨2 * k + 1, by omega⟩ :=
        lt_of_le_of_ne hle_pos (v.symm.injective.ne (ne_of_lt hlt_val))
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      convert hlt_pos using 2; exact Fin.ext hmin
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
      have hval := congrArg Fin.val (v.symm.injective heq)
      dsimp only at hval; omega
  rw [Finset.card_range, hQ_card] at hle; exact hle

private def mkESFun {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)) :
    Fin (2 * k + 4) → Fin (2 * k + 4) :=
  insertFin pos1 ⟨1, by omega⟩ (insertFin j ⟨2, by omega⟩ (fun p ↦ liftESVal (v p)))

private lemma mkESFun_injective {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)) :
    Function.Injective (mkESFun v j pos1) := by
  intro p₁ p₂ h
  dsimp only [mkESFun] at h
  by_cases hp₁ : p₁ = pos1 <;> by_cases hp₂ : p₂ = pos1
  · rw [hp₁, hp₂]
  · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
    rw [hp₁, insertFin_apply_same, insertFin_apply_succAbove] at h
    by_cases hq₂ : q₂ = j
    · rw [hq₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 1 = 2 at this; omega
    · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
      rw [insertFin_apply_succAbove] at h; exact absurd h.symm (liftESVal_ne_one _)
  · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
    rw [hp₂, insertFin_apply_same, insertFin_apply_succAbove] at h
    by_cases hq₁ : q₁ = j
    · rw [hq₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 2 = 1 at this; omega
    · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
      rw [insertFin_apply_succAbove] at h; exact absurd h (liftESVal_ne_one _)
  · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
    obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
    rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
    congr 1
    by_cases hq₁ : q₁ = j <;> by_cases hq₂ : q₂ = j
    · rw [hq₁, hq₂]
    · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
      rw [hq₁, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd h.symm (liftESVal_ne_two _)
    · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
      rw [hq₂, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd h (liftESVal_ne_two _)
    · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
      obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1; exact v.injective (liftESVal_injective h)

private noncomputable def mkESPerm {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)) :
    Perm (Fin (2 * k + 4)) :=
  Equiv.ofBijective (mkESFun v j pos1) ((Finite.injective_iff_bijective).mp (mkESFun_injective v j pos1))

private lemma mkESPerm_symm_one {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)) :
    (mkESPerm v j pos1).symm ⟨1, by omega⟩ = pos1 := by
  apply (mkESPerm v j pos1).injective; rw [Equiv.apply_symm_apply]
  change ⟨1, by omega⟩ = mkESFun v j pos1 pos1; simp [mkESFun, insertFin_apply_same]

private lemma mkESPerm_symm_two {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)) :
    (mkESPerm v j pos1).symm ⟨2, by omega⟩ = pos1.succAbove j := by
  apply (mkESPerm v j pos1).injective; rw [Equiv.apply_symm_apply]
  change ⟨2, by omega⟩ = mkESFun v j pos1 (pos1.succAbove j)
  simp [mkESFun, insertFin_apply_succAbove, insertFin_apply_same]

private lemma mkESPerm_symm_lift {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4))
    (x : Fin (2 * k + 2)) :
    (mkESPerm v j pos1).symm (liftESVal x) = pos1.succAbove (j.succAbove (v.symm x)) := by
  apply (mkESPerm v j pos1).injective; rw [Equiv.apply_symm_apply]
  change liftESVal x = mkESFun v j pos1 (pos1.succAbove (j.succAbove (v.symm x)))
  simp [mkESFun, insertFin_apply_succAbove]

private lemma exists_peel_evenSpiral {k : ℕ} (u : Perm (Fin (2 * k + 4))) :
    ∃ (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4)),
      pos1 = u.symm ⟨1, by omega⟩ ∧
      pos1.succAbove j = u.symm ⟨2, by omega⟩ ∧
      (∀ p : Fin (2 * k + 2), liftESVal (v p) = u (pos1.succAbove (j.succAbove p))) := by
  let pos1 := u.symm ⟨1, by omega⟩
  have h2ne : u.symm ⟨2, by omega⟩ ≠ pos1 := fun h ↦ by
    have := congrArg Fin.val (u.symm.injective h); change 2 = 1 at this; omega
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h2ne
  have hval_ex : ∀ p : Fin (2 * k + 2), ∃ x : Fin (2 * k + 2),
      liftESVal x = u (pos1.succAbove (j.succAbove p)) := by
    intro p; apply exists_liftESVal_of_ne
    · intro h1
      have : pos1.succAbove (j.succAbove p) = pos1 :=
        u.injective (h1.trans (u.apply_symm_apply ⟨1, by omega⟩).symm)
      exact Fin.succAbove_ne pos1 _ this
    · intro h2
      have : pos1.succAbove (j.succAbove p) = pos1.succAbove j :=
        u.injective (h2.trans (by rw [hj, u.apply_symm_apply]))
      exact Fin.succAbove_ne j p (Fin.succAbove_right_injective this)
  let f : Fin (2 * k + 2) → Fin (2 * k + 2) := fun p ↦ Classical.choose (hval_ex p)
  have hf : ∀ p, liftESVal (f p) = u (pos1.succAbove (j.succAbove p)) :=
    fun p ↦ Classical.choose_spec (hval_ex p)
  have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
    have := congrArg liftESVal h; rw [hf, hf] at this
    exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective this))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), j, pos1, rfl, hj, hf⟩

private lemma length_mkESPerm {k : ℕ} (v : Perm (Fin (2 * k + 2))) (j : Fin (2 * k + 3)) (pos1 : Fin (2 * k + 4))
    (hvj : (v.symm ⟨0, by omega⟩).val < j.val)
    (hpos1 : (pos1.val = 1 ∧ (v.symm ⟨0, by omega⟩).val = 0) ∨ pos1.val = 0) :
    length (mkESPerm v j pos1) =
      length v + (j.val - 1) + (if pos1.val = 0 then 1 else 0) := by
  classical
  rw [← funcInv_perm (mkESPerm v j pos1)]
  change funcInv (insertFin pos1 ⟨1, by omega⟩ (insertFin j ⟨2, by omega⟩ (fun p ↦ liftESVal (v p)))) = _
  rw [funcInv_insertFin, funcInv_insertFin]
  have hA : funcInv (fun p : Fin (2 * k + 2) ↦ liftESVal (v p)) = length v := by
    rw [← funcInv_perm v]; unfold funcInv
    exact congrArg Finset.card (by ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftESVal_strictMono])
  have hB1 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
      p.val < j.val ∧ ⟨2, by omega⟩ < liftESVal (v p)).card = j.val - 1 := by
    let Slt := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p.val < j.val
    have hSlt_card : Slt.card = j.val := by
      calc Slt.card = (Finset.range j.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
        _ = j.val := Finset.card_range _
    have h0mem : v.symm ⟨0, by omega⟩ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
    have heq_erase :
        ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
            p.val < j.val ∧ ⟨2, by omega⟩ < liftESVal (v p)) =
        Slt.erase (v.symm ⟨0, by omega⟩) := by
      ext p; simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpj, hgt⟩; refine ⟨?_, hpj⟩
        intro hpeq; rw [hpeq, v.apply_symm_apply] at hgt
        have := Fin.lt_def.mp hgt; simp [liftESVal_val] at this
      · rintro ⟨hpne, hpj⟩; refine ⟨hpj, ?_⟩
        have hvne : (v p).val ≠ 0 := fun h ↦ hpne (v.injective (by rw [v.apply_symm_apply]; exact Fin.ext h))
        rw [Fin.lt_def, liftESVal_val]; simp only [hvne, ↓reduceIte]; omega
    rw [heq_erase, Finset.card_erase_of_mem h0mem, hSlt_card]
  have hB2 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
      j.val ≤ p.val ∧ liftESVal (v p) < ⟨2, by omega⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hge, hlt⟩
    have hlt' := Fin.lt_def.mp hlt; simp only [liftESVal_val] at hlt'
    have hv0 : (v p).val = 0 := by split_ifs at hlt' <;> omega
    have hpeq : p = v.symm ⟨0, by omega⟩ := v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hv0)
    rw [hpeq] at hge; omega
  let f1 : Fin (2 * k + 3) → Fin (2 * k + 4) := insertFin j ⟨2, by omega⟩ (fun p ↦ liftESVal (v p))
  have hf1_lt1 : ∀ q : Fin (2 * k + 3), f1 q < ⟨1, by omega⟩ ↔ q = j.succAbove (v.symm ⟨0, by omega⟩) := by
    intro q
    by_cases hq : q = j
    · rw [hq]; simp only [f1, insertFin_apply_same]
      constructor
      · intro h; have := Fin.lt_def.mp h; change 2 < 1 at this; omega
      · intro h; exact absurd h.symm (Fin.succAbove_ne j _)
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
      simp only [f1, insertFin_apply_succAbove, Fin.lt_def, liftESVal_val, Fin.succAbove_right_inj]
      constructor
      · intro hlt; have hv0 : (v p).val = 0 := by split_ifs at hlt <;> omega
        exact v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hv0)
      · rintro rfl; rw [v.apply_symm_apply]; simp
  rcases hpos1 with ⟨hpos1_eq, hv0⟩ | hpos1_eq
  · have hC1 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        q.val < pos1.val ∧ ⟨1, by omega⟩ < f1 q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hqlt, hgt⟩
      have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by change q.val = 0; omega)
      have hj0 : j.succAbove (v.symm ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
        have hv0_eq : v.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hv0
        rw [hv0_eq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
      have hf10 : f1 q < ⟨1, by omega⟩ := (hf1_lt1 q).mpr (by rw [hq0, hj0])
      exact lt_asymm hgt hf10
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        pos1.val ≤ q.val ∧ f1 q < ⟨1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hqge, hlt⟩
      have hqeq := (hf1_lt1 q).mp hlt
      have hj0 : (j.succAbove (v.symm ⟨0, by omega⟩)).val = 0 := by
        have hv0_eq : v.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hv0
        rw [hv0_eq, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
      rw [hqeq, hj0] at hqge; omega
    rw [hA, hB1, hB2, hC1, hC2, show (if pos1.val = 0 then 1 else 0) = 0 by simp [hpos1_eq]]
  · have hC1 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        q.val < pos1.val ∧ ⟨1, by omega⟩ < f1 q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro q _ ⟨hqlt, _⟩; omega
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        pos1.val ≤ q.val ∧ f1 q < ⟨1, by omega⟩).card = 1 := by
      have hfilt : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
          pos1.val ≤ q.val ∧ f1 q < ⟨1, by omega⟩) = {j.succAbove (v.symm ⟨0, by omega⟩)} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hf1_lt1]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨by omega, rfl⟩
      rw [hfilt, Finset.card_singleton]
    rw [hA, hB1, hB2, hC1, hC2, show (if pos1.val = 0 then 1 else 0) = 1 by simp [hpos1_eq]]

private lemma evenSpiral_step_zero (k : ℕ) :
    (∑ u ∈ (lowerInterval (evenSpiralPerm (k + 1))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = 0),
        (Polynomial.X : Polynomial ℤ) ^ length u) =
      qInt (2 * k + 2) *
        ∑ v ∈ (lowerInterval (evenSpiralPerm k)).filter (fun v ↦ (v.symm ⟨0, by omega⟩).val = 0),
          (Polynomial.X : Polynomial ℤ) ^ length v := by
  classical
  let pos1 : Fin (2 * k + 4) := ⟨1, by omega⟩
  let V0 := (lowerInterval (evenSpiralPerm k)).filter fun v ↦ (v.symm ⟨0, by omega⟩).val = 0
  let J := (Finset.univ : Finset (Fin (2 * k + 3))).filter fun j ↦ 0 < j.val
  have hJ_sum : ∑ j ∈ J, (Polynomial.X : Polynomial ℤ) ^ (j.val - 1) = qInt (2 * k + 2) := by
    rw [qInt]
    refine Finset.sum_nbij' (fun j ↦ j.val - 1) (fun a ↦ ⟨min (a + 1) (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_range.mpr (by omega)
    · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Fin.ext (by dsimp; omega)
    · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
    · intro _ _; rfl
  rw [← hJ_sum, Finset.sum_mul]
  calc (∑ u ∈ (lowerInterval (evenSpiralPerm (k + 1))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = 0),
          (Polynomial.X : Polynomial ℤ) ^ length u)
      = ∑ p ∈ V0 ×ˢ J, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + (p.2.val - 1)) := by
        symm
        refine Finset.sum_bij (fun p _ ↦ mkESPerm p.1 p.2 pos1) ?_ ?_ ?_ ?_
        · rintro ⟨v, j⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hv, hj⟩
          rcases Finset.mem_filter.mp hv with ⟨hv_low, hv0⟩
          have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
          dsimp only at hv0 hjpos
          have hv_sub := mem_lowerInterval.mp hv_low
          refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_⟩
          · intro ⟨a, b⟩ hab
            rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
            have ha_lt := a.isLt; have hb_lt := b.isLt; have hltv := Fin.lt_def.mp hlt
            by_cases ha1 : a.val = 1
            · exfalso
              have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
              rw [ha_eq, mkESPerm_symm_one] at hpos
              have hpos0 : (mkESPerm v j pos1).symm b = ⟨0, by omega⟩ := Fin.ext (by
                have := Fin.lt_def.mp hpos; change ((mkESPerm v j pos1).symm b).val < 1 at this
                change ((mkESPerm v j pos1).symm b).val = 0; omega)
              have hb_eq : b = mkESPerm v j pos1 ⟨0, by omega⟩ := by rw [← hpos0, Equiv.apply_symm_apply]
              have h0val : mkESPerm v j pos1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
                have hzero : pos1.succAbove (j.succAbove (v.symm ⟨0, by omega⟩)) = ⟨0, by omega⟩ := by
                  have h1 : (j.succAbove (v.symm ⟨0, by omega⟩)).val = 0 := by
                    rw [Fin.succAbove_of_castSucc_lt j (v.symm ⟨0, by omega⟩)
                      (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)), Fin.val_castSucc]
                    exact hv0
                  have hpos1_val : pos1.val = 1 := rfl
                  rw [Fin.succAbove_of_castSucc_lt pos1 _
                    (Fin.lt_def.mpr (by rw [Fin.val_castSucc, h1, hpos1_val]; omega))]
                  exact Fin.ext (by rw [Fin.val_castSucc]; exact h1)
                have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
                calc mkESPerm v j pos1 ⟨0, by omega⟩
                    = mkESPerm v j pos1 ((mkESPerm v j pos1).symm (liftESVal (k := k) ⟨0, by omega⟩)) := by
                        rw [mkESPerm_symm_lift, hzero]
                  _ = ⟨0, by omega⟩ := by rw [Equiv.apply_symm_apply, h0lift]
              rw [h0val] at hb_eq; rw [hb_eq] at hltv; dsimp at hltv; omega
            · by_cases ha2 : a.val = 2
              · rw [mem_invSet_evenSpiralPerm]; exact ⟨hlt, Or.inr ⟨by omega, by omega⟩⟩
              · obtain ⟨x, hx⟩ := exists_liftESVal_of_ne (fun h ↦ ha1 (congrArg Fin.val h)) (fun h ↦ ha2 (congrArg Fin.val h))
                by_cases hb1 : b.val = 1
                · rw [mem_invSet_evenSpiralPerm]; exact ⟨hlt, Or.inl ⟨by omega, by omega⟩⟩
                · by_cases hb2 : b.val = 2
                  · exfalso
                    have ha0 : a.val = 0 := by omega
                    have hx0 : x = ⟨0, by omega⟩ := by
                      have := congrArg Fin.val hx; rw [liftESVal_val, ha0] at this
                      by_cases hxv : x.val = 0
                      · exact Fin.ext hxv
                      · simp only [hxv, ↓reduceIte] at this; omega
                    rw [← hx, hx0, show b = ⟨2, by omega⟩ from Fin.ext hb2, mkESPerm_symm_lift, mkESPerm_symm_two] at hpos
                    have hlt' : j < j.succAbove (v.symm ⟨0, by omega⟩) := Fin.succAbove_lt_succAbove_iff.mp hpos
                    have hvj : (v.symm ⟨0, by omega⟩).val < j.val := by omega
                    exact lt_asymm hlt' ((succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mpr hvj)
                  · obtain ⟨y, hy⟩ := exists_liftESVal_of_ne (fun h ↦ hb1 (congrArg Fin.val h)) (fun h ↦ hb2 (congrArg Fin.val h))
                    rw [← hx, ← hy, mem_invSet_evenSpiralPerm_liftESVal]
                    apply hv_sub; rw [mem_invSet_mk]
                    refine ⟨liftESVal_strictMono.mp (by rw [hx, hy]; exact hlt), ?_⟩
                    rw [← hx, ← hy, mkESPerm_symm_lift, mkESPerm_symm_lift] at hpos
                    exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
          · have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            rw [← h0lift, mkESPerm_symm_lift]
            have h1 : (j.succAbove (v.symm ⟨0, by omega⟩)).val = 0 := by
              rw [Fin.succAbove_of_castSucc_lt j (v.symm ⟨0, by omega⟩)
                (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)), Fin.val_castSucc]
              exact hv0
            have hpos1_val : pos1.val = 1 := rfl
            rw [Fin.succAbove_of_castSucc_lt pos1 _
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc, h1, hpos1_val]; omega)), Fin.val_castSucc]
            exact h1
        · rintro ⟨v₁, j₁⟩ _ ⟨v₂, j₂⟩ _ heq
          have hj : j₁ = j₂ := Fin.succAbove_right_injective (p := pos1) (by
            rw [← mkESPerm_symm_two v₁ j₁ pos1, ← mkESPerm_symm_two v₂ j₂ pos1, heq])
          subst hj
          have hv : v₁ = v₂ := by
            apply Equiv.Perm.ext; intro p; apply liftESVal_injective
            have h := congrArg (fun u : Perm (Fin (2 * k + 4)) ↦ u (pos1.succAbove (j₁.succAbove p))) heq
            simpa [mkESPerm, mkESFun, insertFin_apply_succAbove] using h
          exact Prod.ext hv rfl
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_low, hu0⟩
          have hsub := mem_lowerInterval.mp hu_low
          have hnot_inv : ∀ a b : Fin (2 * k + 4), a < b → (a, b) ∉ invSet (evenSpiralPerm (k + 1)) → u.symm a < u.symm b := by
            intro a b hab hnot
            have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
            rw [mem_invSet_mk] at hnot_u
            exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩) (u.symm.injective.ne (ne_of_lt hab))
          obtain ⟨v, j, p1, hp1, hj, hv_eq⟩ := exists_peel_evenSpiral u
          have hp1_eq : p1 = pos1 := by
            apply Fin.ext; change p1.val = 1
            have hne0 : p1.val ≠ 0 := by
              intro h0; rw [hp1] at h0
              have h1 := congrArg Fin.val (u.symm.injective (Fin.ext (h0.trans hu0.symm)))
              change 1 = 0 at h1; omega
            by_contra hne1
            have hge2 : 2 ≤ p1.val := by omega
            let b := u ⟨1, by omega⟩
            have hb_ne0 : b.val ≠ 0 := fun h ↦ by
              have : (⟨1, by omega⟩ : Fin (2 * k + 4)) = u.symm ⟨0, by omega⟩ :=
                u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm)
              have := congrArg Fin.val this; change 1 = (u.symm ⟨0, by omega⟩).val at this; omega
            have hb_ne1 : b.val ≠ 1 := fun h ↦ by
              have : (⟨1, by omega⟩ : Fin (2 * k + 4)) = u.symm ⟨1, by omega⟩ :=
                u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm)
              rw [← hp1] at this; have := congrArg Fin.val this; change 1 = p1.val at this; omega
            have h1b : u.symm ⟨1, by omega⟩ < u.symm b := by
              apply hnot_inv ⟨1, by omega⟩ b (Fin.lt_def.mpr (show 1 < b.val by omega))
              rw [mem_invSet_evenSpiralPerm]; rintro ⟨_, ⟨h0, _⟩ | ⟨_, h2⟩⟩
              · change (1 : ℕ) = 0 at h0; omega
              · change (1 : ℕ) % 2 = 0 at h2; omega
            rw [u.symm_apply_apply, ← hp1] at h1b
            have := Fin.lt_def.mp h1b; change p1.val < 1 at this; omega
          subst hp1_eq
          have hu_eq : mkESPerm v j pos1 = u := by
            ext p; change (mkESFun v j pos1 p).val = (u p).val
            dsimp only [mkESFun]
            by_cases hp : p = pos1
            · rw [hp, insertFin_apply_same, hp1, u.apply_symm_apply]
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
              rw [insertFin_apply_succAbove]
              by_cases hq : q = j
              · rw [hq, insertFin_apply_same, hj, u.apply_symm_apply]
              · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hq
                rw [insertFin_apply_succAbove, hv_eq t]
          have hv0 : (v.symm ⟨0, by omega⟩).val = 0 := by
            have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            have h := mkESPerm_symm_lift v j pos1 ⟨0, by omega⟩
            rw [h0lift, hu_eq] at h
            have hval := congrArg Fin.val h; rw [hu0] at hval
            have h1 : (j.succAbove (v.symm ⟨0, by omega⟩)).val = 0 := by
              by_cases hlt : (j.succAbove (v.symm ⟨0, by omega⟩)).val < 1
              · omega
              · have hpos1_val : pos1.val = 1 := rfl
                rw [Fin.succAbove_of_le_castSucc pos1 _
                  (Fin.le_def.mpr (by rw [Fin.val_castSucc, hpos1_val]; omega)), Fin.val_succ] at hval
                omega
            by_cases hlt : (v.symm ⟨0, by omega⟩).val < j.val
            · rw [Fin.succAbove_of_castSucc_lt j (v.symm ⟨0, by omega⟩) (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact hlt)),
                  Fin.val_castSucc] at h1
              exact h1
            · have hge : j.val ≤ (v.symm ⟨0, by omega⟩).val := by omega
              rw [Fin.succAbove_of_le_castSucc j (v.symm ⟨0, by omega⟩) (Fin.le_def.mpr (by rw [Fin.val_castSucc]; exact hge))] at h1
              dsimp at h1; omega
          have hjpos : 0 < j.val := by
            have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
              hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (0 : ℕ) < 2 by omega))
                (by rw [mem_invSet_evenSpiralPerm]; rintro ⟨_, ⟨_, h1⟩ | ⟨h1, _⟩⟩ <;> dsimp at h1 <;> omega)
            rw [← hj] at h02
            have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            have h := mkESPerm_symm_lift v j pos1 ⟨0, by omega⟩
            rw [h0lift, hu_eq] at h; rw [h] at h02
            have := (succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mp (Fin.succAbove_lt_succAbove_iff.mp h02)
            omega
          have hv_low : v ∈ lowerInterval (evenSpiralPerm k) := by
            rw [mem_lowerInterval]; intro ⟨x, y⟩ hxy
            rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
            rw [← mem_invSet_evenSpiralPerm_liftESVal]
            apply hsub; rw [← hu_eq, mem_invSet_mk]
            refine ⟨liftESVal_strictMono.mpr h1, ?_⟩
            rw [mkESPerm_symm_lift, mkESPerm_symm_lift]
            exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h2)
          exact ⟨(v, j), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv_low, hv0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjpos⟩⟩, hu_eq⟩
        · rintro ⟨v, j⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hv, hj⟩
          have hv0 := (Finset.mem_filter.mp hv).2
          have hjpos := (Finset.mem_filter.mp hj).2
          dsimp only at hv0 hjpos ⊢
          rw [length_mkESPerm v j pos1 (by omega) (Or.inl ⟨rfl, hv0⟩)]
          simp [pos1]
    _ = ∑ j ∈ J, (Polynomial.X : Polynomial ℤ) ^ (j.val - 1) *
          ∑ v ∈ V0, (Polynomial.X : Polynomial ℤ) ^ length v := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [pow_add, mul_comm]

private lemma evenSpiral_step_succ (k s : ℕ) (hs_le : s ≤ k + 1) :
    (∑ u ∈ (lowerInterval (evenSpiralPerm (k + 1))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = s + 1),
        (Polynomial.X : Polynomial ℤ) ^ length u) =
      Polynomial.X ^ (s + 1) * qInt (2 * k + 2 - s) *
        ∑ v ∈ (lowerInterval (evenSpiralPerm k)).filter (fun v ↦ (v.symm ⟨0, by omega⟩).val = s),
          (Polynomial.X : Polynomial ℤ) ^ length v := by
  classical
  let pos1 : Fin (2 * k + 4) := ⟨0, by omega⟩
  let Vs := (lowerInterval (evenSpiralPerm k)).filter fun v ↦ (v.symm ⟨0, by omega⟩).val = s
  let Js := (Finset.univ : Finset (Fin (2 * k + 3))).filter fun j ↦ s < j.val
  have hJs_sum : ∑ j ∈ Js, (Polynomial.X : Polynomial ℤ) ^ j.val =
      Polynomial.X ^ (s + 1) * qInt (2 * k + 2 - s) := by
    rw [qInt, Finset.mul_sum]
    refine Finset.sum_nbij' (fun j ↦ j.val - (s + 1)) (fun a ↦ ⟨min (s + 1 + a) (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_range.mpr (by omega)
    · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Fin.ext (by dsimp; omega)
    · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
    · intro j hj; have := (Finset.mem_filter.mp hj).2; rw [← pow_add]; congr 1; omega
  rw [← hJs_sum, Finset.sum_mul]
  calc (∑ u ∈ (lowerInterval (evenSpiralPerm (k + 1))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = s + 1),
          (Polynomial.X : Polynomial ℤ) ^ length u)
      = ∑ p ∈ Vs ×ˢ Js, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + p.2.val) := by
        symm
        refine Finset.sum_bij (fun p _ ↦ mkESPerm p.1 p.2 pos1) ?_ ?_ ?_ ?_
        · rintro ⟨v, j⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hv, hj⟩
          rcases Finset.mem_filter.mp hv with ⟨hv_low, hvs⟩
          have hjgt : s < j.val := (Finset.mem_filter.mp hj).2
          dsimp only at hvs hjgt
          have hv_sub := mem_lowerInterval.mp hv_low
          refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_⟩
          · intro ⟨a, b⟩ hab
            rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
            have ha_lt := a.isLt; have hb_lt := b.isLt; have hltv := Fin.lt_def.mp hlt
            by_cases ha1 : a.val = 1
            · exfalso
              have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
              rw [ha_eq, mkESPerm_symm_one] at hpos
              have := Fin.lt_def.mp hpos; dsimp [pos1] at this; omega
            · by_cases ha2 : a.val = 2
              · rw [mem_invSet_evenSpiralPerm]; exact ⟨hlt, Or.inr ⟨by omega, by omega⟩⟩
              · obtain ⟨x, hx⟩ := exists_liftESVal_of_ne (fun h ↦ ha1 (congrArg Fin.val h)) (fun h ↦ ha2 (congrArg Fin.val h))
                by_cases hb1 : b.val = 1
                · rw [mem_invSet_evenSpiralPerm]; exact ⟨hlt, Or.inl ⟨by omega, by omega⟩⟩
                · by_cases hb2 : b.val = 2
                  · exfalso
                    have ha0 : a.val = 0 := by omega
                    have hx0 : x = ⟨0, by omega⟩ := by
                      have := congrArg Fin.val hx; rw [liftESVal_val, ha0] at this
                      by_cases hxv : x.val = 0
                      · exact Fin.ext hxv
                      · simp only [hxv, ↓reduceIte] at this; omega
                    rw [← hx, hx0, show b = ⟨2, by omega⟩ from Fin.ext hb2, mkESPerm_symm_lift, mkESPerm_symm_two] at hpos
                    have hlt' : j < j.succAbove (v.symm ⟨0, by omega⟩) := Fin.succAbove_lt_succAbove_iff.mp hpos
                    exact lt_asymm hlt' ((succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mpr (by omega))
                  · obtain ⟨y, hy⟩ := exists_liftESVal_of_ne (fun h ↦ hb1 (congrArg Fin.val h)) (fun h ↦ hb2 (congrArg Fin.val h))
                    rw [← hx, ← hy, mem_invSet_evenSpiralPerm_liftESVal]
                    apply hv_sub; rw [mem_invSet_mk]
                    refine ⟨liftESVal_strictMono.mp (by rw [hx, hy]; exact hlt), ?_⟩
                    rw [← hx, ← hy, mkESPerm_symm_lift, mkESPerm_symm_lift] at hpos
                    exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
          · have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            rw [← h0lift, mkESPerm_symm_lift]
            have h1 : (j.succAbove (v.symm ⟨0, by omega⟩)).val = s := by
              rw [Fin.succAbove_of_castSucc_lt j (v.symm ⟨0, by omega⟩)
                (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)), Fin.val_castSucc]
              exact hvs
            have hpos1_val : pos1.val = 0 := rfl
            rw [Fin.succAbove_of_le_castSucc pos1 _
              (Fin.le_def.mpr (by rw [Fin.val_castSucc, hpos1_val]; omega)), Fin.val_succ, h1]
        · rintro ⟨v₁, j₁⟩ _ ⟨v₂, j₂⟩ _ heq
          have hj : j₁ = j₂ := Fin.succAbove_right_injective (p := pos1) (by
            rw [← mkESPerm_symm_two v₁ j₁ pos1, ← mkESPerm_symm_two v₂ j₂ pos1, heq])
          subst hj
          have hv : v₁ = v₂ := by
            apply Equiv.Perm.ext; intro p; apply liftESVal_injective
            have h := congrArg (fun u : Perm (Fin (2 * k + 4)) ↦ u (pos1.succAbove (j₁.succAbove p))) heq
            simpa [mkESPerm, mkESFun, insertFin_apply_succAbove] using h
          exact Prod.ext hv rfl
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_low, hu0⟩
          have hsub := mem_lowerInterval.mp hu_low
          have hnot_inv : ∀ a b : Fin (2 * k + 4), a < b → (a, b) ∉ invSet (evenSpiralPerm (k + 1)) → u.symm a < u.symm b := by
            intro a b hab hnot
            have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
            rw [mem_invSet_mk] at hnot_u
            exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩) (u.symm.injective.ne (ne_of_lt hab))
          obtain ⟨v, j, p1, hp1, hj, hv_eq⟩ := exists_peel_evenSpiral u
          have hp1_eq : p1 = pos1 := by
            apply Fin.ext; dsimp [pos1]
            by_contra hne0
            let b := u ⟨0, by omega⟩
            have hb_ne0 : b.val ≠ 0 := fun h ↦ by
              have : (⟨0, by omega⟩ : Fin (2 * k + 4)) = u.symm ⟨0, by omega⟩ :=
                u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm)
              have := congrArg Fin.val this; change 0 = (u.symm ⟨0, by omega⟩).val at this; omega
            have hb_ne1 : b.val ≠ 1 := fun h ↦ by
              have : (⟨0, by omega⟩ : Fin (2 * k + 4)) = u.symm ⟨1, by omega⟩ :=
                u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm)
              rw [← hp1] at this; exact hne0 (congrArg Fin.val this).symm
            have h1b : u.symm ⟨1, by omega⟩ < u.symm b := by
              apply hnot_inv ⟨1, by omega⟩ b (Fin.lt_def.mpr (show 1 < b.val by omega))
              rw [mem_invSet_evenSpiralPerm]; rintro ⟨_, ⟨h0, _⟩ | ⟨_, h2⟩⟩
              · change (1 : ℕ) = 0 at h0; omega
              · change (1 : ℕ) % 2 = 0 at h2; omega
            rw [u.symm_apply_apply] at h1b
            have := Fin.lt_def.mp h1b; change (u.symm ⟨1, by omega⟩).val < 0 at this; omega
          subst hp1_eq
          have hu_eq : mkESPerm v j pos1 = u := by
            ext p; change (mkESFun v j pos1 p).val = (u p).val
            dsimp only [mkESFun]
            by_cases hp : p = pos1
            · rw [hp, insertFin_apply_same, hp1, u.apply_symm_apply]
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
              rw [insertFin_apply_succAbove]
              by_cases hq : q = j
              · rw [hq, insertFin_apply_same, hj, u.apply_symm_apply]
              · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hq
                rw [insertFin_apply_succAbove, hv_eq t]
          have hvj : (v.symm ⟨0, by omega⟩).val < j.val := by
            have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
              hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (0 : ℕ) < 2 by omega))
                (by rw [mem_invSet_evenSpiralPerm]; rintro ⟨_, ⟨_, h1⟩ | ⟨h1, _⟩⟩ <;> dsimp at h1 <;> omega)
            have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            have h := mkESPerm_symm_lift v j pos1 ⟨0, by omega⟩
            rw [h0lift, hu_eq] at h; rw [h, ← hj] at h02
            exact (succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mp (Fin.succAbove_lt_succAbove_iff.mp h02)
          have hvs : (v.symm ⟨0, by omega⟩).val = s := by
            have h0lift : liftESVal (k := k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [liftESVal_val])
            have h := mkESPerm_symm_lift v j pos1 ⟨0, by omega⟩
            rw [h0lift, hu_eq] at h
            have hval := congrArg Fin.val h; rw [hu0] at hval
            have hpos1_val : pos1.val = 0 := rfl
            rw [Fin.succAbove_of_castSucc_lt j (v.symm ⟨0, by omega⟩) (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; exact hvj)),
                Fin.succAbove_of_le_castSucc pos1 _ (Fin.le_def.mpr (by rw [Fin.val_castSucc, hpos1_val]; omega)),
                Fin.val_succ, Fin.val_castSucc] at hval
            omega
          have hv_low : v ∈ lowerInterval (evenSpiralPerm k) := by
            rw [mem_lowerInterval]; intro ⟨x, y⟩ hxy
            rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
            rw [← mem_invSet_evenSpiralPerm_liftESVal]
            apply hsub; rw [← hu_eq, mem_invSet_mk]
            refine ⟨liftESVal_strictMono.mpr h1, ?_⟩
            rw [mkESPerm_symm_lift, mkESPerm_symm_lift]
            exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h2)
          exact ⟨(v, j), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv_low, hvs⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩, hu_eq⟩
        · rintro ⟨v, j⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hv, hj⟩
          have hvs := (Finset.mem_filter.mp hv).2
          have hjgt := (Finset.mem_filter.mp hj).2
          dsimp only at hvs hjgt ⊢
          rw [length_mkESPerm v j pos1 (by omega) (Or.inr rfl)]
          have hp0 : pos1.val = 0 := rfl
          rw [hp0]; simp only [↓reduceIte]; congr 1; omega
    _ = ∑ j ∈ Js, (Polynomial.X : Polynomial ℤ) ^ j.val *
          ∑ v ∈ Vs, (Polynomial.X : Polynomial ℤ) ^ length v := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [pow_add, mul_comm]

/-- **Exact `r`-Slice Rank Generating Function of `evenSpiralPerm k`**:
for EVERY `k : ℕ` and EVERY `r ≤ k + 1`,
$$\sum_{\substack{u \in \Lambda_{\varepsilon_k} \\ (u^{-1}(0)).\mathrm{val} = r}} X^{\ell(u)}
  = \mathrm{evenSpiralTerm}\; k\; r.$$ -/
public theorem rankGenLower_evenSpiralPerm_posZero_eq (k : ℕ) :
    ∀ r ≤ k + 1,
      (∑ u ∈ (lowerInterval (evenSpiralPerm k)).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = r),
          (Polynomial.X : Polynomial ℤ) ^ length u) =
        evenSpiralTerm k r := by
  classical
  induction k with
  | zero =>
    intro r hr
    have hlow : lowerInterval (evenSpiralPerm 0) = Finset.univ := by
      ext u; simp only [Finset.mem_univ, iff_true, mem_lowerInterval]
      intro ⟨a, b⟩ hab
      have hlt := Fin.lt_def.mp (mem_invSet_mk.mp hab).1
      have ha := a.isLt; have hb := b.isLt
      rw [mem_invSet_evenSpiralPerm]
      exact ⟨Fin.lt_def.mpr hlt, Or.inl ⟨by omega, by omega⟩⟩
    rw [hlow]
    interval_cases r
    · -- `r = 0`: unique `u = 1`
      have hfilt : (Finset.univ : Finset (Perm (Fin 2))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = 0) =
          {(1 : Perm (Fin 2))} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h0
          have hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            have h0' : u.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
            calc u ⟨0, by omega⟩ = u (u.symm ⟨0, by omega⟩) := congrArg u h0'.symm
              _ = ⟨0, by omega⟩ := u.apply_symm_apply _
          ext i; have hi := i.isLt
          rcases Nat.eq_zero_or_pos i.val with h | h
          · have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this, hu0]; rfl
          · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hne : u i ≠ ⟨0, by omega⟩ := fun hc ↦ by
              have h1 := congrArg Fin.val (u.injective (hc.trans hu0.symm))
              rw [hi1] at h1; dsimp at h1; omega
            have := (u i).isLt; have : (u i).val ≠ 0 := fun hc ↦ hne (Fin.ext hc)
            rw [hi1]; change (u ⟨1, by omega⟩).val = 1; rw [← hi1]; omega
        · rintro rfl; rfl
      rw [hfilt, Finset.sum_singleton]
      simp [evenSpiralTerm, length_one]
    · -- `r = 1`: unique `u = evenSpiralPerm 0` (length 1)
      have hfilt : (Finset.univ : Finset (Perm (Fin 2))).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = 1) =
          {evenSpiralPerm 0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h1
          have hu1 : u ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
            have h1' : u.symm ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext h1
            calc u ⟨1, by omega⟩ = u (u.symm ⟨0, by omega⟩) := congrArg u h1'.symm
              _ = ⟨0, by omega⟩ := u.apply_symm_apply _
          ext i; have hi := i.isLt
          rcases Nat.eq_zero_or_pos i.val with h | h
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h
            have hne : u i ≠ ⟨0, by omega⟩ := fun hc ↦ by
              have h2 := congrArg Fin.val (u.injective (hc.trans hu1.symm))
              rw [hi0] at h2; dsimp at h2; omega
            have := (u i).isLt; have : (u i).val ≠ 0 := fun hc ↦ hne (Fin.ext hc)
            rw [hi0]; change (u ⟨0, by omega⟩).val = 1; rw [← hi0]; omega
          · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, hu1]; rfl
        · rintro rfl; rfl
      have hlen : length (evenSpiralPerm 0) = 1 := by
        have hinv : invSet (evenSpiralPerm 0) = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
          ext ⟨a, b⟩; rw [mem_invSet_evenSpiralPerm, Finset.mem_singleton]
          have ha := a.isLt; have hb := b.isLt
          constructor
          · rintro ⟨hab, _⟩; have := Fin.lt_def.mp hab
            have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Prod.ext ha0 hb1
          · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨Fin.lt_def.mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩
        show (invSet (evenSpiralPerm 0)).card = 1
        rw [hinv, Finset.card_singleton]
      rw [hfilt, Finset.sum_singleton, hlen]
      simp [evenSpiralTerm]
  | succ k ih =>
    intro r hr
    cases r with
    | zero =>
      rw [evenSpiral_step_zero k, ih 0 (Nat.zero_le _), evenSpiralTerm_succ_zero]
    | succ s =>
      have hs_le : s ≤ k + 1 := by omega
      rw [evenSpiral_step_succ k s hs_le, ih s hs_le]
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · simpa using (evenSpiralTerm_succ_one k).symm
      · exact (evenSpiralTerm_succ_succ hspos hs_le).symm

/-! ## Section 3: Orbit #2 Infinite Family `muPerm k` and Structural Non-Triviality -/

public def muFunVal (k i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i < k + 1 then 2 * i + 2
  else if i = k + 1 then 0
  else if i = k + 2 then 2 * k + 4
  else if i = k + 3 then 2
  else if i < 2 * k + 4 then 2 * (2 * k + 4 - i) + 3
  else 3

public def muInvVal (k v : ℕ) : ℕ :=
  if v = 0 then k + 1
  else if v = 1 then 0
  else if v = 2 then k + 3
  else if v = 3 then 2 * k + 4
  else if v = 2 * k + 4 then k + 2
  else if v % 2 = 0 then v / 2 - 1
  else 2 * k + 4 - (v - 3) / 2

/-- The infinite simple Orbit #2 family
`μ_k = (2, 5, 7, ..., 2k+3, 1, 2k+5, 3, 2k+4, 2k+2, ..., 6, 4) ∈ S_{2k+5}`.
At `k = 1`, `muPerm 1` is Orbit #2 (`2517364`, 0-based `(1, 4, 0, 6, 2, 5, 3)`). -/
public def muPerm (k : ℕ) : Perm (Fin (2 * k + 5)) where
  toFun i := ⟨muFunVal k i.val, by have := i.isLt; unfold muFunVal; split_ifs <;> omega⟩
  invFun v := ⟨muInvVal k v.val, by have := v.isLt; unfold muInvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt; ext; change muInvVal k (muFunVal k i.val) = i.val
    unfold muFunVal
    by_cases h0 : i.val = 0
    · simp [h0, muInvVal]
    · by_cases h1 : i.val < k + 1
      · simp only [h0, h1, ↓reduceIte, muInvVal]
        have : 2 * i.val + 2 ≠ 0 := by omega
        have : 2 * i.val + 2 ≠ 1 := by omega
        have : 2 * i.val + 2 ≠ 2 := by omega
        have : 2 * i.val + 2 ≠ 3 := by omega
        have : 2 * i.val + 2 ≠ 2 * k + 4 := by omega
        have : (2 * i.val + 2) % 2 = 0 := by omega
        simp only [*, ↓reduceIte]; omega
      · by_cases h2 : i.val = k + 1
        · simp [h2, muInvVal]
        · by_cases h3 : i.val = k + 2
          · simp only [h3, show k + 2 ≠ 0 by omega, show ¬ k + 2 < k + 1 by omega,
              show k + 2 ≠ k + 1 by omega, ↓reduceIte, muInvVal]
            have : 2 * k + 4 ≠ 0 := by omega
            have : 2 * k + 4 ≠ 1 := by omega
            have : 2 * k + 4 ≠ 2 := by omega
            have : 2 * k + 4 ≠ 3 := by omega
            simp [*]
          · by_cases h4 : i.val = k + 3
            · simp [h4, show ¬ k + 3 < k + 1 by omega, muInvVal]
            · by_cases h5 : i.val < 2 * k + 4
              · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, muInvVal]
                have : 2 * (2 * k + 4 - i.val) + 3 ≠ 0 := by omega
                have : 2 * (2 * k + 4 - i.val) + 3 ≠ 1 := by omega
                have : 2 * (2 * k + 4 - i.val) + 3 ≠ 2 := by omega
                have : 2 * (2 * k + 4 - i.val) + 3 ≠ 3 := by omega
                have : 2 * (2 * k + 4 - i.val) + 3 ≠ 2 * k + 4 := by omega
                have : ¬ (2 * (2 * k + 4 - i.val) + 3) % 2 = 0 := by omega
                simp only [*, ↓reduceIte]; omega
              · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, muInvVal]
                have h30 : (3 : ℕ) ≠ 0 := by omega
                have h31 : (3 : ℕ) ≠ 1 := by omega
                have h32 : (3 : ℕ) ≠ 2 := by omega
                simp only [h30, h31, h32, ↓reduceIte]; omega
  right_inv v := by
    have hv := v.isLt; ext; change muFunVal k (muInvVal k v.val) = v.val
    unfold muInvVal
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceIte, muFunVal]
      simp only [show k + 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte]
    · by_cases h1 : v.val = 1
      · simp [h1, muFunVal]
      · by_cases h2 : v.val = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, muFunVal]
          simp only [show k + 3 ≠ 0 by omega, show ¬ k + 3 < k + 1 by omega,
            show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega, ↓reduceIte]
        · by_cases h3 : v.val = 3
          · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, muFunVal]
            simp only [show 2 * k + 4 ≠ 0 by omega, show ¬ 2 * k + 4 < k + 1 by omega,
              show 2 * k + 4 ≠ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
              show 2 * k + 4 ≠ k + 3 by omega, lt_irrefl, ↓reduceIte]
          · by_cases h4 : v.val = 2 * k + 4
            · simp only [h4, show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
                show 2 * k + 4 ≠ 2 by omega, show 2 * k + 4 ≠ 3 by omega, ↓reduceIte, muFunVal]
              simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 < k + 1 by omega,
                show k + 2 ≠ k + 1 by omega, ↓reduceIte]
            · by_cases h5 : v.val % 2 = 0
              · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, muFunVal]
                have : v.val / 2 - 1 ≠ 0 := by omega
                have : v.val / 2 - 1 < k + 1 := by omega
                simp only [*, ↓reduceIte]; omega
              · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, muFunVal]
                have : 2 * k + 4 - (v.val - 3) / 2 ≠ 0 := by omega
                have : ¬ 2 * k + 4 - (v.val - 3) / 2 < k + 1 := by omega
                have : 2 * k + 4 - (v.val - 3) / 2 ≠ k + 1 := by omega
                have : 2 * k + 4 - (v.val - 3) / 2 ≠ k + 2 := by omega
                have : 2 * k + 4 - (v.val - 3) / 2 ≠ k + 3 := by omega
                have : 2 * k + 4 - (v.val - 3) / 2 < 2 * k + 4 := by omega
                simp only [*, ↓reduceIte]; omega

private lemma muPerm_apply_val (k : ℕ) (i : Fin (2 * k + 5)) :
    (muPerm k i).val = muFunVal k i.val := rfl

private lemma muPerm_symm_val (k : ℕ) (v : Fin (2 * k + 5)) :
    ((muPerm k).symm v).val = muInvVal k v.val := rfl

/-- Exact value embedding `{0, ..., 2k+1} ↪ {0, ..., 2k+4}` skipping `{0, 1, 3}`:
`0 ↦ 2` and `x ≥ 1 ↦ x + 3`. -/
private def liftMuVal {k : ℕ} (x : Fin (2 * k + 2)) : Fin (2 * k + 5) :=
  if x.val = 0 then ⟨2, by omega⟩ else ⟨x.val + 3, by have := x.isLt; omega⟩

private lemma liftMuVal_val {k : ℕ} (x : Fin (2 * k + 2)) :
    (liftMuVal x).val = if x.val = 0 then 2 else x.val + 3 := by
  unfold liftMuVal; split_ifs <;> rfl

private lemma liftMuVal_strictMono {k : ℕ} {x y : Fin (2 * k + 2)} :
    liftMuVal x < liftMuVal y ↔ x < y := by
  simp only [Fin.lt_def, liftMuVal_val]; split_ifs <;> omega

private lemma liftMuVal_injective {k : ℕ} : Function.Injective (@liftMuVal k) := by
  intro x y h; have hv := congrArg Fin.val h; simp only [liftMuVal_val] at hv
  apply Fin.ext; split_ifs at hv <;> omega

private lemma liftMuVal_ne_zero {k : ℕ} (x : Fin (2 * k + 2)) : liftMuVal x ≠ ⟨0, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftMuVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftMuVal_ne_one {k : ℕ} (x : Fin (2 * k + 2)) : liftMuVal x ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftMuVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftMuVal_ne_three {k : ℕ} (x : Fin (2 * k + 2)) : liftMuVal x ≠ ⟨3, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftMuVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma exists_liftMuVal_of_ne {k : ℕ} {v : Fin (2 * k + 5)}
    (h0 : v ≠ ⟨0, by omega⟩) (h1 : v ≠ ⟨1, by omega⟩) (h3 : v ≠ ⟨3, by omega⟩) :
    ∃ x : Fin (2 * k + 2), liftMuVal x = v := by
  have hv0 : v.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : v.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  have hv3 : v.val ≠ 3 := fun h ↦ h3 (Fin.ext h)
  have hvlt := v.isLt
  by_cases hv2 : v.val = 2
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftMuVal_val, hv2])⟩
  · exact ⟨⟨v.val - 3, by omega⟩, Fin.ext (by
      simp only [liftMuVal_val, show v.val - 3 ≠ 0 by omega, ↓reduceIte]; omega)⟩

public lemma mem_invSet_muPerm (k : ℕ) (a b : Fin (2 * k + 5)) :
    (a, b) ∈ invSet (muPerm k) ↔
      a < b ∧
        ((a.val = 0 ∧ (b.val = 1 ∨ (4 ≤ b.val ∧ b.val % 2 = 0 ∧ b.val < 2 * k + 4))) ∨
         (a.val = 2 ∧ 4 ≤ b.val ∧ b.val % 2 = 0) ∨
         a.val = 3 ∨
         (5 ≤ a.val ∧ a.val % 2 = 1)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab; have hplt := Fin.lt_def.mp hpos
    rw [muPerm_symm_val, muPerm_symm_val] at hplt
    unfold muInvVal at hplt
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte] at hplt
      by_cases hb1 : b.val = 1
      · left; exact ⟨ha0, Or.inl hb1⟩
      · by_cases hb2 : b.val = 2
        · simp only [hb2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hplt; omega
        · by_cases hb3 : b.val = 3
          · simp only [hb3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hplt; omega
          · by_cases hbm : b.val = 2 * k + 4
            · simp only [hbm, show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
                show 2 * k + 4 ≠ 2 by omega, show 2 * k + 4 ≠ 3 by omega, ↓reduceIte] at hplt; omega
            · by_cases hbe : b.val % 2 = 0
              · left; exact ⟨ha0, Or.inr ⟨by omega, hbe, by omega⟩⟩
              · simp only [show b.val ≠ 0 by omega, hb1, hb2, hb3, hbm, hbe, ↓reduceIte] at hplt; omega
    · by_cases ha1 : a.val = 1
      · simp only [ha1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hplt; omega
      · by_cases ha2 : a.val = 2
        · simp only [ha2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hplt
          by_cases hb3 : b.val = 3
          · simp only [hb3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hplt; omega
          · by_cases hbm : b.val = 2 * k + 4
            · right; left; exact ⟨ha2, by omega, by omega⟩
            · by_cases hbe : b.val % 2 = 0
              · right; left; exact ⟨ha2, by omega, hbe⟩
              · simp only [show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
                  hb3, hbm, hbe, ↓reduceIte] at hplt; omega
        · by_cases ha3 : a.val = 3
          · right; right; left; exact ha3
          · by_cases ham : a.val = 2 * k + 4
            · omega
            · by_cases hae : a.val % 2 = 0
              · simp only [ha0, ha1, ha2, ha3, ham, hae, ↓reduceIte] at hplt
                have hb0 : b.val ≠ 0 := by omega
                have hb1 : b.val ≠ 1 := by omega
                have hb2 : b.val ≠ 2 := by omega
                have hb3 : b.val ≠ 3 := by omega
                by_cases hbm : b.val = 2 * k + 4
                · simp only [hbm, show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
                    show 2 * k + 4 ≠ 2 by omega, show 2 * k + 4 ≠ 3 by omega, ↓reduceIte] at hplt; omega
                · by_cases hbe : b.val % 2 = 0
                  · simp only [hb0, hb1, hb2, hb3, hbm, hbe, ↓reduceIte] at hplt; omega
                  · simp only [hb0, hb1, hb2, hb3, hbm, hbe, ↓reduceIte] at hplt; omega
              · right; right; right; exact ⟨by omega, by omega⟩
  · rintro ⟨hab, hcond⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, muPerm_symm_val, muPerm_symm_val]
    unfold muInvVal
    rcases hcond with ⟨ha0, hb1 | ⟨hb4, hbe, hblt⟩⟩ | ⟨ha2, hb4, hbe⟩ | ha3 | ⟨ha5, hao⟩
    · simp only [ha0, hb1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; omega
    · simp only [ha0, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
        show b.val ≠ 3 by omega, show b.val ≠ 2 * k + 4 by omega, hbe, ↓reduceIte]; omega
    · simp only [ha2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show b.val ≠ 3 by omega, ↓reduceIte]
      by_cases hbm : b.val = 2 * k + 4
      · simp only [hbm, ↓reduceIte]; omega
      · simp only [hbm, hbe, ↓reduceIte]; omega
    · simp only [ha3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show b.val ≠ 3 by omega, ↓reduceIte]
      by_cases hbm : b.val = 2 * k + 4
      · simp only [hbm, ↓reduceIte]; omega
      · by_cases hbe : b.val % 2 = 0
        · simp only [hbm, hbe, ↓reduceIte]; omega
        · simp only [hbm, hbe, ↓reduceIte]; omega
    · simp only [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
        show a.val ≠ 3 by omega, show a.val ≠ 2 * k + 4 by omega, show ¬ a.val % 2 = 0 by omega,
        show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, show b.val ≠ 3 by omega, ↓reduceIte]
      by_cases hbm : b.val = 2 * k + 4
      · simp only [hbm, ↓reduceIte]; omega
      · by_cases hbe : b.val % 2 = 0
        · simp only [hbm, hbe, ↓reduceIte]; omega
        · simp only [hbm, hbe, ↓reduceIte]; omega

private lemma mem_invSet_muPerm_liftMuVal (k : ℕ) (x y : Fin (2 * k + 2)) :
    (liftMuVal x, liftMuVal y) ∈ invSet (muPerm k) ↔ (x, y) ∈ invSet (evenSpiralPerm k) := by
  rw [mem_invSet_muPerm, mem_invSet_evenSpiralPerm, liftMuVal_strictMono]
  simp only [liftMuVal_val]
  have hx := x.isLt; have hy := y.isLt
  constructor
  · rintro ⟨hxy, h⟩; refine ⟨hxy, ?_⟩; have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte] at h
      left; rcases h with ⟨h0, _⟩ | ⟨_, _, hye⟩ | h3 | ⟨h5, _⟩
      · omega
      · exact ⟨hx0, by omega⟩
      · omega
      · omega
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte] at h
      right; rcases h with ⟨h0, _⟩ | ⟨h2, _⟩ | h3 | ⟨_, hxo⟩
      · omega
      · omega
      · omega
      · exact ⟨by omega, by omega⟩
  · rintro ⟨hxy, h⟩; refine ⟨hxy, ?_⟩; have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      right; left; rcases h with ⟨_, hyo⟩ | ⟨h0, _⟩
      · exact ⟨trivial, by omega, by omega⟩
      · omega
    · have hy0 : y.val ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      right; right; right; rcases h with ⟨h0, _⟩ | ⟨_, hxe⟩
      · omega
      · exact ⟨by omega, by omega⟩

/-- `muPerm k` is **strictly simple** for every `k ≥ 1` (`n = 2k + 5 ≥ 7`). -/
public theorem isSimple_muPerm {k : ℕ} (hk : 1 ≤ k) : IsSimple (muPerm k) := by
  intro i j lo hij hj hlen hblock
  have hmem : ∀ (t : ℕ) (ht : t < 2 * k + 5),
      (i ≤ t ∧ t ≤ j) ↔
        (lo ≤ muFunVal k t ∧ muFunVal k t ≤ lo + (j - i)) := fun t ht ↦ hblock ⟨t, ht⟩
  -- Helper: check if `k + 1` (val `0`) is inside `[i, j]`
  by_cases h0_in : i ≤ k + 1 ∧ k + 1 ≤ j
  · have h0 := (hmem (k + 1) (by omega)).mp h0_in
    unfold muFunVal at h0; simp only [show k + 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte] at h0
    have hlo0 : lo = 0 := by omega
    subst hlo0
    -- Since `0 ∈ val([i, j])`, if `j ≥ k + 2`, then `2k + 4 ∈ val([i, j])`, forcing `j - i ≥ 2k + 4`, contradiction!
    by_cases hjk2 : k + 2 ≤ j
    · have hmax := (hmem (k + 2) (by omega)).mp ⟨by omega, hjk2⟩
      unfold muFunVal at hmax
      simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 < k + 1 by omega, show k + 2 ≠ k + 1 by omega, ↓reduceIte] at hmax
      omega
    · -- So `j = k + 1`, hence `i ≤ k`. Then `mu(k) = 2k + 2 ∈ val([i, j])`, forcing `j - i ≥ 2k + 2`!
      have hjk1 : j = k + 1 := by omega
      have hik : i ≤ k := by omega
      have hmk := (hmem k (by omega)).mp ⟨hik, by omega⟩
      unfold muFunVal at hmk
      simp only [show k ≠ 0 by omega, show k < k + 1 by omega, ↓reduceIte] at hmk
      omega
  · -- `k + 1 ∉ [i, j]`: either `j ≤ k` or `k + 2 ≤ i`!
    by_cases hjk : j ≤ k
    · -- `[i, j] ⊆ [0, k]` where values are `1, 4, 6, ..., 2k+2` (gaps ≥ 2 everywhere!)
      have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
      have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
      unfold muFunVal at hi_v hj_v
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte, show j ≠ 0 by omega, show j < k + 1 by omega] at hi_v hj_v
        omega
      · simp only [hi0, show i < k + 1 by omega, show j ≠ 0 by omega, show j < k + 1 by omega, ↓reduceIte] at hi_v hj_v
        omega
    · have hik2 : k + 2 ≤ i := by omega
      by_cases hi2 : i = k + 2
      · -- `i = k + 2`, `j ≥ k + 3`: contains BOTH `2k + 4` (at `k+2`) and `2` (at `k+3`)!
        have h1 := (hmem (k + 2) (by omega)).mp ⟨by omega, by omega⟩
        have h2 := (hmem (k + 3) (by omega)).mp ⟨by omega, by omega⟩
        unfold muFunVal at h1 h2
        simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 < k + 1 by omega, show k + 2 ≠ k + 1 by omega,
          show k + 3 ≠ 0 by omega, show ¬ k + 3 < k + 1 by omega, show k + 3 ≠ k + 1 by omega,
          show k + 3 ≠ k + 2 by omega, ↓reduceIte] at h1 h2
        omega
      · by_cases hi3 : i = k + 3
        · -- `i = k + 3`, `j ≥ k + 4`: contains `2` (at `k+3`) and `2k+3` (at `k+4`)!
          have h1 := (hmem (k + 3) (by omega)).mp ⟨by omega, by omega⟩
          have h2 := (hmem (k + 4) (by omega)).mp ⟨by omega, by omega⟩
          unfold muFunVal at h1 h2
          simp only [show k + 3 ≠ 0 by omega, show ¬ k + 3 < k + 1 by omega, show k + 3 ≠ k + 1 by omega,
            show k + 3 ≠ k + 2 by omega, show k + 4 ≠ 0 by omega, show ¬ k + 4 < k + 1 by omega,
            show k + 4 ≠ k + 1 by omega, show k + 4 ≠ k + 2 by omega, show k + 4 ≠ k + 3 by omega,
            show k + 4 < 2 * k + 4 by omega, ↓reduceIte] at h1 h2
          omega
        · -- `k + 4 ≤ i < j ≤ 2k + 4`: values are `2k+3, 2k+1, ..., 5, 3` (all odd, step `-2`!)
          have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
          have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
          unfold muFunVal at hi_v hj_v
          split_ifs at hi_v hj_v <;> omega

public theorem not_isSeparable_muPerm {k : ℕ} (hk : 1 ≤ k) : ¬ IsSeparable (muPerm k) := by
  intro hsep
  apply hsep.1
  -- Witness `2413` at indices `(0, 1, k+1, 2k+4)` with values `(1, 4, 0, 3)`!
  let f : Fin 4 → Fin (2 * k + 5) :=
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k + 1, by omega⟩, ⟨2 * k + 4, by omega⟩]
  have hf_mono : StrictMono f := by
    intro a b hab
    change (f a).val < (f b).val
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab ⊢ <;> simp at hab ⊢ <;> omega
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  have hv0 : (muPerm k (f 0)).val = 1 := rfl
  have hv1 : (muPerm k (f 1)).val = 4 := by
    rw [muPerm_apply_val]; simp [f, muFunVal, show (1 : ℕ) < k + 1 by omega]
  have hv2 : (muPerm k (f 2)).val = 0 := by
    rw [muPerm_apply_val]; simp [f, muFunVal]
  have hv3 : (muPerm k (f 3)).val = 3 := by
    rw [muPerm_apply_val]; dsimp [f]; unfold muFunVal
    simp only [show 2 * k + 4 ≠ 0 by omega, show ¬ 2 * k + 4 < k + 1 by omega,
      show 2 * k + 4 ≠ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
      show 2 * k + 4 ≠ k + 3 by omega, lt_irrefl, ↓reduceIte]
  change (muPerm k (f a)).val < (muPerm k (f b)).val ↔ (pattern2413 a).val < (pattern2413 b).val
  fin_cases a <;> fin_cases b <;>
    simp [hv0, hv1, hv2, hv3, pattern2413_apply]

public theorem not_involution_muPerm {k : ℕ} (hk : 1 ≤ k) : (muPerm k)⁻¹ ≠ muPerm k := by
  intro h
  have h1 := congrArg (fun f : Perm (Fin (2 * k + 5)) ↦ (f ⟨0, by omega⟩).val) h
  have hinv0 : ((muPerm k)⁻¹ ⟨0, by omega⟩).val = k + 1 := rfl
  have hval0 : (muPerm k ⟨0, by omega⟩).val = 1 := rfl
  rw [hinv0, hval0] at h1; omega

public theorem not_rcInvolution_muPerm {k : ℕ} (hk : 1 ≤ k) :
    (muPerm k)⁻¹ ≠ reversePerm * muPerm k * reversePerm := by
  intro h
  have h1 := congrArg (fun f : Perm (Fin (2 * k + 5)) ↦ (f ⟨1, by omega⟩).val) h
  change ((muPerm k).symm ⟨1, by omega⟩).val =
      (reversePerm (muPerm k (reversePerm ⟨1, by omega⟩))).val at h1
  rw [muPerm_symm_val] at h1
  have hrev1 : reversePerm (⟨1, by omega⟩ : Fin (2 * k + 5)) = ⟨2 * k + 3, by omega⟩ := by
    apply Fin.ext; simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev]; omega
  rw [hrev1] at h1
  have hmu : muPerm k ⟨2 * k + 3, by omega⟩ = ⟨5, by omega⟩ := by
    apply Fin.ext; rw [muPerm_apply_val]; dsimp only; unfold muFunVal
    simp only [show 2 * k + 3 ≠ 0 by omega, show ¬ 2 * k + 3 < k + 1 by omega,
      show 2 * k + 3 ≠ k + 1 by omega, show 2 * k + 3 ≠ k + 2 by omega,
      show 2 * k + 3 ≠ k + 3 by omega, show 2 * k + 3 < 2 * k + 4 by omega, ↓reduceIte]
    omega
  rw [hmu] at h1
  simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev, muInvVal, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
  omega

/-- Auxiliary proof of non-self-duality for `k ≥ 2` via `adjPosDescentCount ≠ adjValDescentCount`. -/
private lemma not_isSelfDualLowerInterval_muPerm_ge_two {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSelfDualLowerInterval (muPerm k) := by
  have hpos : adjPosDescentCount (muPerm k) = k - 1 := by
    rw [adjPosDescentCount_eq]
    have hmem_iff : ∀ i : Fin (2 * k + 5),
        (∃ hi : i.val + 2 < 2 * k + 5,
          muPerm k ⟨i.val + 1, by omega⟩ < muPerm k i ∧
          muPerm k ⟨i.val + 2, hi⟩ < muPerm k ⟨i.val + 1, by omega⟩) ↔
        (k + 4 ≤ i.val ∧ i.val ≤ 2 * k + 2) := by
      intro i
      have hilt := i.isLt
      constructor
      · rintro ⟨hi, h1, h2⟩
        have h1' := Fin.lt_def.mp h1
        have h2' := Fin.lt_def.mp h2
        rw [muPerm_apply_val, muPerm_apply_val] at h1' h2'
        dsimp only at h1' h2'
        by_contra hnot
        have hcase : i.val = 0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val = k ∨ i.val = k + 1 ∨ i.val = k + 2 ∨ i.val = k + 3 := by omega
        rcases hcase with h0 | ⟨h0, hlt⟩ | heq | heq | heq | heq
        · rw [h0] at h1'; unfold muFunVal at h1'
          simp only [↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 < k + 1 by omega] at h1'; omega
        · unfold muFunVal at h1'
          simp only [show i.val ≠ 0 by omega, show i.val < k + 1 by omega,
            show i.val + 1 ≠ 0 by omega, show i.val + 1 < k + 1 by omega, ↓reduceIte] at h1'; omega
        · unfold muFunVal at h2'
          simp only [heq, show k + 1 ≠ 0 by omega, lt_irrefl, show k + 2 ≠ 0 by omega,
            show ¬ k + 2 < k + 1 by omega, show k + 2 ≠ k + 1 by omega, ↓reduceIte] at h2'; omega
        · unfold muFunVal at h1'
          simp only [heq, show k + 1 ≠ 0 by omega, lt_irrefl, show k + 2 ≠ 0 by omega,
            show ¬ k + 2 < k + 1 by omega, show k + 2 ≠ k + 1 by omega, ↓reduceIte] at h1'; omega
        · unfold muFunVal at h2'
          simp only [heq, show k + 3 ≠ 0 by omega, show ¬ k + 3 < k + 1 by omega,
            show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
            show k + 4 ≠ 0 by omega, show ¬ k + 4 < k + 1 by omega,
            show k + 4 ≠ k + 1 by omega, show k + 4 ≠ k + 2 by omega,
            show k + 4 ≠ k + 3 by omega, show k + 4 < 2 * k + 4 by omega, ↓reduceIte] at h2'; omega
        · unfold muFunVal at h1'
          simp only [heq, show k + 3 ≠ 0 by omega, show ¬ k + 3 < k + 1 by omega,
            show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
            show k + 4 ≠ 0 by omega, show ¬ k + 4 < k + 1 by omega,
            show k + 4 ≠ k + 1 by omega, show k + 4 ≠ k + 2 by omega,
            show k + 4 ≠ k + 3 by omega, show k + 4 < 2 * k + 4 by omega, ↓reduceIte] at h1'; omega
      · rintro ⟨h1, h2⟩
        refine ⟨by omega, ?_, ?_⟩
        · rw [Fin.lt_def, muPerm_apply_val, muPerm_apply_val]; dsimp only; unfold muFunVal
          simp only [show i.val ≠ 0 by omega, show ¬ i.val < k + 1 by omega, show i.val ≠ k + 1 by omega,
            show i.val ≠ k + 2 by omega, show i.val ≠ k + 3 by omega, show i.val < 2 * k + 4 by omega,
            show i.val + 1 ≠ 0 by omega, show ¬ i.val + 1 < k + 1 by omega, show i.val + 1 ≠ k + 1 by omega,
            show i.val + 1 ≠ k + 2 by omega, show i.val + 1 ≠ k + 3 by omega, show i.val + 1 < 2 * k + 4 by omega,
            ↓reduceIte]; omega
        · rw [Fin.lt_def, muPerm_apply_val, muPerm_apply_val]; dsimp only; unfold muFunVal
          by_cases hlast : i.val + 2 = 2 * k + 4
          · simp only [show i.val + 1 ≠ 0 by omega, show ¬ i.val + 1 < k + 1 by omega,
              show i.val + 1 ≠ k + 1 by omega, show i.val + 1 ≠ k + 2 by omega,
              show i.val + 1 ≠ k + 3 by omega, show i.val + 1 < 2 * k + 4 by omega,
              hlast, show 2 * k + 4 ≠ 0 by omega, show ¬ 2 * k + 4 < k + 1 by omega,
              show 2 * k + 4 ≠ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
              show 2 * k + 4 ≠ k + 3 by omega, lt_irrefl, ↓reduceIte]; omega
          · simp only [show i.val + 1 ≠ 0 by omega, show ¬ i.val + 1 < k + 1 by omega,
              show i.val + 1 ≠ k + 1 by omega, show i.val + 1 ≠ k + 2 by omega,
              show i.val + 1 ≠ k + 3 by omega, show i.val + 1 < 2 * k + 4 by omega,
              show i.val + 2 ≠ 0 by omega, show ¬ i.val + 2 < k + 1 by omega,
              show i.val + 2 ≠ k + 1 by omega, show i.val + 2 ≠ k + 2 by omega,
              show i.val + 2 ≠ k + 3 by omega, show i.val + 2 < 2 * k + 4 by omega, ↓reduceIte]; omega
    calc _ = ((Finset.univ : Finset (Fin (2 * k + 5))).filter fun i ↦
                k + 4 ≤ i.val ∧ i.val ≤ 2 * k + 2).card := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
      _ = (Finset.range (k - 1)).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨k + 4 + a, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
              · intro a₁ _ a₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
              · intro i hi
                rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
                exact ⟨i.val - (k + 4), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      _ = k - 1 := Finset.card_range _
  have hval : adjValDescentCount (muPerm k) = 0 := by
    unfold adjValDescentCount adjValDescentSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rintro ⟨hv2, h1, h2⟩
    have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
    have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
    change ((muPerm k).symm ⟨v.val + 1, _⟩).val < ((muPerm k).symm v).val at h1'
    change ((muPerm k).symm ⟨v.val + 2, _⟩).val < ((muPerm k).symm ⟨v.val + 1, _⟩).val at h2'
    rw [muPerm_symm_val, muPerm_symm_val] at h1' h2'
    dsimp only at h1' h2'
    by_cases hv0 : v.val = 0
    · unfold muInvVal at h2'
      simp only [hv0, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h2'; omega
    · by_cases hv1 : v.val = 1
      · unfold muInvVal at h1'
        simp only [hv1, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h1'; omega
      · by_cases hv2' : v.val = 2
        · unfold muInvVal at h1'
          simp only [hv2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at h1'; omega
        · by_cases hv3 : v.val = 3
          · unfold muInvVal at h2'
            simp only [hv3, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
              show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, show (4 : ℕ) ≠ 2 * k + 4 by omega,
              show (4 : ℕ) % 2 = 0 by omega,
              show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
              show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 2 * k + 4 by omega,
              show ¬ (5 : ℕ) % 2 = 0 by omega, ↓reduceIte] at h2'; omega
          · by_cases hve : v.val % 2 = 0
            · unfold muInvVal at h1'
              simp only [show v.val ≠ 0 by omega, show v.val ≠ 1 by omega, show v.val ≠ 2 by omega,
                show v.val ≠ 3 by omega, show v.val ≠ 2 * k + 4 by omega, hve,
                show v.val + 1 ≠ 0 by omega, show v.val + 1 ≠ 1 by omega, show v.val + 1 ≠ 2 by omega,
                show v.val + 1 ≠ 3 by omega, show v.val + 1 ≠ 2 * k + 4 by omega,
                show ¬ (v.val + 1) % 2 = 0 by omega, ↓reduceIte] at h1'; omega
            · unfold muInvVal at h2'
              by_cases hvm : v.val + 1 = 2 * k + 4
              · omega
              · simp only [show v.val + 1 ≠ 0 by omega, show v.val + 1 ≠ 1 by omega, show v.val + 1 ≠ 2 by omega,
                  show v.val + 1 ≠ 3 by omega, hvm, show (v.val + 1) % 2 = 0 by omega,
                  show v.val + 2 ≠ 0 by omega, show v.val + 2 ≠ 1 by omega, show v.val + 2 ≠ 2 by omega,
                  show v.val + 2 ≠ 3 by omega, show v.val + 2 ≠ 2 * k + 4 by omega,
                  show ¬ (v.val + 2) % 2 = 0 by omega, ↓reduceIte] at h2'; omega
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  omega

/-- For EVERY `k ≥ 1`, `Lambda (muPerm k)` is **NOT self-dual**:
`k = 1` (`2517364 ∈ S_7`, Orbit #2) is separated by the rank-1 atom up-degree count at degree `4`
(`1 ≠ 0`), and `k ≥ 2` is separated by `adjPosDescentCount = k - 1 ≠ 0 = adjValDescentCount`. -/
public theorem not_isSelfDualLowerInterval_muPerm {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSelfDualLowerInterval (muPerm k) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · exact not_isSelfDualLowerInterval_of_valDescentUpDegCountB_ne 4 (by decide)
  · exact not_isSelfDualLowerInterval_muPerm_ge_two hk2

/-! ## Section 4: Exact Uniform 3-Element Peeling `{3, 1, 0}` & `rankGenLower_muPerm` -/

/-- **Main Exact Rank Generating Function Theorem for Orbit #2 Family `muPerm k`**:
for EVERY `k : ℕ`,
$$F(\Lambda_{\mu_k}, q) = [2k+3]_q \prod_{j=0}^{k} [2j+2]_q.$$ -/
public theorem rankGenLower_muPerm (k : ℕ) :
    rankGenLower (muPerm k) =
      qInt (2 * k + 3) * ∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1)) := by
  classical
  rw [← muSum_eq_prod_qInt k]
  let T : Finset (Perm (Fin (2 * k + 2)) × Fin (2 * k + 3) × Fin (2 * k + 5)) :=
    (lowerInterval (evenSpiralPerm k) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      (t.1.symm ⟨0, by omega⟩).val < t.2.1.val ∧
        t.2.2.val ≤ min (t.1.symm ⟨0, by omega⟩).val k + 1
  let pos1 : Fin (2 * k + 4) := ⟨0, by omega⟩
  let mkFun (t : Perm (Fin (2 * k + 2)) × Fin (2 * k + 3) × Fin (2 * k + 5)) :
      Fin (2 * k + 5) → Fin (2 * k + 5) :=
    insertFin t.2.2 ⟨0, by omega⟩
      (insertFin pos1 ⟨1, by omega⟩
        (insertFin t.2.1 ⟨3, by omega⟩ (fun p : Fin (2 * k + 2) ↦ liftMuVal (t.1 p))))
  have hmkFun_inj : ∀ t, Function.Injective (mkFun t) := by
    rintro ⟨v, j, i⟩ p₁ p₂ h
    dsimp only [mkFun] at h
    by_cases hp₁ : p₁ = i <;> by_cases hp₂ : p₂ = i
    · rw [hp₁, hp₂]
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [hp₁, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₂ : q₂ = pos1
      · rw [hq₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 0 = 1 at this; omega
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove] at h
        by_cases hr₂ : r₂ = j
        · rw [hr₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 0 = 3 at this; omega
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove] at h; exact absurd h.symm (liftMuVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      rw [hp₂, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₁ : q₁ = pos1
      · rw [hq₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 1 = 0 at this; omega
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [insertFin_apply_succAbove] at h
        by_cases hr₁ : r₁ = j
        · rw [hr₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 3 = 0 at this; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [insertFin_apply_succAbove] at h; exact absurd h (liftMuVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1
      by_cases hq₁ : q₁ = pos1 <;> by_cases hq₂ : q₂ = pos1
      · rw [hq₁, hq₂]
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [hq₁, insertFin_apply_same, insertFin_apply_succAbove] at h
        by_cases hr₂ : r₂ = j
        · rw [hr₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 1 = 3 at this; omega
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove] at h; exact absurd h.symm (liftMuVal_ne_one _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [hq₂, insertFin_apply_same, insertFin_apply_succAbove] at h
        by_cases hr₁ : r₁ = j
        · rw [hr₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 3 = 1 at this; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [insertFin_apply_succAbove] at h; exact absurd h (liftMuVal_ne_one _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
        congr 1
        by_cases hr₁ : r₁ = j <;> by_cases hr₂ : r₂ = j
        · rw [hr₁, hr₂]
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [hr₁, insertFin_apply_same, insertFin_apply_succAbove] at h
          exact absurd h.symm (liftMuVal_ne_three _)
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [hr₂, insertFin_apply_same, insertFin_apply_succAbove] at h
          exact absurd h (liftMuVal_ne_three _)
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
          congr 1; exact v.injective (liftMuVal_injective h)
  let mkPerm (t : Perm (Fin (2 * k + 2)) × Fin (2 * k + 3) × Fin (2 * k + 5)) : Perm (Fin (2 * k + 5)) :=
    Equiv.ofBijective (mkFun t) ((Finite.injective_iff_bijective).mp (hmkFun_inj t))
  have hsymm0 : ∀ v j i, (mkPerm (v, j, i)).symm ⟨0, by omega⟩ = i := by
    intro v j i; apply (mkPerm (v, j, i)).injective; rw [Equiv.apply_symm_apply]
    change ⟨0, by omega⟩ = mkFun (v, j, i) i; simp [mkFun, insertFin_apply_same]
  have hsymm1 : ∀ v j i, (mkPerm (v, j, i)).symm ⟨1, by omega⟩ = i.succAbove pos1 := by
    intro v j i; apply (mkPerm (v, j, i)).injective; rw [Equiv.apply_symm_apply]
    change ⟨1, by omega⟩ = mkFun (v, j, i) (i.succAbove pos1)
    simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
  have hsymm3 : ∀ v j i, (mkPerm (v, j, i)).symm ⟨3, by omega⟩ = i.succAbove (pos1.succAbove j) := by
    intro v j i; apply (mkPerm (v, j, i)).injective; rw [Equiv.apply_symm_apply]
    change ⟨3, by omega⟩ = mkFun (v, j, i) (i.succAbove (pos1.succAbove j))
    simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
  have hsymmLift : ∀ v j i x,
      (mkPerm (v, j, i)).symm (liftMuVal x) = i.succAbove (pos1.succAbove (j.succAbove (v.symm x))) := by
    intro v j i x; apply (mkPerm (v, j, i)).injective; rw [Equiv.apply_symm_apply]
    change liftMuVal x = mkFun (v, j, i) (i.succAbove (pos1.succAbove (j.succAbove (v.symm x))))
    simp [mkFun, insertFin_apply_succAbove]
  -- Length formula on `T`
  have hmkPerm_length : ∀ t ∈ T, length (mkPerm t) = length t.1 + (t.2.1.val - 1) + t.2.2.val := by
    rintro ⟨v, j, i⟩ ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hvj, _⟩
    dsimp only at hvj ⊢
    rw [← funcInv_perm (mkPerm (v, j, i))]
    change funcInv (insertFin i ⟨0, by omega⟩ (insertFin pos1 ⟨1, by omega⟩
      (insertFin j ⟨3, by omega⟩ (fun p : Fin (2 * k + 2) ↦ liftMuVal (v p))))) = _
    rw [funcInv_insertFin, funcInv_insertFin, funcInv_insertFin]
    have hA : funcInv (fun p : Fin (2 * k + 2) ↦ liftMuVal (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      congr 1; ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftMuVal_strictMono]
    have hB1 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
        p.val < j.val ∧ ⟨3, by omega⟩ < liftMuVal (v p)).card = j.val - 1 := by
      let Slt := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have h0mem : v.symm ⟨0, by omega⟩ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have heq_erase :
          ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
              p.val < j.val ∧ ⟨3, by omega⟩ < liftMuVal (v p)) =
          Slt.erase (v.symm ⟨0, by omega⟩) := by
        ext p; simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpj, hgt⟩; refine ⟨?_, hpj⟩
          intro hpeq; rw [hpeq, v.apply_symm_apply] at hgt
          have := Fin.lt_def.mp hgt; simp [liftMuVal_val] at this
        · rintro ⟨hpne, hpj⟩; refine ⟨hpj, ?_⟩
          have hvne : (v p).val ≠ 0 := fun h ↦ hpne (v.injective (by rw [v.apply_symm_apply]; exact Fin.ext h))
          rw [Fin.lt_def, liftMuVal_val]; simp only [hvne, ↓reduceIte]; omega
      rw [heq_erase, Finset.card_erase_of_mem h0mem, hSlt_card]
    have hB2 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
        j.val ≤ p.val ∧ liftMuVal (v p) < ⟨3, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hge, hlt⟩
      have hlt' := Fin.lt_def.mp hlt; simp only [liftMuVal_val] at hlt'
      have hv0 : (v p).val = 0 := by split_ifs at hlt' <;> omega
      have hpeq : p = v.symm ⟨0, by omega⟩ := v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hv0)
      rw [hpeq] at hge; omega
    have hC1 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        q.val < pos1.val ∧ ⟨1, by omega⟩ < insertFin j ⟨3, by omega⟩ (fun p ↦ liftMuVal (v p)) q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro q _ ⟨hq, _⟩; dsimp [pos1] at hq; omega
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        pos1.val ≤ q.val ∧ insertFin j ⟨3, by omega⟩ (fun p ↦ liftMuVal (v p)) q < ⟨1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro q _ ⟨_, hlt⟩
      by_cases hq : q = j
      · rw [hq, insertFin_apply_same] at hlt; have := Fin.lt_def.mp hlt; change 3 < 1 at this; omega
      · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [insertFin_apply_succAbove] at hlt
        have hlt' : (liftMuVal (v p)).val < 1 := hlt
        rw [liftMuVal_val] at hlt'; split_ifs at hlt' <;> omega
    have hD1 : ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦
        q.val < i.val ∧ ⟨0, by omega⟩ < insertFin pos1 ⟨1, by omega⟩
          (insertFin j ⟨3, by omega⟩ (fun p ↦ liftMuVal (v p))) q).card = i.val := by
      have hall : ∀ q : Fin (2 * k + 4), ⟨0, by omega⟩ < insertFin pos1 ⟨1, by omega⟩
          (insertFin j ⟨3, by omega⟩ (fun p ↦ liftMuVal (v p))) q := by
        intro q
        by_cases hq : q = pos1
        · rw [hq, insertFin_apply_same]; exact Fin.lt_def.mpr (show (0 : ℕ) < 1 by omega)
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
          rw [insertFin_apply_succAbove]
          by_cases hr : r = j
          · rw [hr, insertFin_apply_same]; exact Fin.lt_def.mpr (show (0 : ℕ) < 3 by omega)
          · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
            rw [insertFin_apply_succAbove]
            exact Fin.lt_def.mpr (by rw [liftMuVal_val]; split_ifs <;> dsimp <;> omega)
      calc _ = (Finset.range i.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hall _⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = i.val := Finset.card_range _
    have hD2 : ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦
        i.val ≤ q.val ∧ insertFin pos1 ⟨1, by omega⟩
          (insertFin j ⟨3, by omega⟩ (fun p ↦ liftMuVal (v p))) q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h; exact absurd (Fin.lt_def.mp h.2) (by dsimp; omega)
    rw [hA, hB1, hB2, hC1, hC2, hD1, hD2]; omega
  -- Biject `T` onto `lowerInterval (muPerm k)` via `mkPerm`!
  have hbij_sum :
      rankGenLower (muPerm k) =
        ∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val) := by
    rw [rankGenLower]; symm
    refine Finset.sum_bij (fun t _ ↦ mkPerm t) ?_ ?_ ?_ ?_
    · -- Maps `T` into `lowerInterval (muPerm k)`
      rintro ⟨v, j, i⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hvj, hi_le⟩
      dsimp only at hvj hi_le
      have hv_low : v ∈ lowerInterval (evenSpiralPerm k) := (Finset.mem_product.mp ht_mem).1
      have hv_sub := mem_lowerInterval.mp hv_low
      have hmax_ge : k ≤ (v.symm ⟨2 * k + 1, by omega⟩).val :=
        posMax_ge_of_mem_lowerInterval_evenSpiralPerm hv_low
      rw [mem_lowerInterval]
      intro ⟨a, b⟩ hab
      rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hltv := Fin.lt_def.mp hlt
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hsymm0] at hpos
        by_cases hb1 : b.val = 1
        · rw [mem_invSet_muPerm]; exact ⟨hlt, Or.inl ⟨ha0, Or.inl hb1⟩⟩
        · by_cases hb3 : b.val = 3
          · exfalso
            rw [show b = ⟨3, by omega⟩ from Fin.ext hb3, hsymm3] at hpos
            have hlt' : (pos1.succAbove j).val < i.val := (succAbove_lt_iff i (pos1.succAbove j)).mp hpos
            rw [Fin.succAbove_of_le_castSucc pos1 j (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hlt'
            dsimp at hlt'; omega
          · obtain ⟨y, hy⟩ := exists_liftMuVal_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h ↦ hb1 (congrArg Fin.val h)) (fun h ↦ hb3 (congrArg Fin.val h))
            rw [← hy, hsymmLift] at hpos
            have hlt_q : (pos1.succAbove (j.succAbove (v.symm y))).val < i.val :=
              (succAbove_lt_iff i _).mp hpos
            rw [Fin.succAbove_of_le_castSucc pos1 _ (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hlt_q
            change (j.succAbove (v.symm y)).val + 1 < i.val at hlt_q
            have hvy_lt_r : (v.symm y).val < (v.symm ⟨0, by omega⟩).val := by
              have hvy_lt_j : (v.symm y).val < j.val := by
                by_contra hge
                have hle : j.val ≤ (v.symm y).val := by omega
                rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_def.mpr hle)] at hlt_q
                change (v.symm y).val + 1 + 1 < i.val at hlt_q; omega
              rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr hvy_lt_j)] at hlt_q
              change (v.symm y).val + 1 < i.val at hlt_q; omega
            -- Since `v.symm y < v.symm 0`, `(0, y) ∈ invSet v ⊆ invSet (evenSpiralPerm k)`, so `y` is ODD!
            have hy_ne0 : y.val ≠ 0 := fun h0 ↦ by
              have : y = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at hvy_lt_r; omega
            have h0y : (⟨0, by omega⟩, y) ∈ invSet (evenSpiralPerm k) :=
              hv_sub (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr hvy_lt_r⟩)
            rcases (mem_invSet_evenSpiralPerm k _ _).mp h0y with ⟨_, ⟨_, hy_odd⟩ | ⟨h0', _⟩⟩
            · -- And `y ≠ 2*k + 1` since `v.symm y < i - 1 ≤ k ≤ v.symm (2*k+1)`!
              have hy_ne_max : y.val ≠ 2 * k + 1 := by
                intro hmax
                have hy_eq : y = ⟨2 * k + 1, by omega⟩ := Fin.ext hmax
                have hvy_lt_j : (v.symm y).val < j.val := by
                  by_contra hge
                  have hle : j.val ≤ (v.symm y).val := by omega
                  rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_def.mpr hle)] at hlt_q
                  change (v.symm y).val + 1 + 1 < i.val at hlt_q; omega
                rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr hvy_lt_j)] at hlt_q
                change (v.symm y).val + 1 < i.val at hlt_q; rw [hy_eq] at hlt_q; omega
              rw [mem_invSet_muPerm]
              have hbv := congrArg Fin.val hy; simp only [liftMuVal_val, hy_ne0, ↓reduceIte] at hbv
              refine ⟨hlt, Or.inl ⟨ha0, Or.inr ⟨by omega, by omega, by omega⟩⟩⟩
            · exfalso; change (0 : ℕ) < 0 at h0'; omega
      · by_cases ha1 : a.val = 1
        · exfalso
          have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [ha_eq, hsymm1] at hpos
          have hb_ne0 : b.val ≠ 0 := by omega
          have hb_ne1 : b.val ≠ 1 := by omega
          -- Every value `b ≥ 2` is at `i.succAbove (pos1.succAbove _)`, which is ALWAYS `> i.succAbove pos1`!
          have hb_gt : i.succAbove pos1 < (mkPerm (v, j, i)).symm b := by
            by_cases hb3 : b.val = 3
            · rw [show b = ⟨3, by omega⟩ from Fin.ext hb3, hsymm3]
              exact Fin.succAbove_lt_succAbove_iff.mpr ((lt_succAbove_iff pos1 j).mpr (by dsimp [pos1]; omega))
            · obtain ⟨y, hy⟩ := exists_liftMuVal_of_ne (fun h ↦ hb_ne0 (congrArg Fin.val h))
                (fun h ↦ hb_ne1 (congrArg Fin.val h)) (fun h ↦ hb3 (congrArg Fin.val h))
              rw [← hy, hsymmLift]
              exact Fin.succAbove_lt_succAbove_iff.mpr ((lt_succAbove_iff pos1 _).mpr (by dsimp [pos1]; omega))
          exact lt_asymm hpos hb_gt
        · by_cases ha3 : a.val = 3
          · rw [mem_invSet_muPerm]; exact ⟨hlt, Or.inr (Or.inr (Or.inl ha3))⟩
          · obtain ⟨x, hx⟩ := exists_liftMuVal_of_ne (fun h ↦ ha0 (congrArg Fin.val h))
              (fun h ↦ ha1 (congrArg Fin.val h)) (fun h ↦ ha3 (congrArg Fin.val h))
            by_cases hb3 : b.val = 3
            · exfalso
              have ha2 : a.val = 2 := by omega
              have hx0 : x = ⟨0, by omega⟩ := by
                have := congrArg Fin.val hx; rw [liftMuVal_val, ha2] at this
                apply Fin.ext; split_ifs at this <;> omega
              rw [← hx, hx0, show b = ⟨3, by omega⟩ from Fin.ext hb3, hsymmLift, hsymm3] at hpos
              have hlt' : j < j.succAbove (v.symm ⟨0, by omega⟩) :=
                Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
              exact lt_asymm hlt' ((succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mpr hvj)
            · obtain ⟨y, hy⟩ := exists_liftMuVal_of_ne (fun h ↦ by have := congrArg Fin.val h; change b.val = 0 at this; omega)
                (fun h ↦ by have := congrArg Fin.val h; change b.val = 1 at this; omega) (fun h ↦ hb3 (congrArg Fin.val h))
              rw [← hx, ← hy, mem_invSet_muPerm_liftMuVal]
              apply hv_sub; rw [mem_invSet_mk]
              refine ⟨liftMuVal_strictMono.mp (by rw [hx, hy]; exact hlt), ?_⟩
              rw [← hx, ← hy, hsymmLift, hsymmLift] at hpos
              exact Fin.succAbove_lt_succAbove_iff.mp
                (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos))
    · -- Injective
      rintro ⟨v₁, j₁, i₁⟩ _ ⟨v₂, j₂, i₂⟩ _ heq
      have hi : i₁ = i₂ := by rw [← hsymm0 v₁ j₁ i₁, ← hsymm0 v₂ j₂ i₂, heq]
      subst hi
      have hj : j₁ = j₂ := Fin.succAbove_right_injective (p := pos1)
        (Fin.succAbove_right_injective (p := i₁) (by rw [← hsymm3 v₁ j₁ i₁, ← hsymm3 v₂ j₂ i₁, heq]))
      subst hj
      have hv : v₁ = v₂ := by
        apply Equiv.Perm.ext; intro p; apply liftMuVal_injective
        have h := congrArg (fun u : Perm (Fin (2 * k + 5)) ↦ u (i₁.succAbove (pos1.succAbove (j₁.succAbove p)))) heq
        change mkFun (v₁, j₁, i₁) _ = mkFun (v₂, j₁, i₁) _ at h
        simpa [mkFun, insertFin_apply_succAbove] using h
      exact Prod.ext hv rfl
    · -- Surjective
      intro u hu
      have hsub := mem_lowerInterval.mp hu
      have hnot_inv : ∀ a b : Fin (2 * k + 5), a < b → (a, b) ∉ invSet (muPerm k) → u.symm a < u.symm b := by
        intro a b hab hnot
        have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
        rw [mem_invSet_mk] at hnot_u
        exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩) (u.symm.injective.ne (ne_of_lt hab))
      let i := u.symm ⟨0, by omega⟩
      have h1ne : u.symm ⟨1, by omega⟩ ≠ i := fun h ↦ by
        have := congrArg Fin.val (u.symm.injective h); change 1 = 0 at this; omega
      obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq h1ne
      -- Forced `q1 = pos1 = 0` because `u.symm 1 < u.symm b` for ALL `b ≥ 2`!
      have hq1_eq : q1 = pos1 := by
        apply Fin.ext; dsimp [pos1]
        by_contra hne0
        let b := u (i.succAbove pos1)
        have hb_ne0 : b.val ≠ 0 := fun h ↦
          Fin.succAbove_ne i pos1 (u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm))
        have hb_ne1 : b.val ≠ 1 := fun h ↦ by
          have : i.succAbove pos1 = u.symm ⟨1, by omega⟩ :=
            u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm)
          rw [← hq1] at this; exact hne0 (congrArg Fin.val (Fin.succAbove_right_injective this)).symm
        have h1b : u.symm ⟨1, by omega⟩ < u.symm b := by
          apply hnot_inv ⟨1, by omega⟩ b (Fin.lt_def.mpr (show 1 < b.val by omega))
          rw [mem_invSet_muPerm]; rintro ⟨_, h⟩
          rcases h with ⟨h0, _⟩ | ⟨h2, _⟩ | h3 | ⟨h5, _⟩
          · change (1 : ℕ) = 0 at h0; omega
          · change (1 : ℕ) = 2 at h2; omega
          · change (1 : ℕ) = 3 at h3; omega
          · change (5 : ℕ) ≤ 1 at h5; omega
        rw [u.symm_apply_apply, ← hq1] at h1b
        have := Fin.lt_def.mp (Fin.succAbove_lt_succAbove_iff.mp h1b); dsimp [pos1] at this; omega
      subst hq1_eq
      have h3ne0 : u.symm ⟨3, by omega⟩ ≠ i := fun h ↦ by
        have := congrArg Fin.val (u.symm.injective h); change 3 = 0 at this; omega
      obtain ⟨q3, hq3⟩ := Fin.exists_succAbove_eq h3ne0
      have h3ne1 : q3 ≠ pos1 := fun h ↦ by
        have h31 : u.symm ⟨3, by omega⟩ = u.symm ⟨1, by omega⟩ := by rw [← hq3, h, hq1]
        have hv := congrArg Fin.val (u.symm.injective h31); change 3 = 1 at hv; omega
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h3ne1
      have hj_full : i.succAbove (pos1.succAbove j) = u.symm ⟨3, by omega⟩ := by rw [hj, hq3]
      have hval_ex : ∀ p : Fin (2 * k + 2), ∃ x : Fin (2 * k + 2),
          liftMuVal x = u (i.succAbove (pos1.succAbove (j.succAbove p))) := by
        intro p; apply exists_liftMuVal_of_ne
        · intro h0
          exact Fin.succAbove_ne i _ (u.injective (h0.trans (u.apply_symm_apply ⟨0, by omega⟩).symm))
        · intro h1
          have h1' : u (i.succAbove (pos1.succAbove (j.succAbove p))) = u (i.succAbove pos1) := by
            rw [h1, hq1, u.apply_symm_apply]
          exact Fin.succAbove_ne pos1 _ (Fin.succAbove_right_injective (u.injective h1'))
        · intro h3
          have h3' : u (i.succAbove (pos1.succAbove (j.succAbove p))) = u (i.succAbove (pos1.succAbove j)) := by
            rw [h3, hj_full, u.apply_symm_apply]
          exact Fin.succAbove_ne j p (Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective h3')))
      let f : Fin (2 * k + 2) → Fin (2 * k + 2) := fun p ↦ Classical.choose (hval_ex p)
      have hf : ∀ p, liftMuVal (f p) = u (i.succAbove (pos1.succAbove (j.succAbove p))) :=
        fun p ↦ Classical.choose_spec (hval_ex p)
      have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
        have := congrArg liftMuVal h; rw [hf, hf] at this
        exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective this)))
      let v : Perm (Fin (2 * k + 2)) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
      have hu_eq : mkPerm (v, j, i) = u := by
        ext p; change (mkFun (v, j, i) p).val = (u p).val
        dsimp only [mkFun]
        by_cases hp : p = i
        · rw [hp, insertFin_apply_same, u.apply_symm_apply]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
          rw [insertFin_apply_succAbove]
          by_cases hq : q = pos1
          · rw [hq, insertFin_apply_same, hq1, u.apply_symm_apply]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
            rw [insertFin_apply_succAbove]
            by_cases hr : r = j
            · rw [hr, insertFin_apply_same, hj_full, u.apply_symm_apply]
            · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
              rw [insertFin_apply_succAbove]; exact congrArg Fin.val (hf s)
      have hv_low : v ∈ lowerInterval (evenSpiralPerm k) := by
        rw [mem_lowerInterval]; intro ⟨x, y⟩ hxy
        rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
        rw [← mem_invSet_muPerm_liftMuVal]
        apply hsub; rw [← hu_eq, mem_invSet_mk]
        refine ⟨liftMuVal_strictMono.mpr h1, ?_⟩
        rw [hsymmLift, hsymmLift]
        exact Fin.succAbove_lt_succAbove_iff.mpr
          (Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h2))
      have hvj : (v.symm ⟨0, by omega⟩).val < j.val := by
        have h23 : u.symm ⟨2, by omega⟩ < u.symm ⟨3, by omega⟩ :=
          hnot_inv ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.lt_def.mpr (show (2 : ℕ) < 3 by omega))
            (by rw [mem_invSet_muPerm]; rintro ⟨_, h⟩
                rcases h with ⟨h0, _⟩ | ⟨_, h4, _⟩ | h3 | ⟨h5, _⟩ <;> dsimp at * <;> omega)
        have h2lift : liftMuVal (k := k) ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [liftMuVal_val])
        have h := hsymmLift v j i ⟨0, by omega⟩
        rw [h2lift, hu_eq] at h; rw [h, ← hj_full] at h23
        exact (succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mp
          (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp h23))
      have hi_le_r : i.val ≤ (v.symm ⟨0, by omega⟩).val + 1 := by
        have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
          hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (0 : ℕ) < 2 by omega))
            (by rw [mem_invSet_muPerm]; rintro ⟨_, h⟩
                rcases h with ⟨_, h1 | ⟨h4, _⟩⟩ | ⟨h2, _⟩ | h3 | ⟨h5, _⟩ <;> dsimp at * <;> omega)
        have h2lift : liftMuVal (k := k) ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [liftMuVal_val])
        have h := hsymmLift v j i ⟨0, by omega⟩
        rw [h2lift, hu_eq] at h; rw [h] at h02
        have hle := (lt_succAbove_iff i _).mp h02
        rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr hvj),
            Fin.succAbove_of_le_castSucc pos1 _ (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hle
        dsimp at hle; exact hle
      have hi_le_k : i.val ≤ k + 1 := by
        by_cases hr_le : (v.symm ⟨0, by omega⟩).val ≤ k
        · omega
        · -- `v.symm 0 = k + 1`: then ALL `k + 1` odd values precede `0` in `v`, so `v.symm (2k+1) = k`,
          -- and `(0, 2k+4) ∉ invSet (muPerm k)` gives `i ≤ (v.symm (2k+1)).val + 1 = k + 1`!
          have hr_eq : (v.symm ⟨0, by omega⟩).val = k + 1 := by
            have := posZero_le_of_mem_lowerInterval_evenSpiralPerm hv_low; omega
          have hmax_lt : (v.symm ⟨2 * k + 1, by omega⟩).val < k + 1 := by
            have h0max : (⟨0, by omega⟩, ⟨2 * k + 1, by omega⟩) ∈ invSet (evenSpiralPerm k) :=
              (mem_invSet_evenSpiralPerm k _ _).mpr ⟨Fin.lt_def.mpr (by dsimp; omega), Or.inl ⟨rfl, by dsimp; omega⟩⟩
            -- Wait: if `v.symm (2k+1) > k+1`, since `v.symm 0 = k+1`, there are `k+1` positions `< k+1` ALL carrying
            -- odd values (only `k+1` odd values exist in `Fin (2k+2)`!), so `2k+1` MUST be among those `k+1` positions!
            by_contra hge
            let P := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p < v.symm ⟨0, by omega⟩
            have hP_card : P.card = k + 1 := by
              calc P.card = (Finset.range (v.symm ⟨0, by omega⟩).val).card := by
                    symm
                    refine Finset.card_bij
                      (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := (v.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
                    · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
                    · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
                    · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
                _ = k + 1 := by rw [Finset.card_range, hr_eq]
            have hP_le : P.card ≤ (Finset.range k).card := by
              refine Finset.card_le_card_of_injOn (fun p ↦ (v p).val / 2) ?_ ?_
              · intro p hp
                have hplt := (Finset.mem_filter.mp hp).2
                have hne0 : (v p).val ≠ 0 := fun h0 ↦
                  ne_of_lt hplt (v.injective ((Fin.ext h0).trans (v.apply_symm_apply _).symm))
                have hinv : (⟨0, by omega⟩, v p) ∈ invSet (evenSpiralPerm k) :=
                  (mem_lowerInterval.mp hv_low)
                    (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (show 0 < (v p).val by omega), by rwa [v.symm_apply_apply]⟩)
                have hodd : (v p).val % 2 = 1 := by
                  rcases (mem_invSet_evenSpiralPerm k _ _).mp hinv with ⟨_, ⟨_, h1⟩ | ⟨h1, _⟩⟩
                  · exact h1
                  · exfalso; change (0 : ℕ) < 0 at h1; omega
                have hne_max : (v p).val ≠ 2 * k + 1 := fun hm ↦ by
                  have hpeq : p = v.symm ⟨2 * k + 1, by omega⟩ :=
                    v.injective ((Fin.ext hm).trans (v.apply_symm_apply _).symm)
                  have hltv := Fin.lt_def.mp hplt; rw [hpeq] at hltv; omega
                have := (v p).isLt
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show (v p).val / 2 < k by omega))
              · intro p₁ hp₁ p₂ hp₂ heq
                have hodd : ∀ p ∈ P, (v p).val % 2 = 1 := by
                  intro p hp
                  have hplt := (Finset.mem_filter.mp hp).2
                  have hne0 : (v p).val ≠ 0 := fun h0 ↦
                    ne_of_lt hplt (v.injective ((Fin.ext h0).trans (v.apply_symm_apply _).symm))
                  have hinv : (⟨0, by omega⟩, v p) ∈ invSet (evenSpiralPerm k) :=
                    (mem_lowerInterval.mp hv_low)
                      (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (show 0 < (v p).val by omega), by rwa [v.symm_apply_apply]⟩)
                  rcases (mem_invSet_evenSpiralPerm k _ _).mp hinv with ⟨_, ⟨_, h1⟩ | ⟨h1, _⟩⟩
                  · exact h1
                  · exfalso; change (0 : ℕ) < 0 at h1; omega
                have := hodd p₁ hp₁; have := hodd p₂ hp₂
                change (v p₁).val / 2 = (v p₂).val / 2 at heq
                exact v.injective (Fin.ext (by omega))
            rw [hP_card, Finset.card_range] at hP_le; omega
          have h0max_mu : u.symm ⟨0, by omega⟩ < u.symm ⟨2 * k + 4, by omega⟩ :=
            hnot_inv ⟨0, by omega⟩ ⟨2 * k + 4, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
              (by rw [mem_invSet_muPerm]; rintro ⟨_, h⟩
                  rcases h with ⟨_, h1 | ⟨_, _, hlt'⟩⟩ | ⟨h2, _⟩ | h3 | ⟨h5, _⟩ <;> dsimp at * <;> omega)
          have hmlift : liftMuVal (k := k) ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 4, by omega⟩ :=
            Fin.ext (by simp [liftMuVal_val])
          have h := hsymmLift v j i ⟨2 * k + 1, by omega⟩
          rw [hmlift, hu_eq] at h; rw [h] at h0max_mu
          have hle := (lt_succAbove_iff i _).mp h0max_mu
          have hmax_lt_j : (v.symm ⟨2 * k + 1, by omega⟩).val < j.val := by omega
          rw [Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr hmax_lt_j),
              Fin.succAbove_of_le_castSucc pos1 _ (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hle
          dsimp at hle; omega
      exact ⟨(v, j, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
         hvj, by dsimp only; omega⟩, hu_eq⟩
    · intro t ht; rw [hmkPerm_length t ht]
  rw [hbij_sum]
  -- Evaluate the sum over `T` fiberwise by `v ∈ lowerInterval (evenSpiralPerm k)` and `r = (v.symm 0).val`!
  have hT_sum :
      (∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
      ∑ v ∈ lowerInterval (evenSpiralPerm k),
        (Polynomial.X : Polynomial ℤ) ^ length v *
          (Polynomial.X : Polynomial ℤ) ^ (v.symm ⟨0, by omega⟩).val *
          qInt (min (v.symm ⟨0, by omega⟩).val k + 2) *
          qInt (2 * k + 2 - (v.symm ⟨0, by omega⟩).val) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := lowerInterval (evenSpiralPerm k))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hr_le := posZero_le_of_mem_lowerInterval_evenSpiralPerm hv
      let Jv := (Finset.univ : Finset (Fin (2 * k + 3))).filter fun j ↦ (v.symm ⟨0, by omega⟩).val < j.val
      let Iv := (Finset.univ : Finset (Fin (2 * k + 5))).filter fun i ↦ i.val ≤ min (v.symm ⟨0, by omega⟩).val k + 1
      have hfib :
          (∑ t ∈ T.filter (fun t ↦ t.1 = v),
              (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
          ∑ p ∈ Jv ×ˢ Iv, (Polynomial.X : Polynomial ℤ) ^ (length v + (p.1.val - 1) + p.2.val) := by
        refine Finset.sum_nbij' (fun t ↦ (t.2.1, t.2.2)) (fun p ↦ (v, p.1, p.2)) ?_ ?_ ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
          rcases Finset.mem_filter.mp htT with ⟨_, h1, h2⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        · rintro ⟨j, i⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hj, hi⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
             (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi).2⟩, rfl⟩
        · rintro ⟨t1, t21, t22⟩ ht; rcases Finset.mem_filter.mp ht with ⟨_, h1⟩; dsimp at h1; rw [h1]
        · intro _ _; rfl
        · rintro ⟨t1, t21, t22⟩ ht; rcases Finset.mem_filter.mp ht with ⟨_, h1⟩; dsimp at h1; rw [h1]
      have hJv : ∑ j ∈ Jv, (Polynomial.X : Polynomial ℤ) ^ (j.val - 1) =
          Polynomial.X ^ (v.symm ⟨0, by omega⟩).val * qInt (2 * k + 2 - (v.symm ⟨0, by omega⟩).val) := by
        rw [qInt, Finset.mul_sum]
        refine Finset.sum_nbij' (fun j ↦ j.val - 1 - (v.symm ⟨0, by omega⟩).val)
          (fun a ↦ ⟨min ((v.symm ⟨0, by omega⟩).val + 1 + a) (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_range.mpr (by omega)
        · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Fin.ext (by dsimp only; omega)
        · intro a ha; rw [Finset.mem_range] at ha; dsimp only; omega
        · intro j hj; have := (Finset.mem_filter.mp hj).2; rw [← pow_add]; congr 1; omega
      have hIv : ∑ i ∈ Iv, (Polynomial.X : Polynomial ℤ) ^ i.val =
          qInt (min (v.symm ⟨0, by omega⟩).val k + 2) := by
        rw [qInt]
        refine Finset.sum_nbij' (fun i ↦ i.val) (fun a ↦ ⟨min a (2 * k + 4), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
        · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro i _; exact Fin.ext (by dsimp only; have := i.isLt; omega)
        · intro a ha; rw [Finset.mem_range] at ha; dsimp only; omega
        · intro _ _; rfl
      rw [hfib, Finset.sum_product]
      calc ∑ j ∈ Jv, ∑ i ∈ Iv, (Polynomial.X : Polynomial ℤ) ^ (length v + (j.val - 1) + i.val)
          = (Polynomial.X : Polynomial ℤ) ^ length v *
              (∑ j ∈ Jv, (Polynomial.X : Polynomial ℤ) ^ (j.val - 1)) *
              (∑ i ∈ Iv, (Polynomial.X : Polynomial ℤ) ^ i.val) := by
            rw [Finset.mul_sum (s := Jv), Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_add]
        _ = _ := by rw [hJv, hIv]; ring
    · intro t ht; exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  rw [hT_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Perm (Fin (2 * k + 2)) ↦ (v.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 2))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← rankGenLower_evenSpiralPerm_posZero_eq k r (by omega), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  · intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_evenSpiralPerm hv))

/-! ## Section 5: Positive Membership (`26(b)`, `26(c)`, `26(a)`, Unimodality) & Flagship Theorem -/

/-- `muPerm k` divides `[2k + 5]!_q` (**Problem 26(b)**) for EVERY `k : ℕ`. -/
public theorem dividesQFact_muPerm (k : ℕ) : DividesQFact (muPerm k) := by
  rw [DividesQFact, rankGenLower_muPerm]
  have hfact : qFact (2 * k + 5) =
      (qInt (2 * k + 3) * ∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1))) *
        (qInt (2 * k + 4) * qInt (2 * k + 5) * ∏ j ∈ Finset.range (k + 1), qInt (2 * j + 1)) := by
    have hsplit : ∀ m : ℕ, qFact (2 * m) =
        (∏ j ∈ Finset.range m, qInt (2 * (j + 1))) * (∏ j ∈ Finset.range m, qInt (2 * j + 1)) := by
      intro m; induction m with
      | zero => simp [qFact]
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, qFact, qFact, ih,
            Finset.prod_range_succ, Finset.prod_range_succ, show 2 * (m + 1) = 2 * m + 2 by omega]
        ring
    have h5 : qFact (2 * k + 5) = qFact (2 * (k + 1)) * qInt (2 * k + 3) * qInt (2 * k + 4) * qInt (2 * k + 5) := by
      rw [show 2 * k + 5 = (2 * k + 4) + 1 by omega, qFact,
          show 2 * k + 4 = (2 * k + 3) + 1 by omega, qFact,
          show 2 * k + 3 = 2 * (k + 1) + 1 by omega, qFact]
    rw [h5, hsplit (k + 1)]; ring
  exact ⟨_, hfact⟩

/-- `muPerm k` is a product of cyclotomic polynomials (**Problem 26(c)**) for EVERY `k : ℕ`. -/
public theorem isCyclotomicProduct_muPerm (k : ℕ) :
    IsCyclotomicProduct (rankGenLower (muPerm k)) := by
  rw [rankGenLower_muPerm]
  have hprod : IsCyclotomicProduct (∏ j ∈ Finset.range (k + 1), qInt (2 * (j + 1))) := by
    induction k with
    | zero => simpa using isCyclotomicProduct_qInt (by omega : 1 ≤ 2)
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact isCyclotomicProduct_mul ih (isCyclotomicProduct_qInt (by omega))
  exact isCyclotomicProduct_mul (isCyclotomicProduct_qInt (by omega)) hprod

/-- `muPerm k` is rank-symmetric (**Problem 26(a)**) for EVERY `k : ℕ`. -/
public theorem isRankSymmetric_muPerm (k : ℕ) : IsRankSymmetric (muPerm k) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_muPerm k)

/-- `muPerm k` is **rank-symmetric AND rank-unimodal** for EVERY `k : ℕ`. -/
public theorem isRankSymmetricUnimodal_muPerm (k : ℕ) :
    IsRankSymmetricUnimodal (muPerm k) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_muPerm]
  have h1 := symmetricUnimodalPoly_qInt (m := 2 * k + 3) (by omega)
  have h2 := symmetricUnimodalPoly_prod_qInt (Finset.range (k + 1)) (fun j ↦ 2 * (j + 1))
    (fun _ _ ↦ by omega)
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) h2.2.2
    (nonnegPoly_qInt (2 * k + 3)) h2.2.1 h1 h2.1

/-- **Concrete Orbit #2 Certification** (`2517364 = muPerm 1 ∈ S_7`):
`F(Λ_{2517364}, q) = [5]_q [2]_q [4]_q`. -/
public theorem rankGenLower_muPerm_one :
    rankGenLower (muPerm 1) = qInt 5 * qInt 2 * qInt 4 := by
  rw [rankGenLower_muPerm]
  simp [Finset.prod_range_succ]; ring

end WeakBruhat
