/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily

/-!
# Infinite Simple `26(b)` Spiral Family `α_k ∈ S_{2k+5}` (Orbit #1 Generalized)

This file cracks and generalizes Orbit #1 (`2417536`, whose inverse is `3162574`) of the 7 simple
rank-symmetric orbits in `S_7` to the explicit infinite simple family
$$\alpha_k = (3, 1,\; 6, 8, \dots, 2k+4,\; 2, 5,\; 2k+5, 2k+3, \dots, 7,\; 4) \in \mathfrak{S}_{2k+5}$$
for every `k : ℕ` (`k = 1` is `inv` of `S_7` Orbit #1 `2417536`; `k = 2` is `inv` of `S_9` `26(b)` Orbit #4).

Main theorems proved with zero `sorry`, zero `native_decide`, standard axioms only:
* `rankGenLower_alphaPerm`: exact closed-form rank generating polynomial via a uniform 4-element
  `insertFin` peeling bijection onto `lowerInterval (spiralPerm k)` and `alphaSum_eq_prod_qInt`:
  $$F(\Lambda_{\alpha_k}, q) = [2]_q \prod_{j=0}^{k} [2j+3]_q
    = [2]_q [3]_q [5]_q \cdots [2k+3]_q.$$
* `isSimple_alphaPerm` (`k ≥ 1`), `not_isSeparable_alphaPerm` (`k ≥ 1`),
  `not_involution_alphaPerm` (`k ≥ 1`), `not_rcInvolution_alphaPerm` (`k ≥ 1`),
  `not_isSelfDualLowerInterval_alphaPerm` (`k ≥ 1`: `k = 2` via rank-1 up-degree profile at
  degree `5`, and `k = 1 ∨ k ≥ 3` via `adjPosDescentCount = k - 1 ≠ 1 = adjValDescentCount`).
* `dividesQFact_alphaPerm` (**26(b)**), `isCyclotomicProduct_alphaPerm` (**26(c)**),
  `isRankSymmetric_alphaPerm` (**26(a)**), `isRankSymmetricUnimodal_alphaPerm` (**Unimodal**).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Definition, inverse, and inversion set of `alphaPerm k` -/

public def alphaFunVal (k i : ℕ) : ℕ :=
  if i = 0 then 2
  else if i = 1 then 0
  else if i ≤ k + 1 then 2 * i + 1
  else if i = k + 2 then 1
  else if i = k + 3 then 4
  else if i ≤ 2 * k + 3 then 2 * (2 * k + 3 - i) + 6
  else 3

public def alphaInvVal (k v : ℕ) : ℕ :=
  if v = 0 then 1
  else if v = 1 then k + 2
  else if v = 2 then 0
  else if v = 3 then 2 * k + 4
  else if v = 4 then k + 3
  else if v % 2 = 1 then (v - 1) / 2
  else 2 * k + 3 - (v - 6) / 2

/-- The infinite simple Orbit-#1 family
`α_k = (3, 1, 6, 8, ..., 2k+4, 2, 5, 2k+5, 2k+3, ..., 7, 4) ∈ S_{2k+5}`. -/
public def alphaPerm (k : ℕ) : Perm (Fin (2 * k + 5)) where
  toFun i := ⟨alphaFunVal k i.val, by have := i.isLt; unfold alphaFunVal; split_ifs <;> omega⟩
  invFun v := ⟨alphaInvVal k v.val, by have := v.isLt; unfold alphaInvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; change alphaInvVal k (alphaFunVal k i.val) = i.val
    unfold alphaFunVal; split_ifs <;> (unfold alphaInvVal; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt
    ext; change alphaFunVal k (alphaInvVal k v.val) = v.val
    unfold alphaInvVal; split_ifs <;> (unfold alphaFunVal; split_ifs <;> first | contradiction | omega)

private lemma alphaPerm_apply_val (k : ℕ) (i : Fin (2 * k + 5)) :
    (alphaPerm k i).val =
      if i.val = 0 then 2
      else if i.val = 1 then 0
      else if i.val ≤ k + 1 then 2 * i.val + 1
      else if i.val = k + 2 then 1
      else if i.val = k + 3 then 4
      else if i.val ≤ 2 * k + 3 then 2 * (2 * k + 3 - i.val) + 6
      else 3 := rfl

private lemma alphaPerm_symm_val (k : ℕ) (v : Fin (2 * k + 5)) :
    ((alphaPerm k).symm v).val =
      if v.val = 0 then 1
      else if v.val = 1 then k + 2
      else if v.val = 2 then 0
      else if v.val = 3 then 2 * k + 4
      else if v.val = 4 then k + 3
      else if v.val % 2 = 1 then (v.val - 1) / 2
      else 2 * k + 3 - (v.val - 6) / 2 := rfl

/-- Pure order-preserving shift `{0, ..., 2k} ↪ {0, ..., 2k+4}`: `x ↦ x + 4`. -/
private def liftAlphaVal {k : ℕ} (x : Fin (2 * k + 1)) : Fin (2 * k + 5) :=
  ⟨x.val + 4, by have := x.isLt; omega⟩

private lemma liftAlphaVal_val {k : ℕ} (x : Fin (2 * k + 1)) :
    (liftAlphaVal x).val = x.val + 4 := rfl

private lemma liftAlphaVal_strictMono {k : ℕ} {x y : Fin (2 * k + 1)} :
    liftAlphaVal x < liftAlphaVal y ↔ x < y := by
  simp only [Fin.lt_def, liftAlphaVal_val]; omega

private lemma liftAlphaVal_injective {k : ℕ} : Function.Injective (@liftAlphaVal k) := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp only [liftAlphaVal_val] at this; omega

private lemma exists_liftAlphaVal_of_ge_four {k : ℕ} {v : Fin (2 * k + 5)} (hv : 4 ≤ v.val) :
    ∃ x : Fin (2 * k + 1), liftAlphaVal x = v :=
  ⟨⟨v.val - 4, by have := v.isLt; omega⟩, Fin.ext (by simp [liftAlphaVal_val]; omega)⟩

/-- Exact characterization of the inversion set of `alphaPerm k`. -/
public lemma mem_invSet_alphaPerm (k : ℕ) (a b : Fin (2 * k + 5)) :
    (a, b) ∈ invSet (alphaPerm k) ↔
      a < b ∧
        ((a.val = 0 ∧ b.val = 2) ∨
         (a.val = 1 ∧ (b.val = 2 ∨ (5 ≤ b.val ∧ b.val % 2 = 1))) ∨
         a.val = 3 ∨
         (a.val = 4 ∧ 5 ≤ b.val ∧ b.val % 2 = 1) ∨
         (6 ≤ a.val ∧ a.val % 2 = 0)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    have hplt := Fin.lt_def.mp hpos
    rw [alphaPerm_symm_val, alphaPerm_symm_val] at hplt
    rcases Nat.lt_or_ge a.val 5 with ha5 | ha5
    · have hca : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
      rcases hca with ha_eq | ha_eq | ha_eq | ha_eq | ha_eq
      · -- `a = 0`, `pos(0) = 1`, only `b = 2` has `pos(b) < 1`
        have hb2 : b.val = 2 := by
          simp only [ha_eq] at hplt; split_ifs at hplt <;> omega
        exact Or.inl ⟨ha_eq, hb2⟩
      · -- `a = 1`, `pos(1) = k + 2`, `b = 2` or odd `b ≥ 5`
        simp only [ha_eq] at hplt
        by_cases hb2 : b.val = 2
        · exact Or.inr (Or.inl ⟨ha_eq, Or.inl hb2⟩)
        · right; left; refine ⟨ha_eq, Or.inr ⟨?_, ?_⟩⟩ <;> (split_ifs at hplt <;> omega)
      · -- `a = 2`, `pos(2) = 0`, impossible
        simp only [ha_eq] at hplt; split_ifs at hplt <;> omega
      · -- `a = 3`, always inverted
        exact Or.inr (Or.inr (Or.inl ha_eq))
      · -- `a = 4`, `pos(4) = k + 3`, only odd `b ≥ 5`
        simp only [ha_eq] at hplt
        right; right; right; left; refine ⟨ha_eq, ?_, ?_⟩ <;> (split_ifs at hplt <;> omega)
    · -- `a ≥ 5`, so `b > a ≥ 5`; only even `a ≥ 6`
      right; right; right; right
      have haev : a.val % 2 = 0 := by
        simp only [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
          show a.val ≠ 3 by omega, show a.val ≠ 4 by omega,
          show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
          show b.val ≠ 3 by omega, show b.val ≠ 4 by omega, ↓reduceIte] at hplt
        split_ifs at hplt <;> omega
      omega
  · rintro ⟨hab, hcond⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, alphaPerm_symm_val, alphaPerm_symm_val]
    rcases hcond with ⟨ha0, hb2⟩ | ⟨ha1, hb⟩ | ha3 | ⟨ha4, hb5, hbodd⟩ | ⟨ha6, haev⟩
    · simp [ha0, hb2]
    · rcases hb with hb2 | ⟨hb5, hbodd⟩
      · simp [ha1, hb2]
      · simp only [ha1, show (1 : ℕ) ≠ 0 by omega, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega,
          show b.val ≠ 2 by omega, show b.val ≠ 3 by omega, show b.val ≠ 4 by omega, hbodd, ↓reduceIte]
        omega
    · simp only [ha3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
        show b.val ≠ 3 by omega, ↓reduceIte]
      split_ifs <;> omega
    · simp only [ha4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (4 : ℕ) ≠ 3 by omega, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega,
        show b.val ≠ 2 by omega, show b.val ≠ 3 by omega, show b.val ≠ 4 by omega, hbodd, ↓reduceIte]
      omega
    · simp only [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
        show a.val ≠ 3 by omega, show a.val ≠ 4 by omega, show ¬ a.val % 2 = 1 by omega,
        show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
        show b.val ≠ 3 by omega, show b.val ≠ 4 by omega, ↓reduceIte]
      split_ifs <;> omega

/-- `liftAlphaVal` is an exact order-embedding of `invSet (spiralPerm k)` into `invSet (alphaPerm k)`. -/
private lemma mem_invSet_alphaPerm_liftAlphaVal (k : ℕ) (x y : Fin (2 * k + 1)) :
    (liftAlphaVal x, liftAlphaVal y) ∈ invSet (alphaPerm k) ↔ (x, y) ∈ invSet (spiralPerm k) := by
  rw [mem_invSet_alphaPerm, mem_invSet_spiralPerm, liftAlphaVal_strictMono]
  simp only [liftAlphaVal_val]
  have hx := x.isLt; have hy := y.isLt
  constructor
  · rintro ⟨hxy, hcond⟩
    refine ⟨hxy, ?_⟩
    have hlt := Fin.lt_def.mp hxy
    omega
  · rintro ⟨hxy, hcond⟩
    refine ⟨hxy, ?_⟩
    have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-! ## Section 2: Structural non-triviality (simple, non-separable, non-inv, non-rc, non-self-dual) -/

/-- `alphaPerm k` is **strictly simple** for every `k ≥ 1` (`n = 2k + 5 ≥ 7`). -/
public theorem isSimple_alphaPerm {k : ℕ} (hk : 1 ≤ k) : IsSimple (alphaPerm k) := by
  intro i j lo hij hj hlen hblock
  have hmem : ∀ (t : ℕ) (ht : t < 2 * k + 5),
      (i ≤ t ∧ t ≤ j) ↔
        (lo ≤ (alphaPerm k ⟨t, ht⟩).val ∧ (alphaPerm k ⟨t, ht⟩).val ≤ lo + (j - i)) :=
    fun t ht ↦ hblock ⟨t, ht⟩
  -- Key positions: `0 ↦ 2, 1 ↦ 0, 2..k+1 ↦ 5..2k+3, k+2 ↦ 1, k+3 ↦ 4, k+4..2k+3 ↦ 2k+4..6, 2k+4 ↦ 3`.
  -- Check whether `1 ∈ [i, j]` (value `0`, forcing `lo = 0`):
  by_cases h1in : i ≤ 1 ∧ 1 ≤ j
  · have h0 := (hmem 1 (by omega)).mp h1in
    rw [alphaPerm_apply_val] at h0; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h0
    have hlo0 : lo = 0 := by omega
    subst hlo0
    by_cases hj1 : j = 1
    · -- `[i, j] = [0, 1]`, values `{0, 2}` → gap 2 > 1!
      have h2 := (hmem 0 (by omega)).mp ⟨by omega, by omega⟩
      rw [alphaPerm_apply_val] at h2; simp only [↓reduceIte] at h2
      omega
    · -- `j ≥ 2`, so pos `2` (value `5`) is in `[i, j]` → `j - i ≥ 5` → values `1` (pos `k+2`), `2` (pos `0`), `3` (pos `2k+4`), `4` (pos `k+3`) are ALL in `[0, j - i]`!
      have h5 := (hmem 2 (by omega)).mp ⟨by omega, by omega⟩
      rw [alphaPerm_apply_val] at h5
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show 2 ≤ k + 1 by omega, ↓reduceIte] at h5
      -- Hence `i = 0` (from value `2` at pos `0`) AND `j = 2k + 4` (from value `3` at pos `2k + 4`), contradicting `j - i + 1 < 2k + 5`!
      have hi0 := (hmem 0 (by omega)).mpr (by rw [alphaPerm_apply_val]; simp; omega)
      have hjend := (hmem (2 * k + 4) (by omega)).mpr (by
        rw [alphaPerm_apply_val]
        simp only [show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
          show ¬ 2 * k + 4 ≤ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
          show 2 * k + 4 ≠ k + 3 by omega, show ¬ 2 * k + 4 ≤ 2 * k + 3 by omega, ↓reduceIte]; omega)
      omega
  · -- `1 ∉ [i, j]`, and since `i < j`, `2 ≤ i`!
    have hi2 : 2 ≤ i := by omega
    by_cases hk2 : i ≤ k + 2 ∧ k + 2 ≤ j
    · -- Pos `k + 2` has value `1` → `lo ≤ 1`!
      have h1 := (hmem (k + 2) (by omega)).mp hk2
      rw [alphaPerm_apply_val] at h1
      simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega,
        show ¬ k + 2 ≤ k + 1 by omega, ↓reduceIte] at h1
      by_cases hkj : k + 2 < j
      · -- Pos `k + 3` has value `4` → `lo ≤ 1` and `4 ≤ lo + (j - i)` → value `2` (pos `0`) is in `[lo, lo + (j-i)]`, forcing `i = 0`, contradicting `2 ≤ i`!
        have h4 := (hmem (k + 3) (by omega)).mp ⟨by omega, by omega⟩
        rw [alphaPerm_apply_val] at h4
        simp only [show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
          show ¬ k + 3 ≤ k + 1 by omega, show k + 3 ≠ k + 2 by omega, ↓reduceIte] at h4
        have h2in := (hmem 0 (by omega)).mpr (by rw [alphaPerm_apply_val]; simp; omega)
        omega
      · -- `j = k + 2` and `2 ≤ i ≤ k + 1`, so pos `k + 1` (value `2k + 3`) is in `[i, j]` → `lo ≤ 1` and `2k+3 ≤ lo + (j-i)`, so `2 ∈ [lo, lo + (j-i)]`, forcing pos `0 ∈ [i, j]`, contradiction!
        have hprev := (hmem (k + 1) (by omega)).mp ⟨by omega, by omega⟩
        rw [alphaPerm_apply_val] at hprev
        simp only [show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, le_refl, ↓reduceIte] at hprev
        have h2in := (hmem 0 (by omega)).mpr (by rw [alphaPerm_apply_val]; simp; omega)
        omega
    · -- `1 ∉ [i, j]` and `k + 2 ∉ [i, j]`, so either `2 ≤ i < j ≤ k + 1` or `k + 3 ≤ i < j ≤ 2k + 4`.
      by_cases hjk : j ≤ k + 1
      · -- Increasing odds `2i+1, ..., 2j+1`: gap `2*(j-i) > j-i`!
        have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
        have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
        rw [alphaPerm_apply_val] at hi_v hj_v
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≤ k + 1 by omega,
          show j ≠ 0 by omega, show j ≠ 1 by omega, hjk, ↓reduceIte] at hi_v hj_v
        omega
      · have hi3 : k + 3 ≤ i := by omega
        by_cases hi_eq : i = k + 3
        · -- Pos `k + 3` has value `4`, pos `k + 4` has value `2k + 4`!
          have h4 := (hmem (k + 3) (by omega)).mp ⟨by omega, by omega⟩
          have hmax := (hmem (k + 4) (by omega)).mp ⟨by omega, by omega⟩
          rw [alphaPerm_apply_val] at h4 hmax
          simp only [show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
            show ¬ k + 3 ≤ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
            show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega,
            show ¬ k + 4 ≤ k + 1 by omega, show k + 4 ≠ k + 2 by omega,
            show k + 4 ≠ k + 3 by omega, show k + 4 ≤ 2 * k + 3 by omega, ↓reduceIte] at h4 hmax
          have hmax_eq : 2 * (2 * k + 3 - (k + 4)) + 6 = 2 * k + 4 := by omega
          rw [hmax_eq] at hmax
          -- `lo ≤ 4`, `2k+4 ≤ lo + (j - (k+3)) ≤ 4 + (k + 1) = k + 5` → forces `k = 1`, `lo = 4`, `j = 2k+4 = 6`!
          -- Wait: if `j = 2k+4`, then pos `2k+4` has value `3 < 4 = lo`, impossible!
          by_cases hj_end : j = 2 * k + 4
          · have h3 := (hmem (2 * k + 4) (by omega)).mp ⟨by omega, by omega⟩
            rw [alphaPerm_apply_val] at h3
            simp only [show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
              show ¬ 2 * k + 4 ≤ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
              show 2 * k + 4 ≠ k + 3 by omega, show ¬ 2 * k + 4 ≤ 2 * k + 3 by omega, ↓reduceIte] at h3
            -- Then `lo ≤ 3` and `2k+4 ≤ 3 + (k+1) = k+4`, contradicting `k ≥ 1`!
            omega
          · -- `j ≤ 2k + 3`, so `j - (k+3) ≤ k`, hence `2k+4 ≤ 4 + k`, contradicting `k ≥ 1`!
            omega
        · -- `k + 4 ≤ i < j ≤ 2k + 4`: decreasing evens `2k+4, ..., 6` followed by `3` (gap ≥ 2 per step, even 3 at last step)!
          have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
          have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
          rw [alphaPerm_apply_val] at hi_v hj_v
          simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬ i ≤ k + 1 by omega,
            show i ≠ k + 2 by omega, show i ≠ k + 3 by omega, show i ≤ 2 * k + 3 by omega,
            show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬ j ≤ k + 1 by omega,
            show j ≠ k + 2 by omega, show j ≠ k + 3 by omega, ↓reduceIte] at hi_v hj_v
          split_ifs at hj_v <;> omega

/-- `alphaPerm k` is NOT separable for any `k ≥ 1` (contains `2413` at positions `0, 2, k+2, 2k+4`: values `2, 5, 1, 3`). -/
public theorem not_isSeparable_alphaPerm {k : ℕ} (hk : 1 ≤ k) : ¬ IsSeparable (alphaPerm k) := by
  intro hsep
  apply hsep.1
  let f : Fin 4 → Fin (2 * k + 5) := fun a ↦
    match a.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨k + 2, by omega⟩
    | _ => ⟨2 * k + 4, by omega⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab ⊢ <;> simp only [Fin.lt_def] at hab ⊢
    all_goals omega
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  have hv0 : (alphaPerm k (f 0)).val = 2 := by rw [alphaPerm_apply_val]; simp [f]
  have hv1 : (alphaPerm k (f 1)).val = 5 := by
    have : f 1 = ⟨2, by omega⟩ := rfl
    rw [this, alphaPerm_apply_val]
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show 2 ≤ k + 1 by omega, ↓reduceIte]
  have hv2 : (alphaPerm k (f 2)).val = 1 := by
    have : f 2 = ⟨k + 2, by omega⟩ := rfl
    rw [this, alphaPerm_apply_val]
    simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, show ¬ k + 2 ≤ k + 1 by omega, ↓reduceIte]
  have hv3 : (alphaPerm k (f 3)).val = 3 := by
    have : f 3 = ⟨2 * k + 4, by omega⟩ := rfl
    rw [this, alphaPerm_apply_val]
    simp only [show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
      show ¬ 2 * k + 4 ≤ k + 1 by omega, show 2 * k + 4 ≠ k + 2 by omega,
      show 2 * k + 4 ≠ k + 3 by omega, show ¬ 2 * k + 4 ≤ 2 * k + 3 by omega, ↓reduceIte]
  change (alphaPerm k (f a)).val < (alphaPerm k (f b)).val ↔
    (pattern2413 a).val < (pattern2413 b).val
  fin_cases a <;> fin_cases b <;>
    simp [hv0, hv1, hv2, hv3, pattern2413_apply]

/-- `alphaPerm k` is NOT an involution for any `k ≥ 1`. -/
public theorem not_involution_alphaPerm {k : ℕ} (hk : 1 ≤ k) :
    (alphaPerm k)⁻¹ ≠ alphaPerm k := by
  intro h
  have h0 : (alphaPerm k (alphaPerm k ⟨0, by omega⟩)).val = 0 := by
    have := congrArg (fun p : Perm (Fin (2 * k + 5)) ↦ (p (alphaPerm k ⟨0, by omega⟩)).val) h
    simpa using this.symm
  have ha0 : alphaPerm k ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext; rw [alphaPerm_apply_val]; simp
  rw [ha0, alphaPerm_apply_val] at h0
  simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show 2 ≤ k + 1 by omega, ↓reduceIte] at h0
  omega

/-- `alphaPerm k` is NOT a reverse-complement involution for any `k ≥ 1`. -/
public theorem not_rcInvolution_alphaPerm {k : ℕ} (hk : 1 ≤ k) :
    (alphaPerm k)⁻¹ ≠ reversePerm * alphaPerm k * reversePerm := by
  intro h
  have h0 := congrArg (fun p : Perm (Fin (2 * k + 5)) ↦ (p ⟨0, by omega⟩).val) h
  change ((alphaPerm k).symm ⟨0, by omega⟩).val =
      (reversePerm (alphaPerm k (reversePerm ⟨0, by omega⟩))).val at h0
  rw [alphaPerm_symm_val, reversePerm_apply, Fin.val_rev, alphaPerm_apply_val,
    reversePerm_apply, Fin.val_rev] at h0
  simp only [↓reduceIte] at h0
  have ha : 2 * k + 5 - (0 + 1) ≠ 0 := by omega
  have hb : 2 * k + 5 - (0 + 1) ≠ 1 := by omega
  have hc : ¬ 2 * k + 5 - (0 + 1) ≤ k + 1 := by omega
  have hd : 2 * k + 5 - (0 + 1) ≠ k + 2 := by omega
  have he : 2 * k + 5 - (0 + 1) ≠ k + 3 := by omega
  have hf : ¬ 2 * k + 5 - (0 + 1) ≤ 2 * k + 3 := by omega
  simp only [ha, hb, hc, hd, he, hf, ↓reduceIte] at h0
  omega

/-- `adjValDescentCount (alphaPerm k) = 1` for every `k ≥ 1` (unique witness: `i = 3`). -/
public theorem adjValDescentCount_alphaPerm {k : ℕ} (hk : 1 ≤ k) :
    adjValDescentCount (alphaPerm k) = 1 := by
  unfold adjValDescentCount adjValDescentSet
  have hset :
      (Finset.univ.filter fun i : Fin (2 * k + 5) ↦
        ∃ hi : i.val + 2 < 2 * k + 5,
          (i, ⟨i.val + 1, by omega⟩) ∈ invSet (alphaPerm k) ∧
          (⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩) ∈ invSet (alphaPerm k)) =
      {⟨3, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h1, h2⟩
      have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
      have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
      rw [alphaPerm_symm_val, alphaPerm_symm_val] at h1' h2'
      dsimp only at h1' h2'
      apply Fin.ext; dsimp only
      rcases Nat.lt_or_ge i.val 5 with hlt5 | hge5
      · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
        rcases hcases with h | h | h | h | h
        · simp only [h] at h1' h2'; split_ifs at h1' h2' <;> omega
        · simp only [h] at h1' h2'; split_ifs at h1' h2' <;> omega
        · simp only [h] at h1' h2'; split_ifs at h1' h2' <;> omega
        · exact h
        · simp only [h] at h1' h2'; split_ifs at h1' h2' <;> omega
      · exfalso
        simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega,
          show i.val ≠ 3 by omega, show i.val ≠ 4 by omega,
          show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega, show i.val + 1 ≠ 2 by omega,
          show i.val + 1 ≠ 3 by omega, show i.val + 1 ≠ 4 by omega,
          show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega, show i.val + 2 ≠ 2 by omega,
          show i.val + 2 ≠ 3 by omega, show i.val + 2 ≠ 4 by omega, ↓reduceIte] at h1' h2'
        split_ifs at h1' h2' <;> omega
    · rintro rfl
      refine ⟨by dsimp; omega, ?_, ?_⟩
      · rw [mem_invSet_alphaPerm]; exact ⟨Fin.lt_def.mpr (by simp), Or.inr (Or.inr (Or.inl rfl))⟩
      · rw [mem_invSet_alphaPerm]
        exact ⟨Fin.lt_def.mpr (by simp), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp, by simp⟩)))⟩
  rw [hset, Finset.card_singleton]

/-- `adjPosDescentCount (alphaPerm k) = k - 1` for every `k ≥ 1`. -/
public theorem adjPosDescentCount_alphaPerm {k : ℕ} (hk : 1 ≤ k) :
    adjPosDescentCount (alphaPerm k) = k - 1 := by
  rw [adjPosDescentCount_eq]
  have hmem_iff : ∀ i : Fin (2 * k + 5),
      (∃ hi : i.val + 2 < 2 * k + 5,
        alphaPerm k ⟨i.val + 1, by omega⟩ < alphaPerm k i ∧
        alphaPerm k ⟨i.val + 2, hi⟩ < alphaPerm k ⟨i.val + 1, by omega⟩) ↔
      (k + 4 ≤ i.val ∧ i.val ≤ 2 * k + 2) := by
    intro i
    have hilt := i.isLt
    constructor
    · rintro ⟨hi, h1, h2⟩
      have h1' := Fin.lt_def.mp h1
      have h2' := Fin.lt_def.mp h2
      rw [alphaPerm_apply_val, alphaPerm_apply_val] at h1' h2'
      dsimp only at h1' h2'
      by_cases hge : k + 4 ≤ i.val
      · exact ⟨hge, by omega⟩
      · exfalso
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 2 ≠ 0 by omega,
            show (0 : ℕ) + 2 ≠ 1 by omega, show (0 : ℕ) + 2 ≤ k + 1 by omega] at h1' h2'; omega
        · by_cases h1v : i.val = 1
          · simp only [h1v, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) + 1 ≠ 0 by omega,
              show (1 : ℕ) + 1 ≠ 1 by omega, show (1 : ℕ) + 1 ≤ k + 1 by omega, ↓reduceIte] at h1'; omega
          · by_cases hle : i.val + 1 ≤ k + 1
            · simp only [h0, h1v, show i.val ≤ k + 1 by omega, show i.val + 1 ≠ 0 by omega,
                show i.val + 1 ≠ 1 by omega, hle, ↓reduceIte] at h1'; omega
            · have hcases : i.val = k + 1 ∨ i.val = k + 2 ∨ i.val = k + 3 := by omega
              rcases hcases with h | h | h
              · simp only [h, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, le_refl,
                  show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega,
                  show ¬ k + 1 + 1 ≤ k + 1 by omega, show k + 1 + 1 = k + 2 by omega,
                  show k + 1 + 2 ≠ 0 by omega, show k + 1 + 2 ≠ 1 by omega,
                  show ¬ k + 1 + 2 ≤ k + 1 by omega, show k + 1 + 2 ≠ k + 2 by omega,
                  show k + 1 + 2 = k + 3 by omega, ↓reduceIte] at h1' h2'; omega
              · simp only [h, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega,
                  show ¬ k + 2 ≤ k + 1 by omega, show k + 2 + 1 ≠ 0 by omega,
                  show k + 2 + 1 ≠ 1 by omega, show ¬ k + 2 + 1 ≤ k + 1 by omega,
                  show k + 2 + 1 ≠ k + 2 by omega, show k + 2 + 1 = k + 3 by omega, ↓reduceIte] at h1'; omega
              · simp only [h, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
                  show ¬ k + 3 ≤ k + 1 by omega, show k + 3 ≠ k + 2 by omega,
                  show k + 3 + 1 ≠ 0 by omega, show k + 3 + 1 ≠ 1 by omega,
                  show ¬ k + 3 + 1 ≤ k + 1 by omega, show k + 3 + 1 ≠ k + 2 by omega,
                  show k + 3 + 1 ≠ k + 3 by omega, show k + 3 + 1 ≤ 2 * k + 3 by omega, ↓reduceIte] at h1'; omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [Fin.lt_def, alphaPerm_apply_val, alphaPerm_apply_val]
        dsimp only
        simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show ¬ i.val ≤ k + 1 by omega,
          show i.val ≠ k + 2 by omega, show i.val ≠ k + 3 by omega, show i.val ≤ 2 * k + 3 by omega,
          show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega, show ¬ i.val + 1 ≤ k + 1 by omega,
          show i.val + 1 ≠ k + 2 by omega, show i.val + 1 ≠ k + 3 by omega,
          show i.val + 1 ≤ 2 * k + 3 by omega, ↓reduceIte]
        omega
      · rw [Fin.lt_def, alphaPerm_apply_val, alphaPerm_apply_val]
        dsimp only
        simp only [show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega,
          show ¬ i.val + 1 ≤ k + 1 by omega, show i.val + 1 ≠ k + 2 by omega,
          show i.val + 1 ≠ k + 3 by omega, show i.val + 1 ≤ 2 * k + 3 by omega,
          show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega,
          show ¬ i.val + 2 ≤ k + 1 by omega, show i.val + 2 ≠ k + 2 by omega,
          show i.val + 2 ≠ k + 3 by omega, ↓reduceIte]
        split_ifs <;> omega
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

/-- Non-self-duality of `Λ_{α_k}` for EVERY `k ≥ 1`:
`k = 2` (`n = 9`) is separated by the rank-1 atom up-degree count at degree `5` (`0 ≠ 1`),
and `k = 1 ∨ 3 ≤ k` is separated by `adjPosDescentCount = k - 1 ≠ 1 = adjValDescentCount`. -/
public theorem not_isSelfDualLowerInterval_alphaPerm {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSelfDualLowerInterval (alphaPerm k) := by
  rcases (by omega : k = 2 ∨ (k = 1 ∨ 3 ≤ k)) with rfl | hk'
  · exact not_isSelfDualLowerInterval_of_valDescentUpDegCountB_ne 5 (by decide)
  · intro hsd
    have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
    rw [adjPosDescentCount_alphaPerm hk, adjValDescentCount_alphaPerm hk] at heq
    omega

/-! ## Section 3: Exact uniform 4-element `insertFin` bijection & `rankGenLower_alphaPerm` -/

open Classical in
private noncomputable def alphaIndexSet (k : ℕ) :
    Finset (Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 4) × Fin (2 * k + 5)) :=
  (lowerInterval (spiralPerm k) ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))).filter fun x ↦
    x.2.1.val ≤ (x.1.symm ⟨0, by omega⟩).val ∧
    x.2.2.1.val ≤ (if x.2.1.val = 0 then 2 else 1) ∧
    x.2.1.val + 3 ≤ x.2.2.2.val

/-- Bijection between `lowerInterval (alphaPerm k)` and `alphaIndexSet k` with exact weight match. -/
private lemma rankGenLower_alphaPerm_eq_sum (k : ℕ) :
    rankGenLower (alphaPerm k) =
      ∑ x ∈ alphaIndexSet k, (Polynomial.X : Polynomial ℤ) ^
        (length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3)) := by
  classical
  let T := alphaIndexSet k
  -- 4-step uniform insertion:
  -- `f0 = liftAlphaVal ∘ v` → `f1 = insertFin t 1 f0` → `f2 = insertFin 0 0 f1`
  -- → `f3 = insertFin c 2 f2` → `f4 = insertFin j 3 f3`.
  let mkF1 (v : Perm (Fin (2 * k + 1))) (t : Fin (2 * k + 2)) : Fin (2 * k + 2) → Fin (2 * k + 5) :=
    insertFin t ⟨1, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftAlphaVal (v p))
  let mkF2 (v : Perm (Fin (2 * k + 1))) (t : Fin (2 * k + 2)) : Fin (2 * k + 3) → Fin (2 * k + 5) :=
    insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)
  let mkF3 (v : Perm (Fin (2 * k + 1))) (t : Fin (2 * k + 2)) (c : Fin (2 * k + 4)) :
      Fin (2 * k + 4) → Fin (2 * k + 5) :=
    insertFin c ⟨2, by omega⟩ (mkF2 v t)
  let mkFun (x : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 4) × Fin (2 * k + 5)) :
      Fin (2 * k + 5) → Fin (2 * k + 5) :=
    insertFin x.2.2.2 ⟨3, by omega⟩ (mkF3 x.1 x.2.1 x.2.2.1)
  have hF1_ge1 : ∀ v t q, 1 ≤ (mkF1 v t q).val := by
    intro v t q
    by_cases h : q = t
    · rw [h]; simp [mkF1, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; simp only [mkF1, insertFin_apply_succAbove, liftAlphaVal_val]; omega
  have hF1_ne2 : ∀ v t q, (mkF1 v t q).val ≠ 2 := by
    intro v t q
    by_cases h : q = t
    · rw [h]; simp [mkF1, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; simp only [mkF1, insertFin_apply_succAbove, liftAlphaVal_val]; omega
  have hF1_ne3 : ∀ v t q, (mkF1 v t q).val ≠ 3 := by
    intro v t q
    by_cases h : q = t
    · rw [h]; simp [mkF1, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; simp only [mkF1, insertFin_apply_succAbove, liftAlphaVal_val]; omega
  have hF1_inj : ∀ v t, Function.Injective (mkF1 v t) := by
    intro v t q₁ q₂ h
    by_cases h1 : q₁ = t <;> by_cases h2 : q₂ = t
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF1, insertFin_apply_same, insertFin_apply_succAbove] at h
      have := congrArg Fin.val h; simp [liftAlphaVal_val] at this
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF1, insertFin_apply_same, insertFin_apply_succAbove] at h
      have := congrArg Fin.val h; simp [liftAlphaVal_val] at this
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF1, insertFin_apply_succAbove] at h
      congr 1; exact v.injective (liftAlphaVal_injective h)
  have hF2_ne2 : ∀ v t q, (mkF2 v t q).val ≠ 2 := by
    intro v t q
    by_cases h : q = ⟨0, by omega⟩
    · rw [h]; simp [mkF2, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; change (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)
        ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove p)).val ≠ 2
      rw [insertFin_apply_succAbove]; exact hF1_ne2 v t p
  have hF2_ne3 : ∀ v t q, (mkF2 v t q).val ≠ 3 := by
    intro v t q
    by_cases h : q = ⟨0, by omega⟩
    · rw [h]; simp [mkF2, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; change (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)
        ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove p)).val ≠ 3
      rw [insertFin_apply_succAbove]; exact hF1_ne3 v t p
  have hF2_inj : ∀ v t, Function.Injective (mkF2 v t) := by
    intro v t q₁ q₂ h
    by_cases h1 : q₁ = ⟨0, by omega⟩ <;> by_cases h2 : q₂ = ⟨0, by omega⟩
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF2] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; dsimp only at hv; have := hF1_ge1 v t p₂; omega
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF2] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; dsimp only at hv; have := hF1_ge1 v t p₁; omega
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF2] at h
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1; exact hF1_inj v t h
  have hF3_ne3 : ∀ v t c q, (mkF3 v t c q).val ≠ 3 := by
    intro v t c q
    by_cases h : q = c
    · rw [h]; simp [mkF3, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; simp only [mkF3, insertFin_apply_succAbove]; exact hF2_ne3 v t p
  have hF3_inj : ∀ v t c, Function.Injective (mkF3 v t c) := by
    intro v t c q₁ q₂ h
    by_cases h1 : q₁ = c <;> by_cases h2 : q₂ = c
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF3, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd (congrArg Fin.val h).symm (hF2_ne2 v t p₂)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF3, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd (congrArg Fin.val h) (hF2_ne2 v t p₁)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF3, insertFin_apply_succAbove] at h
      congr 1; exact hF2_inj v t h
  have hmkFun_bij : ∀ x, Function.Bijective (mkFun x) := by
    intro ⟨v, t, c, j⟩
    apply Finite.injective_iff_bijective.mp
    intro p₁ p₂ heq
    by_cases h1 : p₁ = j <;> by_cases h2 : p₂ = j
    · rw [h1, h2]
    · obtain ⟨q₂, hq₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hq₂] at heq; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      exact absurd (congrArg Fin.val heq).symm (hF3_ne3 v t c q₂)
    · obtain ⟨q₁, hq₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hq₁] at heq; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      exact absurd (congrArg Fin.val heq) (hF3_ne3 v t c q₁)
    · obtain ⟨q₁, hq₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨q₂, hq₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hq₁, ← hq₂] at heq ⊢; simp only [mkFun, insertFin_apply_succAbove] at heq
      congr 1; exact hF3_inj v t c heq
  let mkPerm (x : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 4) × Fin (2 * k + 5)) :
      Perm (Fin (2 * k + 5)) :=
    Equiv.ofBijective (mkFun x) (hmkFun_bij x)
  -- Inverse map `peel u`: peel `3` (at `j = u.symm 3`), peel `2` (at `c`), peel slot `0` (val `0`), peel `1` (at `t`), shift `-4`!
  let peel (u : Perm (Fin (2 * k + 5))) :
      Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 4) × Fin (2 * k + 5) :=
    let j := u.symm ⟨3, by omega⟩
    let f3 : Fin (2 * k + 4) → Fin (2 * k + 5) := removeFin j u
    let c : Fin (2 * k + 4) :=
      if h : ∃ q, f3 q = ⟨2, by omega⟩ then h.choose else ⟨0, by omega⟩
    let f2 : Fin (2 * k + 3) → Fin (2 * k + 5) := removeFin c f3
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 5) := removeFin ⟨0, by omega⟩ f2
    let t : Fin (2 * k + 2) :=
      if h : ∃ q, f1 q = ⟨1, by omega⟩ then h.choose else ⟨0, by omega⟩
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 5) := removeFin t f1
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftAlphaVal x = f0 p then h.choose else ⟨0, by omega⟩
    let v : Perm (Fin (2 * k + 1)) :=
      if hb : Function.Bijective g then Equiv.ofBijective g hb else 1
    (v, t, c, j)
  -- Clean specification of `peel u` whenever `0` sits at slot `0` after removing `3` and `2`!
  have hpeel_spec : ∀ u : Perm (Fin (2 * k + 5)),
      (∀ q : Fin (2 * k + 4), removeFin (u.symm ⟨3, by omega⟩) u q = ⟨2, by omega⟩ →
        removeFin q (removeFin (u.symm ⟨3, by omega⟩) u) ⟨0, by omega⟩ = ⟨0, by omega⟩) →
      let x := peel u
      x.2.2.2 = u.symm ⟨3, by omega⟩ ∧
      x.2.2.2.succAbove x.2.2.1 = u.symm ⟨2, by omega⟩ ∧
      x.2.2.2.succAbove (x.2.2.1.succAbove ⟨0, by omega⟩) = u.symm ⟨0, by omega⟩ ∧
      x.2.2.2.succAbove (x.2.2.1.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove x.2.1)) =
        u.symm ⟨1, by omega⟩ ∧
      (∀ p : Fin (2 * k + 1),
        liftAlphaVal (x.1 p) =
          u (x.2.2.2.succAbove (x.2.2.1.succAbove
            ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (x.2.1.succAbove p))))) := by
    intro u h0pos
    let j := u.symm ⟨3, by omega⟩
    let f3 : Fin (2 * k + 4) → Fin (2 * k + 5) := removeFin j u
    have hf3_inj : Function.Injective f3 := u.injective.comp Fin.succAbove_right_injective
    have hne_23 : u.symm ⟨2, by omega⟩ ≠ j := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    have hex_c : ∃ q : Fin (2 * k + 4), f3 q = ⟨2, by omega⟩ := by
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_23
      exact ⟨q, by simp [f3, removeFin, hq]⟩
    let c : Fin (2 * k + 4) := hex_c.choose
    have hc_eq : f3 c = ⟨2, by omega⟩ := hex_c.choose_spec
    have hc_succ : j.succAbove c = u.symm ⟨2, by omega⟩ :=
      u.injective (by simpa [f3, removeFin] using hc_eq)
    let f2 : Fin (2 * k + 3) → Fin (2 * k + 5) := removeFin c f3
    have hf2_inj : Function.Injective f2 := hf3_inj.comp Fin.succAbove_right_injective
    have hf2_0 : f2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := h0pos c hc_eq
    have h0_succ : j.succAbove (c.succAbove ⟨0, by omega⟩) = u.symm ⟨0, by omega⟩ :=
      u.injective (by simpa [f2, f3, removeFin] using hf2_0)
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 5) := removeFin ⟨0, by omega⟩ f2
    have hf1_inj : Function.Injective f1 := hf2_inj.comp Fin.succAbove_right_injective
    have h1_ne_j : u.symm ⟨1, by omega⟩ ≠ j := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq h1_ne_j
    have hq1_ne_c : q1 ≠ c := by
      intro h; have : u.symm ⟨1, by omega⟩ = u.symm ⟨2, by omega⟩ := by rw [← hq1, h, hc_succ]
      have := congrArg Fin.val (u.symm.injective this); simp at this
    obtain ⟨r1, hr1⟩ := Fin.exists_succAbove_eq hq1_ne_c
    have hr1_ne_0 : r1 ≠ ⟨0, by omega⟩ := by
      intro h; have : u.symm ⟨1, by omega⟩ = u.symm ⟨0, by omega⟩ := by rw [← hq1, ← hr1, h, h0_succ]
      have := congrArg Fin.val (u.symm.injective this); simp at this
    obtain ⟨s1, hs1⟩ := Fin.exists_succAbove_eq hr1_ne_0
    have hex_t : ∃ q : Fin (2 * k + 2), f1 q = ⟨1, by omega⟩ :=
      ⟨s1, by change u (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove s1))) = ⟨1, by omega⟩
              rw [hs1, hr1, hq1, u.apply_symm_apply]⟩
    let t : Fin (2 * k + 2) := hex_t.choose
    have ht_eq : f1 t = ⟨1, by omega⟩ := hex_t.choose_spec
    have ht_succ : j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)) =
        u.symm ⟨1, by omega⟩ :=
      u.injective (by simpa [f1, f2, f3, removeFin] using ht_eq)
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 5) := removeFin t f1
    have hf0_ge4 : ∀ p, 4 ≤ (f0 p).val := by
      intro p
      have hne3 : (f0 p).val ≠ 3 := by
        intro h; have : j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove p))) = j :=
          u.injective (by change f0 p = u j; rw [u.apply_symm_apply]; exact Fin.ext h)
        exact Fin.succAbove_ne j _ this
      have hne2 : (f0 p).val ≠ 2 := by
        intro h; have : c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove p)) = c :=
          hf3_inj (by change f0 p = f3 c; rw [hc_eq]; exact Fin.ext h)
        exact Fin.succAbove_ne c _ this
      have hne0 : (f0 p).val ≠ 0 := by
        intro h; have : (⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove p) = ⟨0, by omega⟩ :=
          hf2_inj (by change f0 p = f2 ⟨0, by omega⟩; rw [hf2_0]; exact Fin.ext h)
        exact Fin.succAbove_ne _ _ this
      have hne1 : (f0 p).val ≠ 1 := by
        intro h; have : t.succAbove p = t :=
          hf1_inj (by change f0 p = f1 t; rw [ht_eq]; exact Fin.ext h)
        exact Fin.succAbove_ne t p this
      omega
    have hex_g : ∀ p, ∃ x : Fin (2 * k + 1), liftAlphaVal x = f0 p :=
      fun p ↦ exists_liftAlphaVal_of_ge_four (hf0_ge4 p)
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftAlphaVal x = f0 p then h.choose else ⟨0, by omega⟩
    have hg_lift : ∀ p, liftAlphaVal (g p) = f0 p := by
      intro p; simp only [g, hex_g p, ↓reduceDIte]; exact (hex_g p).choose_spec
    have hg_bij : Function.Bijective g := by
      apply Finite.injective_iff_bijective.mp
      intro p₁ p₂ h
      have h1 : f0 p₁ = f0 p₂ := by rw [← hg_lift p₁, ← hg_lift p₂, h]
      exact Fin.succAbove_right_injective (hf1_inj h1)
    have hpeel_eq : peel u = (Equiv.ofBijective g hg_bij, t, c, j) := by
      simp only [peel, j, f3, hex_c, ↓reduceDIte, c, f2, f1, hex_t, t, f0, g, hg_bij]
    rw [hpeel_eq]
    refine ⟨rfl, hc_succ, h0_succ, ht_succ, fun p ↦ ?_⟩
    simpa [Equiv.ofBijective_apply, f0, f1, f2, f3, removeFin] using hg_lift p
  -- Every `u ∈ lowerInterval (alphaPerm k)` satisfies `h0pos` (`0` is left of ALL values except possibly `2`!):
  have hh0pos_of_low : ∀ u ∈ lowerInterval (alphaPerm k),
      ∀ q : Fin (2 * k + 4), removeFin (u.symm ⟨3, by omega⟩) u q = ⟨2, by omega⟩ →
        removeFin q (removeFin (u.symm ⟨3, by omega⟩) u) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    intro u hu q hq
    have hsub : invSet u ⊆ invSet (alphaPerm k) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 5), a < b →
        (a, b) ∉ invSet (alphaPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    have h0_lt : ∀ b : Fin (2 * k + 5), b.val ≠ 0 → b.val ≠ 2 → u.symm ⟨0, by omega⟩ < u.symm b := by
      intro b hb0 hb2
      apply hnot_inv ⟨0, by omega⟩ b (Fin.lt_def.mpr (by dsimp; omega))
      rw [mem_invSet_alphaPerm]; rintro ⟨_, h⟩
      change (0 = 0 ∧ b.val = 2) ∨ (0 = 1 ∧ _) ∨ 0 = 3 ∨ (0 = 4 ∧ _) ∨ (6 ≤ 0 ∧ _) at h; omega
    let j := u.symm ⟨3, by omega⟩
    have hq_succ : j.succAbove q = u.symm ⟨2, by omega⟩ :=
      u.injective (by simpa [removeFin] using hq)
    have h0_ne_j : u.symm ⟨0, by omega⟩ ≠ j := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    obtain ⟨q0, hq0⟩ := Fin.exists_succAbove_eq h0_ne_j
    have hq0_ne_q : q0 ≠ q := by
      intro h; have : u.symm ⟨0, by omega⟩ = u.symm ⟨2, by omega⟩ := by rw [← hq0, h, hq_succ]
      have := congrArg Fin.val (u.symm.injective this); simp at this
    obtain ⟨r0, hr0⟩ := Fin.exists_succAbove_eq hq0_ne_q
    -- Show `r0 = 0`!
    have hr0_zero : r0 = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp only
      by_contra hne0
      have hlt0 : (⟨0, by omega⟩ : Fin (2 * k + 3)) < r0 := Fin.lt_def.mpr (by dsimp; omega)
      let b := u (j.succAbove (q.succAbove ⟨0, by omega⟩))
      have hb_ne0 : b.val ≠ 0 := by
        intro h
        have : j.succAbove (q.succAbove ⟨0, by omega⟩) = j.succAbove (q.succAbove r0) := by
          rw [hr0, hq0]; exact u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h)
        exact ne_of_lt hlt0 (Fin.succAbove_right_injective (Fin.succAbove_right_injective this))
      have hb_ne2 : b.val ≠ 2 := by
        intro h
        have : q.succAbove ⟨0, by omega⟩ = q := Fin.succAbove_right_injective (p := j) (by
          rw [hq_succ]; exact u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h))
        exact Fin.succAbove_ne q _ this
      have h0b := h0_lt b hb_ne0 hb_ne2
      have hub : u.symm b = j.succAbove (q.succAbove ⟨0, by omega⟩) := u.symm_apply_apply _
      rw [← hq0, ← hr0, hub] at h0b
      exact lt_asymm hlt0 (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp h0b))
    change u (j.succAbove (q.succAbove ⟨0, by omega⟩)) = ⟨0, by omega⟩
    rw [← hr0_zero, hr0, hq0, u.apply_symm_apply]
  -- Uniform weight formula for `mkPerm x` when `x ∈ T`!
  have hmkPerm_length : ∀ x ∈ T,
      length (mkPerm x) = length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3) := by
    rintro ⟨v, t, c, j⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, htv, hct, htj⟩
    dsimp only at htv hct htj ⊢
    rw [← funcInv_perm (mkPerm (v, t, c, j))]
    change funcInv (insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩
      (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (insertFin t ⟨1, by omega⟩ (fun p ↦ liftAlphaVal (v p)))))) = _
    rw [funcInv_insertFin, funcInv_insertFin, funcInv_insertFin, funcInv_insertFin]
    -- Step 0: `funcInv (liftAlphaVal ∘ v) = length v`
    have h0 : funcInv (fun p : Fin (2 * k + 1) ↦ liftAlphaVal (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      exact congrArg Finset.card (by ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftAlphaVal_strictMono])
    -- Step 1 (`insertFin t 1`): all `t.val` before `t` are `≥ 4 > 1`, none after `< 1` → `+ t.val`!
    have h1a : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        p.val < t.val ∧ ⟨1, by omega⟩ < liftAlphaVal (v p)).card = t.val := by
      calc _ = (Finset.range t.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := t.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, Fin.lt_def.mpr (by simp [liftAlphaVal_val])⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.1, Fin.ext rfl⟩
        _ = t.val := Finset.card_range _
    have h1b : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        t.val ≤ p.val ∧ liftAlphaVal (v p) < ⟨1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; have := Fin.lt_def.mp h.2; simp [liftAlphaVal_val] at this
    -- Step 2 (`insertFin 0 0`): `+ 0`!
    have h2a : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
        p.val < (⟨0, by omega⟩ : Fin (2 * k + 3)).val ∧ ⟨0, by omega⟩ < mkF1 v t p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ h; dsimp at h; omega
    have h2b : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦
        (⟨0, by omega⟩ : Fin (2 * k + 3)).val ≤ p.val ∧ mkF1 v t p < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; have := Fin.lt_def.mp h.2; dsimp at this; omega
    -- Step 3 (`insertFin c 2` into `mkF2 v t`):
    -- Note: in `mkF2 v t`, `0` sits at `0`, `1` sits at `p1 := (0 : Fin (2k+3)).succAbove t` (val `t.val + 1`),
    -- and ALL other positions have value `≥ 4 > 2`!
    -- Since `c.val ≤ if t.val = 0 then 2 else 1`, every `q` with `q.val < c.val` is either `0` or `p1` (both `< 2`),
    -- so ZERO elements before `c` have value `> 2`!
    -- And elements `q` with `c.val ≤ q.val` and `mkF2 v t q < 2` are a subset of `{0, p1}` of size `2 - c.val`!
    let p1 : Fin (2 * k + 3) := (⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t
    have hp1_val : p1.val = t.val + 1 := by simp [p1, Fin.succAbove]
    have hF2_p1 : mkF2 v t p1 = ⟨1, by omega⟩ := by
      change insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)
        ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t) = ⟨1, by omega⟩
      rw [insertFin_apply_succAbove]; exact insertFin_apply_same _ _ _
    have hF2_lt2_iff : ∀ q : Fin (2 * k + 3), mkF2 v t q < ⟨2, by omega⟩ ↔ q = ⟨0, by omega⟩ ∨ q = p1 := by
      intro q
      constructor
      · intro hlt
        by_cases hq0 : q = ⟨0, by omega⟩
        · exact Or.inl hq0
        · right
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hq0
          rw [← hr] at hlt ⊢
          change insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)
            ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove r) < ⟨2, by omega⟩ at hlt
          rw [insertFin_apply_succAbove] at hlt
          by_cases hrt : r = t
          · rw [hrt]
          · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hrt
            rw [← hp] at hlt; simp only [mkF1, insertFin_apply_succAbove] at hlt
            have := Fin.lt_def.mp hlt; simp [liftAlphaVal_val] at this
      · rintro (rfl | rfl)
        · simp only [mkF2, insertFin_apply_same]; exact Fin.lt_def.mpr (by simp)
        · rw [hF2_p1]; exact Fin.lt_def.mpr (by simp)
    have h3a : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        q.val < c.val ∧ ⟨2, by omega⟩ < mkF2 v t q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hqc, hgt⟩
      have hq_cases : q = ⟨0, by omega⟩ ∨ q = p1 := by
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte] at hct
          rcases (by omega : q.val = 0 ∨ q.val = 1) with hq | hq
          · exact Or.inl (Fin.ext hq)
          · exact Or.inr (Fin.ext (by omega))
        · simp only [ht0, ↓reduceIte] at hct
          exact Or.inl (Fin.ext (by dsimp; omega))
      have hlt2 := (hF2_lt2_iff q).mpr hq_cases
      exact lt_asymm hgt hlt2
    have h3b : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        c.val ≤ q.val ∧ mkF2 v t q < ⟨2, by omega⟩).card = 2 - c.val := by
      have hp1_ne0 : p1 ≠ ⟨0, by omega⟩ := Fin.succAbove_ne _ _
      by_cases hc0 : c.val = 0
      · have heq : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
            c.val ≤ q.val ∧ mkF2 v t q < ⟨2, by omega⟩) = {⟨0, by omega⟩, p1} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hF2_lt2_iff, hc0, Nat.zero_le]
        rw [heq, Finset.card_pair hp1_ne0.symm, hc0]
      · by_cases hc1 : c.val = 1
        · have heq : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
              c.val ≤ q.val ∧ mkF2 v t q < ⟨2, by omega⟩) = {p1} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hF2_lt2_iff, hc1]
            constructor
            · rintro ⟨hq1, rfl | rfl⟩
              · dsimp at hq1; omega
              · rfl
            · rintro rfl; exact ⟨by omega, Or.inr rfl⟩
          rw [heq, Finset.card_singleton, hc1]
        · -- `c.val = 2`, so `t.val = 0` and `p1.val = 1 < 2 = c.val`, hence filter is empty!
          have ht0 : t.val = 0 := by by_contra h; simp only [h, ↓reduceIte] at hct; omega
          have hc2 : c.val = 2 := by simp only [ht0, ↓reduceIte] at hct; omega
          have heq : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
              c.val ≤ q.val ∧ mkF2 v t q < ⟨2, by omega⟩) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro q _ ⟨hqc, hlt⟩
            rcases (hF2_lt2_iff q).mp hlt with rfl | rfl
            · dsimp at hqc; omega
            · omega
          rw [heq, Finset.card_empty, hc2]
    -- Step 4 (`insertFin j 3` into `mkF3 v t c`):
    -- Elements of `mkF3 v t c` with value `< 3` are `{c, c.succAbove 0, c.succAbove p1}`, all `< j` (since `j.val ≥ t.val + 3`)!
    let q0 : Fin (2 * k + 4) := c.succAbove ⟨0, by omega⟩
    let q1 : Fin (2 * k + 4) := c.succAbove p1
    have hq0_lt_j : q0.val < j.val := by
      have : q0.val ≤ 1 := by
        simp only [q0, Fin.succAbove]; split_ifs <;> simp
      omega
    have hq1_lt_j : q1.val < j.val := by
      have : q1.val ≤ t.val + 2 := by
        simp only [q1, Fin.succAbove]; split_ifs <;> dsimp <;> omega
      omega
    have hc_lt_j : c.val < j.val := by split_ifs at hct <;> omega
    have hF3_lt3_iff : ∀ q : Fin (2 * k + 4), mkF3 v t c q < ⟨3, by omega⟩ ↔ q = c ∨ q = q0 ∨ q = q1 := by
      intro q
      constructor
      · intro hlt
        by_cases hqc : q = c
        · exact Or.inl hqc
        · right
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqc
          rw [← hr] at hlt ⊢
          simp only [mkF3, insertFin_apply_succAbove] at hlt
          have hlt2 : mkF2 v t r < ⟨2, by omega⟩ := by
            have hne := hF2_ne2 v t r
            have h3 := Fin.lt_def.mp hlt
            exact Fin.lt_def.mpr (by dsimp at h3 ⊢; omega)
          rcases (hF2_lt2_iff r).mp hlt2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl | rfl)
        · simp only [mkF3, insertFin_apply_same]; exact Fin.lt_def.mpr (by simp)
        · simp only [mkF3, q0, insertFin_apply_succAbove, mkF2, insertFin_apply_same]
          exact Fin.lt_def.mpr (by simp)
        · simp only [mkF3, q1, insertFin_apply_succAbove, hF2_p1]
          exact Fin.lt_def.mpr (by simp)
    have h4a : ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦
        q.val < j.val ∧ ⟨3, by omega⟩ < mkF3 v t c q).card = j.val - 3 := by
      let Slt := (Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦ q.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have hcmem : c ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt_j⟩
      have hq0_nec : q0 ≠ c := Fin.succAbove_ne c _
      have hq0mem : q0 ∈ Slt.erase c :=
        Finset.mem_erase.mpr ⟨hq0_nec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0_lt_j⟩⟩
      have hq1_nec : q1 ≠ c := Fin.succAbove_ne c _
      have hq1_neq0 : q1 ≠ q0 := fun h ↦ Fin.succAbove_ne _ t (Fin.succAbove_right_injective h)
      have hq1mem : q1 ∈ (Slt.erase c).erase q0 :=
        Finset.mem_erase.mpr ⟨hq1_neq0, Finset.mem_erase.mpr ⟨hq1_nec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1_lt_j⟩⟩⟩
      have heq : ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦
            q.val < j.val ∧ ⟨3, by omega⟩ < mkF3 v t c q) =
          ((Slt.erase c).erase q0).erase q1 := by
        ext q
        simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hqj, hgt⟩
          have hnot : ¬ mkF3 v t c q < ⟨3, by omega⟩ := not_lt.mpr (le_of_lt hgt)
          rw [hF3_lt3_iff] at hnot; push Not at hnot
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hqj⟩
        · rintro ⟨h1, h2, h3, hqj⟩
          refine ⟨hqj, ?_⟩
          have hnot : ¬ mkF3 v t c q < ⟨3, by omega⟩ := by
            rw [hF3_lt3_iff]; push Not; exact ⟨h3, h2, h1⟩
          have hne3 : mkF3 v t c q ≠ ⟨3, by omega⟩ := fun h ↦ hF3_ne3 v t c q (congrArg Fin.val h)
          exact lt_of_le_of_ne (not_lt.mp hnot) hne3.symm
      rw [heq, Finset.card_erase_of_mem hq1mem, Finset.card_erase_of_mem hq0mem,
        Finset.card_erase_of_mem hcmem, hSlt_card]
      omega
    have h4b : ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦
        j.val ≤ q.val ∧ mkF3 v t c q < ⟨3, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hge, hlt⟩
      rcases (hF3_lt3_iff q).mp hlt with rfl | rfl | rfl <;> omega
    change funcInv (fun p : Fin (2 * k + 1) ↦ liftAlphaVal (v p)) +
        ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦ p.val < t.val ∧ ⟨1, by omega⟩ < liftAlphaVal (v p)).card +
        ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦ t.val ≤ p.val ∧ liftAlphaVal (v p) < ⟨1, by omega⟩).card +
        ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ p.val < (⟨0, by omega⟩ : Fin (2 * k + 3)).val ∧ ⟨0, by omega⟩ < mkF1 v t p).card +
        ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun p ↦ (⟨0, by omega⟩ : Fin (2 * k + 3)).val ≤ p.val ∧ mkF1 v t p < ⟨0, by omega⟩).card +
        ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦ q.val < c.val ∧ ⟨2, by omega⟩ < mkF2 v t q).card +
        ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦ c.val ≤ q.val ∧ mkF2 v t q < ⟨2, by omega⟩).card +
        ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦ q.val < j.val ∧ ⟨3, by omega⟩ < mkF3 v t c q).card +
        ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun q ↦ j.val ≤ q.val ∧ mkF3 v t c q < ⟨3, by omega⟩).card = _
    rw [h0, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b]
    omega
  -- Factor `hpeel_mem` and `hleft_inv`:
  have hpeel_mem : ∀ u ∈ lowerInterval (alphaPerm k), peel u ∈ T := by
    intro u hu
    have hsub : invSet u ⊆ invSet (alphaPerm k) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 5), a < b →
        (a, b) ∉ invSet (alphaPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    rcases hpeel_spec u (hh0pos_of_low u hu) with ⟨hj_eq, hc_eq, h0_eq, h1_eq, hv_eq⟩
    set v := (peel u).1
    set t := (peel u).2.1
    set c := (peel u).2.2.1
    set j := (peel u).2.2.2
    have hsymmLift : ∀ x : Fin (2 * k + 1),
        u.symm (liftAlphaVal x) =
          j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove (v.symm x)))) := by
      intro x
      have := hv_eq (v.symm x); rw [v.apply_symm_apply] at this
      exact u.injective (by rw [u.apply_symm_apply, this])
    have hv_low : v ∈ lowerInterval (spiralPerm k) := by
      rw [mem_lowerInterval]
      intro ⟨x, y⟩ hxy
      rw [mem_invSet_mk] at hxy
      rw [← mem_invSet_alphaPerm_liftAlphaVal]
      apply hsub
      rw [mem_invSet_mk]
      refine ⟨liftAlphaVal_strictMono.mpr hxy.1, ?_⟩
      rw [hsymmLift x, hsymmLift y]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
        (Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr hxy.2)))
    -- `(1, 4) ∉ invSet (alphaPerm k)` → `pos(1) < pos(4)` → `t < t.succAbove (v.symm 0)` → `t.val ≤ (v.symm 0).val`!
    have htv : t.val ≤ (v.symm ⟨0, by omega⟩).val := by
      have h14 : u.symm ⟨1, by omega⟩ < u.symm ⟨4, by omega⟩ := by
        apply hnot_inv ⟨1, by omega⟩ ⟨4, by omega⟩ (Fin.lt_def.mpr (by simp))
        rw [mem_invSet_alphaPerm]; rintro ⟨_, h⟩
        change (1 = 0 ∧ _) ∨ (1 = 1 ∧ (4 = 2 ∨ 5 ≤ 4 ∧ _)) ∨ 1 = 3 ∨ (1 = 4 ∧ _) ∨ (6 ≤ 1 ∧ _) at h; omega
      have hlift0 : liftAlphaVal (k := k) ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
      rw [← h1_eq, ← hlift0, hsymmLift] at h14
      exact (lt_succAbove_iff t (v.symm ⟨0, by omega⟩)).mp
        (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp
          (Fin.succAbove_lt_succAbove_iff.mp h14)))
    -- `(2, b) ∉ invSet (alphaPerm k)` for EVERY `b ≥ 4`, so `c < c.succAbove ((0 : Fin _).succAbove (t.succAbove 0))`!
    have hct : c.val ≤ (if t.val = 0 then 2 else 1) := by
      have h2core : ∀ p : Fin (2 * k + 1), c.val ≤ ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove p)).val := by
        intro p
        have h2b : u.symm ⟨2, by omega⟩ < u.symm (liftAlphaVal (v p)) := by
          apply hnot_inv ⟨2, by omega⟩ (liftAlphaVal (v p)) (Fin.lt_def.mpr (by simp [liftAlphaVal_val]))
          rw [mem_invSet_alphaPerm]; rintro ⟨_, h⟩
          change (2 = 0 ∧ _) ∨ (2 = 1 ∧ _) ∨ 2 = 3 ∨ (2 = 4 ∧ _) ∨ (6 ≤ 2 ∧ _) at h; omega
        rw [← hc_eq, hsymmLift (v p), v.symm_apply_apply] at h2b
        exact (lt_succAbove_iff c _).mp (Fin.succAbove_lt_succAbove_iff.mp h2b)
      have hbound0 := h2core ⟨0, by omega⟩
      by_cases ht0 : t.val = 0
      · simp only [ht0, ↓reduceIte]
        have hval : ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove ⟨0, by omega⟩)).val = 2 := by
          have ht_eq0 : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_eq0]; simp [Fin.succAbove]
        omega
      · simp only [ht0, ↓reduceIte]
        have hval : ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove ⟨0, by omega⟩)).val = 1 := by
          have h1 : (t.succAbove ⟨0, by omega⟩).val = 0 := by
            rw [Fin.succAbove]; split_ifs with hlt
            · rfl
            · exfalso; apply hlt; exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
          have h0s : (⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove ⟨0, by omega⟩) =
              (t.succAbove ⟨0, by omega⟩).succ := by
            rw [Fin.succAbove]; simp
          rw [h0s, Fin.val_succ, h1]
        omega
    -- `(0, 3), (1, 3), (2, 3) ∉ invSet (alphaPerm k)` → `pos(0), pos(1), pos(2) < j` → `t.val + 3 ≤ j.val`!
    have htj : t.val + 3 ≤ j.val := by
      have h13 : u.symm ⟨1, by omega⟩ < u.symm ⟨3, by omega⟩ := by
        apply hnot_inv ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.lt_def.mpr (by simp))
        rw [mem_invSet_alphaPerm]; rintro ⟨_, h⟩
        change (1 = 0 ∧ _) ∨ (1 = 1 ∧ (3 = 2 ∨ 5 ≤ 3 ∧ _)) ∨ 1 = 3 ∨ (1 = 4 ∧ _) ∨ (6 ≤ 1 ∧ _) at h; omega
      have h23 : u.symm ⟨2, by omega⟩ < u.symm ⟨3, by omega⟩ := by
        apply hnot_inv ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.lt_def.mpr (by simp))
        rw [mem_invSet_alphaPerm]; rintro ⟨_, h⟩
        change (2 = 0 ∧ _) ∨ (2 = 1 ∧ _) ∨ 2 = 3 ∨ (2 = 4 ∧ _) ∨ (6 ≤ 2 ∧ _) at h; omega
      rw [← h1_eq, ← hj_eq] at h13
      rw [← hc_eq, ← hj_eq] at h23
      have h13' := (succAbove_lt_iff j _).mp h13
      have h23' := (succAbove_lt_iff j c).mp h23
      have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t).val = t.val + 1 := by simp [Fin.succAbove]
      by_cases ht0 : t.val = 0
      · simp only [ht0, ↓reduceIte] at hct
        by_cases hc2 : c.val = 2
        · omega
        · have hcv : (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)).val = 2 := by
            rw [Fin.succAbove]; split_ifs with hlt
            · exfalso; have := Fin.lt_def.mp hlt; dsimp only [Fin.val_castSucc] at this; omega
            · simp [ht0]
          omega
      · simp only [ht0, ↓reduceIte] at hct
        have hcv : (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)).val = t.val + 2 := by
          rw [Fin.succAbove]; split_ifs with hlt
          · exfalso; have := Fin.lt_def.mp hlt; dsimp only [Fin.val_castSucc] at this; omega
          · simp
        omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, htv, hct, htj⟩
  have hleft_inv : ∀ u ∈ lowerInterval (alphaPerm k), mkPerm (peel u) = u := by
    intro u hu
    rcases hpeel_spec u (hh0pos_of_low u hu) with ⟨hj_eq, hc_eq, h0_eq, h1_eq, hv_eq⟩
    apply Equiv.Perm.ext; intro p
    change insertFin (peel u).2.2.2 ⟨3, by omega⟩ (mkF3 (peel u).1 (peel u).2.1 (peel u).2.2.1) p = u p
    by_cases hp : p = (peel u).2.2.2
    · rw [hp, insertFin_apply_same, hj_eq, u.apply_symm_apply]
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hp
      rw [← hq, insertFin_apply_succAbove]
      by_cases hqc : q = (peel u).2.2.1
      · rw [hqc]; simp only [mkF3, insertFin_apply_same]; rw [hc_eq, u.apply_symm_apply]
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqc
        rw [← hr]; simp only [mkF3, insertFin_apply_succAbove]
        by_cases hr0 : r = ⟨0, by omega⟩
        · rw [hr0]; simp only [mkF2, insertFin_apply_same]; rw [h0_eq, u.apply_symm_apply]
        · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hr0
          rw [← hs]; change insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 (peel u).1 (peel u).2.1)
            ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove s) = _
          rw [insertFin_apply_succAbove]
          by_cases hst : s = (peel u).2.1
          · rw [hst]; simp only [mkF1, insertFin_apply_same]; rw [h1_eq, u.apply_symm_apply]
          · obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hst
            rw [← hw]; simp only [mkF1, insertFin_apply_succAbove]; exact hv_eq w
  -- Biject `lowerInterval (alphaPerm k)` with `T`!
  have hbij_sum :
      rankGenLower (alphaPerm k) =
        ∑ x ∈ T, (Polynomial.X : Polynomial ℤ) ^
          (length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3)) := by
    rw [rankGenLower]
    refine Finset.sum_nbij' peel mkPerm hpeel_mem ?_ hleft_inv ?_ ?_
    · -- `mkPerm` maps `T` into `lowerInterval (alphaPerm k)`
      rintro ⟨v, t, c, j⟩ hx
      rcases Finset.mem_filter.mp hx with ⟨hx_mem, htv, hct, htj⟩
      dsimp only at htv hct htj
      have hv_low : v ∈ lowerInterval (spiralPerm k) := (Finset.mem_product.mp hx_mem).1
      have hv_sub : invSet v ⊆ invSet (spiralPerm k) := mem_lowerInterval.mp hv_low
      rw [mem_lowerInterval]
      intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab
      rw [mem_invSet_alphaPerm]
      refine ⟨hab.1, ?_⟩
      have hsymm3 : (mkPerm (v, t, c, j)).symm ⟨3, by omega⟩ = j := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨3, by omega⟩ = mkFun (v, t, c, j) j
        simp [mkFun, insertFin_apply_same]
      have hsymm2 : (mkPerm (v, t, c, j)).symm ⟨2, by omega⟩ = j.succAbove c := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨2, by omega⟩ = mkFun (v, t, c, j) (j.succAbove c)
        simp [mkFun, mkF3, insertFin_apply_succAbove, insertFin_apply_same]
      have hsymm0 : (mkPerm (v, t, c, j)).symm ⟨0, by omega⟩ = j.succAbove (c.succAbove ⟨0, by omega⟩) := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨0, by omega⟩ = insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩ (mkF2 v t))
          (j.succAbove (c.succAbove ⟨0, by omega⟩))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
        exact (insertFin_apply_same _ _ _).symm
      have hsymm1 : (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ =
          j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)) := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨1, by omega⟩ = insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩
          (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)))
          (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove]
        exact (insertFin_apply_same _ _ _).symm
      have hsymmLift : ∀ x : Fin (2 * k + 1),
          (mkPerm (v, t, c, j)).symm (liftAlphaVal x) =
            j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove (v.symm x)))) := by
        intro x
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change liftAlphaVal x = insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩
          (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (insertFin t ⟨1, by omega⟩ (fun p ↦ liftAlphaVal (v p)))))
          (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove (v.symm x)))))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove,
          insertFin_apply_succAbove, v.apply_symm_apply]
      -- Key ordering inequalities: `pos(0), pos(1), pos(2) < pos(3)`, `pos(0) < pos(1) < pos(4)`, `pos(2) < pos(core)`!
      have hpos0_lt_3 : (mkPerm (v, t, c, j)).symm ⟨0, by omega⟩ < (mkPerm (v, t, c, j)).symm ⟨3, by omega⟩ := by
        rw [hsymm0, hsymm3]; apply (succAbove_lt_iff j _).mpr
        have : (c.succAbove ⟨0, by omega⟩).val ≤ 1 := by
          simp only [Fin.succAbove]; split_ifs <;> simp
        omega
      have hpos1_lt_3 : (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ < (mkPerm (v, t, c, j)).symm ⟨3, by omega⟩ := by
        rw [hsymm1, hsymm3]; apply (succAbove_lt_iff j _).mpr
        have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t).val = t.val + 1 := by simp [Fin.succAbove]
        have : (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)).val ≤ t.val + 2 := by
          simp only [Fin.succAbove]; split_ifs <;> dsimp <;> omega
        omega
      have hpos2_lt_3 : (mkPerm (v, t, c, j)).symm ⟨2, by omega⟩ < (mkPerm (v, t, c, j)).symm ⟨3, by omega⟩ := by
        rw [hsymm2, hsymm3]; apply (succAbove_lt_iff j c).mpr
        split_ifs at hct <;> omega
      have hpos0_lt_1 : (mkPerm (v, t, c, j)).symm ⟨0, by omega⟩ < (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ := by
        rw [hsymm0, hsymm1]
        exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
          ((lt_succAbove_iff _ _).mpr (by dsimp; omega)))
      have hpos0_lt_core : ∀ x, (mkPerm (v, t, c, j)).symm ⟨0, by omega⟩ < (mkPerm (v, t, c, j)).symm (liftAlphaVal x) := by
        intro x; rw [hsymm0, hsymmLift]
        exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
          ((lt_succAbove_iff _ _).mpr (by dsimp; omega)))
      have hpos2_lt_core : ∀ x, (mkPerm (v, t, c, j)).symm ⟨2, by omega⟩ < (mkPerm (v, t, c, j)).symm (liftAlphaVal x) := by
        intro x; rw [hsymm2, hsymmLift]
        apply Fin.succAbove_lt_succAbove_iff.mpr
        apply (lt_succAbove_iff c _).mpr
        have hval : ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove (v.symm x))).val =
            (t.succAbove (v.symm x)).val + 1 := by simp [Fin.succAbove]
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte] at hct
          have ht_eq0 : t = ⟨0, by omega⟩ := Fin.ext ht0
          have hv1 : 1 ≤ (t.succAbove (v.symm x)).val := by rw [ht_eq0]; simp [Fin.succAbove]
          omega
        · simp only [ht0, ↓reduceIte] at hct
          omega
      have hpos1_lt_4 : (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ < (mkPerm (v, t, c, j)).symm ⟨4, by omega⟩ := by
        have hlift0 : liftAlphaVal (k := k) ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
        rw [hsymm1, ← hlift0, hsymmLift]
        exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
          (Fin.succAbove_lt_succAbove_iff.mpr ((lt_succAbove_iff t _).mpr htv)))
      -- Now case split on `a`:
      by_cases ha0 : a.val = 0
      · left; refine ⟨ha0, ?_⟩
        have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        by_cases hb2 : b.val = 2
        · exact hb2
        · exfalso
          have hlt := hab.2; rw [ha_eq] at hlt
          by_cases hb1 : b.val = 1
          · rw [show b = ⟨1, by omega⟩ from Fin.ext hb1] at hlt; exact lt_asymm hlt hpos0_lt_1
          · by_cases hb3 : b.val = 3
            · rw [show b = ⟨3, by omega⟩ from Fin.ext hb3] at hlt; exact lt_asymm hlt hpos0_lt_3
            · obtain ⟨y, hy⟩ := exists_liftAlphaVal_of_ge_four (v := b) (by have := Fin.lt_def.mp hab.1; omega)
              rw [← hy] at hlt; exact lt_asymm hlt (hpos0_lt_core y)
      · by_cases ha1 : a.val = 1
        · right; left; refine ⟨ha1, ?_⟩
          have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
          by_cases hb2 : b.val = 2
          · exact Or.inl hb2
          · by_cases hb3 : b.val = 3
            · exfalso; have hlt := hab.2
              rw [ha_eq, show b = ⟨3, by omega⟩ from Fin.ext hb3] at hlt
              exact lt_asymm hlt hpos1_lt_3
            · by_cases hb4 : b.val = 4
              · exfalso; have hlt := hab.2
                rw [ha_eq, show b = ⟨4, by omega⟩ from Fin.ext hb4] at hlt
                exact lt_asymm hlt hpos1_lt_4
              · right
                have hb5 : 5 ≤ b.val := by have := Fin.lt_def.mp hab.1; omega
                refine ⟨hb5, ?_⟩
                by_contra hnotodd
                obtain ⟨y, hy⟩ := exists_liftAlphaVal_of_ge_four (v := b) (by omega)
                have hy_val : y.val = b.val - 4 := by have := congrArg Fin.val hy; simp [liftAlphaVal_val] at this; omega
                have hnot_sp : (⟨0, by omega⟩, y) ∉ invSet (spiralPerm k) := by
                  rw [mem_invSet_spiralPerm]; rintro ⟨_, h⟩; dsimp at h; omega
                have hnot_v : (⟨0, by omega⟩, y) ∉ invSet v := fun h ↦ hnot_sp (hv_sub h)
                rw [mem_invSet_mk] at hnot_v
                have hv0y : v.symm ⟨0, by omega⟩ < v.symm y := by
                  have hle := not_lt.mp fun hlt ↦ hnot_v ⟨Fin.lt_def.mpr (by dsimp; omega), hlt⟩
                  exact lt_of_le_of_ne hle (v.symm.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))))
                have hpos4_b : (mkPerm (v, t, c, j)).symm ⟨4, by omega⟩ < (mkPerm (v, t, c, j)).symm b := by
                  have hlift0 : liftAlphaVal (k := k) ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
                  rw [← hlift0, ← hy, hsymmLift, hsymmLift]
                  exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
                    (Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr hv0y)))
                have hlt := hab.2; rw [ha_eq] at hlt
                exact lt_asymm hlt (lt_trans hpos1_lt_4 hpos4_b)
        · by_cases ha2 : a.val = 2
          · exfalso
            have hlt := hab.2; rw [show a = ⟨2, by omega⟩ from Fin.ext ha2] at hlt
            by_cases hb3 : b.val = 3
            · rw [show b = ⟨3, by omega⟩ from Fin.ext hb3] at hlt; exact lt_asymm hlt hpos2_lt_3
            · obtain ⟨y, hy⟩ := exists_liftAlphaVal_of_ge_four (v := b) (by have := Fin.lt_def.mp hab.1; omega)
              rw [← hy] at hlt; exact lt_asymm hlt (hpos2_lt_core y)
          · by_cases ha3 : a.val = 3
            · exact Or.inr (Or.inr (Or.inl ha3))
            · -- Both `a, b ≥ 4`!
              obtain ⟨x, hx⟩ := exists_liftAlphaVal_of_ge_four (v := a) (by omega)
              obtain ⟨y, hy⟩ := exists_liftAlphaVal_of_ge_four (v := b) (by have := Fin.lt_def.mp hab.1; omega)
              have hxy_inv : (x, y) ∈ invSet v := by
                rw [mem_invSet_mk]
                refine ⟨liftAlphaVal_strictMono.mp (by rw [hx, hy]; exact hab.1), ?_⟩
                have hlt := hab.2; rw [← hx, ← hy, hsymmLift, hsymmLift] at hlt
                exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp
                  (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hlt)))
              have hxy_sp := hv_sub hxy_inv
              have halp := (mem_invSet_alphaPerm_liftAlphaVal k x y).mpr hxy_sp
              rw [hx, hy, mem_invSet_alphaPerm] at halp
              exact halp.2
    · -- right inverse: `peel (mkPerm x) = x`
      rintro ⟨v, t, c, j⟩ _
      have hsymm3 : (mkPerm (v, t, c, j)).symm ⟨3, by omega⟩ = j := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨3, by omega⟩ = mkFun (v, t, c, j) j
        simp [mkFun, insertFin_apply_same]
      have hsymm2 : (mkPerm (v, t, c, j)).symm ⟨2, by omega⟩ = j.succAbove c := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨2, by omega⟩ = mkFun (v, t, c, j) (j.succAbove c)
        simp [mkFun, mkF3, insertFin_apply_succAbove, insertFin_apply_same]
      have hsymm1 : (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ =
          j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)) := by
        apply (mkPerm (v, t, c, j)).injective
        rw [(mkPerm (v, t, c, j)).apply_symm_apply]
        change ⟨1, by omega⟩ = insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩
          (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (mkF1 v t)))
          (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove]
        exact (insertFin_apply_same _ _ _).symm
      have hh0pos : ∀ q : Fin (2 * k + 4),
          removeFin ((mkPerm (v, t, c, j)).symm ⟨3, by omega⟩) (mkPerm (v, t, c, j)) q = ⟨2, by omega⟩ →
          removeFin q (removeFin ((mkPerm (v, t, c, j)).symm ⟨3, by omega⟩) (mkPerm (v, t, c, j))) ⟨0, by omega⟩ =
            ⟨0, by omega⟩ := by
        intro q hq
        rw [hsymm3] at hq ⊢
        have hqc : q = c := by
          apply Fin.succAbove_right_injective (p := j)
          rw [← hsymm2]
          apply (mkPerm (v, t, c, j)).injective
          rw [(mkPerm (v, t, c, j)).apply_symm_apply]
          exact hq
        rw [hqc]
        change insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩ (mkF2 v t))
          (j.succAbove (c.succAbove ⟨0, by omega⟩)) = ⟨0, by omega⟩
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
        exact insertFin_apply_same _ _ _
      rcases hpeel_spec (mkPerm (v, t, c, j)) hh0pos with ⟨hj_eq, hc_eq, _, ht_eq, hv_eq⟩
      have hj' : (peel (mkPerm (v, t, c, j))).2.2.2 = j := by rw [hj_eq, hsymm3]
      have hc' : (peel (mkPerm (v, t, c, j))).2.2.1 = c := by
        apply Fin.succAbove_right_injective (p := j)
        calc j.succAbove (peel (mkPerm (v, t, c, j))).2.2.1
            = (peel (mkPerm (v, t, c, j))).2.2.2.succAbove (peel (mkPerm (v, t, c, j))).2.2.1 := by rw [hj']
          _ = (mkPerm (v, t, c, j)).symm ⟨2, by omega⟩ := hc_eq
          _ = j.succAbove c := hsymm2
      have ht' : (peel (mkPerm (v, t, c, j))).2.1 = t := by
        apply Fin.succAbove_right_injective (p := (⟨0, by omega⟩ : Fin (2 * k + 3)))
        apply Fin.succAbove_right_injective (p := c)
        apply Fin.succAbove_right_injective (p := j)
        calc j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (peel (mkPerm (v, t, c, j))).2.1))
            = (peel (mkPerm (v, t, c, j))).2.2.2.succAbove ((peel (mkPerm (v, t, c, j))).2.2.1.succAbove
                ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (peel (mkPerm (v, t, c, j))).2.1)) := by
                  rw [hj', hc']
          _ = (mkPerm (v, t, c, j)).symm ⟨1, by omega⟩ := ht_eq
          _ = j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove t)) := hsymm1
      have hv' : (peel (mkPerm (v, t, c, j))).1 = v := by
        apply Equiv.Perm.ext; intro p
        apply liftAlphaVal_injective
        rw [hv_eq p, hj', hc', ht']
        change insertFin j ⟨3, by omega⟩ (insertFin c ⟨2, by omega⟩
          (insertFin ⟨0, by omega⟩ ⟨0, by omega⟩ (insertFin t ⟨1, by omega⟩ (fun q ↦ liftAlphaVal (v q)))))
          (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 3)).succAbove (t.succAbove p)))) =
          liftAlphaVal (v p)
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove,
          insertFin_apply_succAbove]
      exact Prod.ext hv' (Prod.ext ht' (Prod.ext hc' hj'))
    · -- weight match
      intro u hu
      conv_lhs => rw [← hleft_inv u hu]
      rw [hmkPerm_length (peel u) (hpeel_mem u hu)]
  exact hbij_sum

/-- Exact rank generating polynomial of `alphaPerm k` for EVERY `k : ℕ`:
$$F(\Lambda_{\alpha_k}, q) = [2]_q \prod_{j=0}^{k} [2j+3]_q
  = [2]_q [3]_q [5]_q \cdots [2k+3]_q.$$ -/
public theorem rankGenLower_alphaPerm (k : ℕ) :
    rankGenLower (alphaPerm k) =
      qInt 2 * ∏ j ∈ Finset.range (k + 1), qInt (2 * j + 3) := by
  classical
  rw [← alphaSum_eq_prod_qInt k, rankGenLower_alphaPerm_eq_sum k]
  let T := alphaIndexSet k
  -- Evaluate the sum over `T` grouped by `v ∈ lowerInterval (spiralPerm k)`:
  have hT_sum :
      (∑ x ∈ T, (Polynomial.X : Polynomial ℤ) ^
          (length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3))) =
      ∑ v ∈ lowerInterval (spiralPerm k),
        (Polynomial.X : Polynomial ℤ) ^ length v *
          (qInt 3 * qInt (2 * k + 2) +
            qInt 2 * ∑ t ∈ Finset.Icc 1 (v.symm ⟨0, by omega⟩).val,
              Polynomial.X ^ (2 * t + 1) * qInt (2 * k + 2 - t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := lowerInterval (spiralPerm k))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      set r := (v.symm ⟨0, by omega⟩).val
      have hr_le : r ≤ k := posZero_le_of_mem_lowerInterval_spiralPerm hv
      -- Group fiber over `v` by `t = x.2.1` (`t.val ≤ r`)!
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ x.2.1)
        (t := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun t ↦ t.val ≤ r)]
      · -- For each fixed `t` with `t.val ≤ r`, sum over `(c, j)`!
        have hfib_t : ∀ t ∈ (Finset.univ : Finset (Fin (2 * k + 2))).filter (fun t ↦ t.val ≤ r),
            (∑ x ∈ (T.filter (fun x ↦ x.1 = v)).filter (fun x ↦ x.2.1 = t),
                (Polynomial.X : Polynomial ℤ) ^
                  (length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3))) =
            (Polynomial.X : Polynomial ℤ) ^ length v *
              (if t.val = 0 then qInt 3 * qInt (2 * k + 2)
               else qInt 2 * (Polynomial.X ^ (2 * t.val + 1) * qInt (2 * k + 2 - t.val))) := by
          intro t ht
          have ht_le : t.val ≤ r := (Finset.mem_filter.mp ht).2
          -- Fiber over `(v, t)` factors into independent sums over `c` and `j`!
          have hcj :
              (∑ x ∈ (T.filter (fun x ↦ x.1 = v)).filter (fun x ↦ x.2.1 = t),
                  (Polynomial.X : Polynomial ℤ) ^
                    (length x.1 + x.2.1.val + (2 - x.2.2.1.val) + (x.2.2.2.val - 3))) =
              (Polynomial.X : Polynomial ℤ) ^ (length v + t.val) *
                (∑ c ∈ (Finset.univ : Finset (Fin (2 * k + 4))).filter
                    (fun c ↦ c.val ≤ if t.val = 0 then 2 else 1),
                  (Polynomial.X : Polynomial ℤ) ^ (2 - c.val)) *
                (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 5))).filter (fun j ↦ t.val + 3 ≤ j.val),
                  (Polynomial.X : Polynomial ℤ) ^ (j.val - 3)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ x.2.2.1)
              (t := (Finset.univ : Finset (Fin (2 * k + 4))).filter fun c ↦ c.val ≤ if t.val = 0 then 2 else 1)]
            · conv_rhs => arg 1; rw [Finset.mul_sum]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              have hc_le : c.val ≤ if t.val = 0 then 2 else 1 := (Finset.mem_filter.mp hc).2
              rw [Finset.mul_sum]
              refine Finset.sum_nbij' (fun x ↦ x.2.2.2) (fun j ↦ (v, t, c, j)) ?_ ?_ ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxt, _⟩
                rcases Finset.mem_filter.mp hxt with ⟨hxv, rfl⟩
                rcases Finset.mem_filter.mp hxv with ⟨hxT, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxT).2.2.2⟩
              · intro j hj
                have hj_ge : t.val + 3 ≤ j.val := (Finset.mem_filter.mp hj).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ _,
                    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩,
                   ht_le, hc_le, hj_ge⟩, rfl⟩, rfl⟩, rfl⟩
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxt, hxc⟩
                rcases Finset.mem_filter.mp hxt with ⟨hxv, hxt'⟩
                rcases Finset.mem_filter.mp hxv with ⟨_, hxv'⟩
                rcases x with ⟨x1, x21, x221, x222⟩
                dsimp only at hxv' hxt' hxc ⊢; rw [hxv', hxt', hxc]
              · intro j _; rfl
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxt, hxc⟩
                rcases Finset.mem_filter.mp hxt with ⟨hxv, hxt'⟩
                rcases Finset.mem_filter.mp hxv with ⟨_, hxv'⟩
                rw [hxv', hxt', hxc, pow_add, pow_add]
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxv, rfl⟩
              rcases Finset.mem_filter.mp hxv with ⟨hxT, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxT).2.2.1⟩
          -- Evaluate the `j`-sum = `X^t.val * qInt (2*k + 2 - t.val)`:
          have hsum_j :
              (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 5))).filter (fun j ↦ t.val + 3 ≤ j.val),
                  (Polynomial.X : Polynomial ℤ) ^ (j.val - 3)) =
              Polynomial.X ^ t.val * qInt (2 * k + 2 - t.val) := by
            rw [qInt, Finset.mul_sum]
            refine Finset.sum_nbij'
              (fun j ↦ j.val - (t.val + 3))
              (fun a ↦ ⟨min (t.val + 3 + a) (2 * k + 4), by omega⟩) ?_ ?_ ?_ ?_ ?_
            · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
              exact Finset.mem_range.mpr (by omega)
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
            · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
              apply Fin.ext; dsimp; omega
            · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
            · intro j hj; have := (Finset.mem_filter.mp hj).2
              rw [← pow_add]; congr 1; omega
          rw [hcj, hsum_j]
          by_cases ht0 : t.val = 0
          · -- `c ∈ {0, 1, 2}` → `∑ X^(2 - c) = qInt 3`!
            have hsum_c :
                (∑ c ∈ (Finset.univ : Finset (Fin (2 * k + 4))).filter
                    (fun c ↦ c.val ≤ if t.val = 0 then 2 else 1),
                  (Polynomial.X : Polynomial ℤ) ^ (2 - c.val)) = qInt 3 := by
              rw [qInt]
              refine Finset.sum_nbij' (fun c ↦ 2 - c.val)
                (fun a ↦ ⟨min (2 - a) (2 * k + 3), by omega⟩) ?_ ?_ ?_ ?_ ?_
              · intro c hc; have := (Finset.mem_filter.mp hc).2; simp only [ht0, ↓reduceIte] at this
                exact Finset.mem_range.mpr (by omega)
              · intro a ha; rw [Finset.mem_range] at ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [ht0, ↓reduceIte]; omega⟩
              · intro c hc; have := (Finset.mem_filter.mp hc).2; simp only [ht0, ↓reduceIte] at this
                apply Fin.ext; dsimp; omega
              · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
              · intro c _; rfl
            rw [hsum_c]; simp only [ht0, ↓reduceIte, add_zero, pow_zero, one_mul, Nat.sub_zero]; ring
          · -- `c ∈ {0, 1}` → `∑ X^(2 - c) = X * qInt 2`!
            have hsum_c :
                (∑ c ∈ (Finset.univ : Finset (Fin (2 * k + 4))).filter
                    (fun c ↦ c.val ≤ if t.val = 0 then 2 else 1),
                  (Polynomial.X : Polynomial ℤ) ^ (2 - c.val)) = Polynomial.X * qInt 2 := by
              rw [qInt, Finset.mul_sum]
              refine Finset.sum_nbij' (fun c ↦ 1 - c.val)
                (fun a ↦ ⟨min (1 - a) (2 * k + 3), by omega⟩) ?_ ?_ ?_ ?_ ?_
              · intro c hc; have := (Finset.mem_filter.mp hc).2; simp only [ht0, ↓reduceIte] at this
                exact Finset.mem_range.mpr (by omega)
              · intro a ha; rw [Finset.mem_range] at ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [ht0, ↓reduceIte]; omega⟩
              · intro c hc; have := (Finset.mem_filter.mp hc).2; simp only [ht0, ↓reduceIte] at this
                apply Fin.ext; dsimp; omega
              · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
              · intro c hc; have := (Finset.mem_filter.mp hc).2; simp only [ht0, ↓reduceIte] at this
                rw [← pow_succ']; congr 1; omega
            rw [hsum_c]; simp only [ht0, ↓reduceIte]
            have hpow : (Polynomial.X : Polynomial ℤ) ^ (length v + t.val) * Polynomial.X * Polynomial.X ^ t.val =
                Polynomial.X ^ length v * Polynomial.X ^ (2 * t.val + 1) := by
              rw [pow_add, ← pow_add, ← pow_succ]; ring
            linear_combination qInt 2 * qInt (2 * k + 2 - t.val) * hpow
        rw [Finset.sum_congr rfl hfib_t, ← Finset.mul_sum]
        congr 1
        -- Split `t = 0` from `1 ≤ t ≤ r`!
        let S := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun t ↦ t.val ≤ r
        have h0mem : (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        rw [← Finset.add_sum_erase S _ h0mem]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun t ↦ t.val) (fun a ↦ ⟨min a (2 * k + 1), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_erase.mp ht with ⟨hne0, hmem⟩
          have htpos : t.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          have htle : t.val ≤ r := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_Icc.mpr ⟨by omega, htle⟩
        · intro a ha
          rcases Finset.mem_Icc.mp ha with ⟨ha1, har⟩
          refine Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        · intro t _; apply Fin.ext; dsimp; have := t.isLt; omega
        · intro a ha; rcases Finset.mem_Icc.mp ha with ⟨_, har⟩; dsimp; omega
        · intro t ht
          have htne : t.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
          simp only [htne, ↓reduceIte]
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxT, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxT).2.1⟩
    · intro x hx; exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [hT_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Perm (Fin (2 * k + 1)) ↦ (v.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← rankGenLower_spiralPerm_posZero_eq k r (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  · intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_spiralPerm hv))

/-! ## Section 4: Positive memberships (`26(b)`, `26(c)`, `26(a)`, Unimodality) -/

/-- `alphaPerm k` belongs to Problem **26(b)** (`F(Λ_{α_k}, q) ∣ [2k+5]!_q`) for every `k : ℕ`. -/
public theorem dividesQFact_alphaPerm (k : ℕ) : DividesQFact (alphaPerm k) := by
  rw [DividesQFact, rankGenLower_alphaPerm]
  have hodd_dvd : qInt 2 * (∏ j ∈ Finset.range (k + 1), qInt (2 * j + 3)) ∣ qFact (2 * k + 3) := by
    induction k with
    | zero =>
      simp only [Finset.prod_range_one, mul_zero, zero_add]
      have h3 : qFact 3 = qInt 1 * qInt 2 * qInt 3 := by simp [qFact]
      rw [h3]; exact ⟨qInt 1, by ring⟩
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hq : qFact (2 * (m + 1) + 3) =
          qFact (2 * m + 3) * qInt (2 * m + 4) * qInt (2 * m + 5) := by
        have h1 : 2 * (m + 1) + 3 = (2 * m + 3) + 1 + 1 := by omega
        rw [h1, qFact, qFact]
      rw [hq]
      rcases ih with ⟨c, hc⟩
      have hmul : qInt 2 * ((∏ j ∈ Finset.range (m + 1), qInt (2 * j + 3)) * qInt (2 * (m + 1) + 3)) =
          (qInt 2 * ∏ j ∈ Finset.range (m + 1), qInt (2 * j + 3)) * qInt (2 * m + 5) := by
        rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega, mul_assoc]
      rw [hmul]
      refine ⟨c * qInt (2 * m + 4), ?_⟩
      rw [hc]; ring
  have hq : qFact (2 * k + 5) = qFact (2 * k + 3) * qInt (2 * k + 4) * qInt (2 * k + 5) := by
    have h1 : 2 * k + 5 = (2 * k + 3) + 1 + 1 := by omega
    rw [h1, qFact, qFact]
  rw [hq]
  rcases hodd_dvd with ⟨c, hc⟩
  refine ⟨c * qInt (2 * k + 4) * qInt (2 * k + 5), ?_⟩
  rw [hc]; ring

/-- `alphaPerm k` belongs to Problem **26(c)** (`IsCyclotomicProduct`) for every `k : ℕ`. -/
public theorem isCyclotomicProduct_alphaPerm (k : ℕ) :
    IsCyclotomicProduct (rankGenLower (alphaPerm k)) :=
  isCyclotomicProduct_of_dividesQFact (dividesQFact_alphaPerm k)

/-- `alphaPerm k` belongs to Problem **26(a)** (`IsRankSymmetric`) for every `k : ℕ`. -/
public theorem isRankSymmetric_alphaPerm (k : ℕ) : IsRankSymmetric (alphaPerm k) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_alphaPerm k)

/-- `alphaPerm k` is **rank-symmetric AND rank-unimodal** for every `k : ℕ`. -/
public theorem isRankSymmetricUnimodal_alphaPerm (k : ℕ) :
    IsRankSymmetricUnimodal (alphaPerm k) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_alphaPerm]
  have h1 := symmetricUnimodalPoly_qInt (m := 2) (by omega)
  have h2 := symmetricUnimodalPoly_prod_qInt (Finset.range (k + 1)) (fun j ↦ 2 * j + 3)
    (fun _ _ ↦ by omega)
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) h2.2.2
    (nonnegPoly_qInt 2) h2.2.1 h1 h2.1

end WeakBruhat
