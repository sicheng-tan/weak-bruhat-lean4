/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily

/-!
# Infinite Even-Length Simple Non-Self-Dual Spiral Family `η_k ∈ S_{2k+4}` (`n = 8` Orbits #1 & #2)

This file introduces and completely analyzes the even-length simple non-self-dual permutation
family generalizing BOTH simple `26(b)` orbits in `S_8` (`25713864` and `27361485`):
$$\eta_k = (2,\; 5, 7, \dots, 2k+3,\; 1, 3,\; 2k+4, 2k+2, \dots, 6, 4) \in \mathfrak{S}_{2k+4}$$
for every `k : ℕ` (`k = 2` is `S_8` `26(b)` Orbit #1 `25713864`).

Main theorems proved with zero `sorry`, zero `native_decide`, standard axioms only:
* `rankGenLower_etaPerm`: exact closed-form rank generating polynomial via a 3-element
  `insertFin` peeling bijection onto `lowerInterval (spiralPerm k)` and `etaSum_eq_prod_qInt`:
  $$F(\Lambda_{\eta_k}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+3]_q
    = [3]_q [5]_q \cdots [2k+1]_q [2k+2]_q.$$
* `isSimple_etaPerm` (`k ≥ 1`), `not_involution_etaPerm` (`k ≥ 1`), `not_rcInvolution_etaPerm`
  (`k ≥ 2`), `not_isSelfDualLowerInterval_etaPerm` (`k ≥ 2`, via `adjPosDescentCount = k - 1 ≠ 0`).
* `dividesQFact_etaPerm` (**26(b)**), `isCyclotomicProduct_etaPerm` (**26(c)**),
  `isRankSymmetric_etaPerm` (**26(a)**), `isRankSymmetricUnimodal_etaPerm` (**Unimodal**).
* **Upgraded Flagship Theorem** (`exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven`):
  combining `SpiralFamily` (all odd `n ≥ 7`) and `EvenSpiralFamily` (all even `n ≥ 8`),
  for **EVERY `n ≥ 7`** (both odd AND even!), there exists a strictly simple, non-separable,
  non-involution, non-rc-involution, **non-self-dual** permutation `π ∈ S_n` satisfying
  **26(b), 26(c), 26(a), and Rank-Symmetric Unimodality**!
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Definition, inverse, and inversion set of `etaPerm k` -/

public def etaFunVal (k i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i ≤ k then 2 * i + 2
  else if i = k + 1 then 0
  else if i = k + 2 then 2
  else if i ≤ 2 * k + 2 then 2 * (2 * k + 2 - i) + 5
  else 3

public def etaInvVal (k v : ℕ) : ℕ :=
  if v = 0 then k + 1
  else if v = 1 then 0
  else if v = 2 then k + 2
  else if v = 3 then 2 * k + 3
  else if v % 2 = 0 then v / 2 - 1
  else 2 * k + 2 - (v - 5) / 2

/-- The infinite even-length simple permutation
`η_k = (2, 5, 7, ..., 2k+3, 1, 3, 2k+4, 2k+2, ..., 6, 4) ∈ S_{2k+4}`. -/
public def etaPerm (k : ℕ) : Perm (Fin (2 * k + 4)) where
  toFun i := ⟨etaFunVal k i.val, by have := i.isLt; unfold etaFunVal; split_ifs <;> omega⟩
  invFun v := ⟨etaInvVal k v.val, by have := v.isLt; unfold etaInvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; change etaInvVal k (etaFunVal k i.val) = i.val
    unfold etaFunVal; split_ifs <;> (unfold etaInvVal; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt
    ext; change etaFunVal k (etaInvVal k v.val) = v.val
    unfold etaInvVal; split_ifs <;> (unfold etaFunVal; split_ifs <;> first | contradiction | omega)

private lemma etaPerm_apply_val (k : ℕ) (i : Fin (2 * k + 4)) :
    (etaPerm k i).val =
      if i.val = 0 then 1
      else if i.val ≤ k then 2 * i.val + 2
      else if i.val = k + 1 then 0
      else if i.val = k + 2 then 2
      else if i.val ≤ 2 * k + 2 then 2 * (2 * k + 2 - i.val) + 5
      else 3 := rfl

private lemma etaPerm_symm_val (k : ℕ) (v : Fin (2 * k + 4)) :
    ((etaPerm k).symm v).val =
      if v.val = 0 then k + 1
      else if v.val = 1 then 0
      else if v.val = 2 then k + 2
      else if v.val = 3 then 2 * k + 3
      else if v.val % 2 = 0 then v.val / 2 - 1
      else 2 * k + 2 - (v.val - 5) / 2 := rfl

/-- Exact order-preserving value embedding `{0, ..., 2k} ↪ {0, ..., 2k+3}` skipping `0, 1, 3`:
`0 ↦ 2` and `x ≥ 1 ↦ x + 3`. -/
private def liftEtaVal {k : ℕ} (x : Fin (2 * k + 1)) : Fin (2 * k + 4) :=
  if x.val = 0 then ⟨2, by omega⟩ else ⟨x.val + 3, by have := x.isLt; omega⟩

private lemma liftEtaVal_val {k : ℕ} (x : Fin (2 * k + 1)) :
    (liftEtaVal x).val = if x.val = 0 then 2 else x.val + 3 := by
  unfold liftEtaVal; split_ifs <;> rfl

private lemma liftEtaVal_strictMono {k : ℕ} {x y : Fin (2 * k + 1)} :
    liftEtaVal x < liftEtaVal y ↔ x < y := by
  simp only [Fin.lt_def, liftEtaVal_val]
  split_ifs <;> omega

private lemma liftEtaVal_injective {k : ℕ} : Function.Injective (@liftEtaVal k) := by
  intro x y h
  have hv := congrArg Fin.val h
  simp only [liftEtaVal_val] at hv
  apply Fin.ext; split_ifs at hv <;> omega

private lemma liftEtaVal_ne_zero {k : ℕ} (x : Fin (2 * k + 1)) :
    liftEtaVal x ≠ ⟨0, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftEtaVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftEtaVal_ne_one {k : ℕ} (x : Fin (2 * k + 1)) :
    liftEtaVal x ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftEtaVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftEtaVal_ne_three {k : ℕ} (x : Fin (2 * k + 1)) :
    liftEtaVal x ≠ ⟨3, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftEtaVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma exists_liftEtaVal_of_ne {k : ℕ} {v : Fin (2 * k + 4)}
    (h0 : v ≠ ⟨0, by omega⟩) (h1 : v ≠ ⟨1, by omega⟩) (h3 : v ≠ ⟨3, by omega⟩) :
    ∃ x : Fin (2 * k + 1), liftEtaVal x = v := by
  have hv0 : v.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : v.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  have hv3 : v.val ≠ 3 := fun h ↦ h3 (Fin.ext h)
  have hvlt := v.isLt
  by_cases hv2 : v.val = 2
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftEtaVal_val, hv2])⟩
  · exact ⟨⟨v.val - 3, by omega⟩, Fin.ext (by
      simp only [liftEtaVal_val]
      simp only [show v.val - 3 ≠ 0 by omega, ↓reduceIte]; omega)⟩

/-- Exact characterization of the inversion set of `etaPerm k`. -/
public lemma mem_invSet_etaPerm (k : ℕ) (a b : Fin (2 * k + 4)) :
    (a, b) ∈ invSet (etaPerm k) ↔
      a < b ∧
        ((a.val = 0 ∧ (b.val = 1 ∨ (4 ≤ b.val ∧ b.val % 2 = 0))) ∨
         (a.val = 2 ∧ 4 ≤ b.val ∧ b.val % 2 = 0) ∨
         a.val = 3 ∨
         (5 ≤ a.val ∧ a.val % 2 = 1)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    have hplt := Fin.lt_def.mp hpos
    rw [etaPerm_symm_val, etaPerm_symm_val] at hplt
    split_ifs at hplt <;> omega
  · rintro ⟨hab, hcond⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, etaPerm_symm_val, etaPerm_symm_val]
    split_ifs <;> omega

/-- `liftEtaVal` is an exact order-embedding of `invSet (spiralPerm k)` into `invSet (etaPerm k)`. -/
private lemma mem_invSet_etaPerm_liftEtaVal (k : ℕ) (x y : Fin (2 * k + 1)) :
    (liftEtaVal x, liftEtaVal y) ∈ invSet (etaPerm k) ↔ (x, y) ∈ invSet (spiralPerm k) := by
  rw [mem_invSet_etaPerm, mem_invSet_spiralPerm, liftEtaVal_strictMono]
  simp only [liftEtaVal_val]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · rintro ⟨hxy, hcond⟩
    refine ⟨hxy, ?_⟩
    have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte, show y.val ≠ 0 by omega] at hcond
      omega
    · simp only [hx0, ↓reduceIte, show y.val ≠ 0 by omega] at hcond
      omega
  · rintro ⟨hxy, hcond⟩
    refine ⟨hxy, ?_⟩
    have hlt := Fin.lt_def.mp hxy
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte, show y.val ≠ 0 by omega]
      exact Or.inr (Or.inl ⟨trivial, by omega, by omega⟩)
    · simp only [hx0, ↓reduceIte, show y.val ≠ 0 by omega]
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-! ## Section 2: Structural non-triviality (simple, non-separable, non-inv, non-rc, non-self-dual) -/

/-- `etaPerm k` is **strictly simple** for every `k ≥ 1` (`n = 2k + 4 ≥ 6`). -/
public theorem isSimple_etaPerm {k : ℕ} (hk : 1 ≤ k) : IsSimple (etaPerm k) := by
  intro i j lo hij hj hlen hblock
  have hmem : ∀ (t : ℕ) (ht : t < 2 * k + 4),
      (i ≤ t ∧ t ≤ j) ↔
        (lo ≤ (etaPerm k ⟨t, ht⟩).val ∧ (etaPerm k ⟨t, ht⟩).val ≤ lo + (j - i)) :=
    fun t ht ↦ hblock ⟨t, ht⟩
  -- Values at key positions: pos `0 ↦ 1`, `1..k ↦ 4,6,...,2k+2`, `k+1 ↦ 0`, `k+2 ↦ 2`, `k+3..2k+2 ↦ 2k+3,...,5`, `2k+3 ↦ 3`.
  by_cases h0in : i ≤ k + 1 ∧ k + 1 ≤ j
  · -- Position `k + 1` has value `0`, so `lo = 0`!
    have h0 := (hmem (k + 1) (by omega)).mp h0in
    rw [etaPerm_apply_val] at h0
    simp only [show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k by omega, ↓reduceIte] at h0
    have hlo0 : lo = 0 := by omega
    subst hlo0
    -- Case 1: `i ≤ k` → position `k` has value `2k + 2`, so `j - i ≥ 2k + 2`.
    by_cases hik : i ≤ k
    · have hk_v := (hmem k (by omega)).mp ⟨hik, by omega⟩
      rw [etaPerm_apply_val] at hk_v
      simp only [show k ≠ 0 by omega, le_refl, ↓reduceIte] at hk_v
      -- Since `j - i + 1 < 2k + 4`, `j - i = 2k + 2`! So `(i, j) = (0, 2k+2)` or `(1, 2k+3)`.
      have hji : j - i = 2 * k + 2 := by omega
      -- Since `0 + (2k + 2) = 2k + 2`, value `1` (pos `0`) AND value `3` (pos `2k+3`) BOTH lie in `[0, 2k+2]`!
      have h1in := (hmem 0 (by omega)).mpr (by rw [etaPerm_apply_val]; simp; omega)
      have h3in := (hmem (2 * k + 3) (by omega)).mpr (by
        rw [etaPerm_apply_val]
        simp only [show 2 * k + 3 ≠ 0 by omega, show ¬ 2 * k + 3 ≤ k by omega,
          show 2 * k + 3 ≠ k + 1 by omega, show 2 * k + 3 ≠ k + 2 by omega,
          show ¬ 2 * k + 3 ≤ 2 * k + 2 by omega, ↓reduceIte]; omega)
      omega
    · -- `i = k + 1` and `j ≥ k + 2`, so value `2` (pos `k + 2`) is in `[i, j]` → `j - i ≥ 2` → value `1` (pos `0`) MUST be in `[i, j]`, contradicting `i = k + 1 > 0`!
      have h2 := (hmem (k + 2) (by omega)).mp ⟨by omega, by omega⟩
      rw [etaPerm_apply_val] at h2
      simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega,
        show k + 2 ≠ k + 1 by omega, ↓reduceIte] at h2
      have h1in := (hmem 0 (by omega)).mpr (by rw [etaPerm_apply_val]; simp; omega)
      omega
  · -- `k + 1 ∉ [i, j]`, so either `j ≤ k` or `k + 2 ≤ i`.
    by_cases hjk : j ≤ k
    · by_cases hi0 : i = 0
      · -- `i = 0`, `1 ≤ j ≤ k`: `eta 0 = 1`, `eta 1 = 4` → `lo ≤ 1` and `4 ≤ lo + j` → value `2` (pos `k+2`) is in `[lo, lo+j]`, contradicting `j ≤ k`!
        have h1_v := (hmem 0 (by omega)).mp ⟨by omega, by omega⟩
        have h4_v := (hmem 1 (by omega)).mp ⟨by omega, by omega⟩
        rw [etaPerm_apply_val] at h1_v h4_v
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hk] at h1_v h4_v
        have h2in := (hmem (k + 2) (by omega)).mpr (by
          rw [etaPerm_apply_val]
          simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega,
            show k + 2 ≠ k + 1 by omega, ↓reduceIte]; omega)
        omega
      · -- `1 ≤ i < j ≤ k`: strictly increasing even values `2i+2, ..., 2j+2`, gap `2*(j-i) > j-i`!
        have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
        have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
        rw [etaPerm_apply_val] at hi_v hj_v
        simp only [show i ≠ 0 by omega, show i ≤ k by omega,
          show j ≠ 0 by omega, show j ≤ k by omega, ↓reduceIte] at hi_v hj_v
        omega
    · -- `k + 2 ≤ i`.
      have hki : k + 2 ≤ i := by omega
      by_cases hi2 : i = k + 2
      · -- `i = k + 2` (val `2`), `j ≥ k + 3` (pos `k + 3` has val `2k + 3`) → `lo ≤ 2` and `2k+3 ≤ lo + (j - (k+2)) ≤ 2 + (k + 1) = k + 3`, so `k = 0`, impossible!
        have h2_v := (hmem (k + 2) (by omega)).mp ⟨by omega, by omega⟩
        have hmax_v := (hmem (k + 3) (by omega)).mp ⟨by omega, by omega⟩
        rw [etaPerm_apply_val] at h2_v hmax_v
        simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega, show k + 2 ≠ k + 1 by omega,
          show k + 3 ≠ 0 by omega, show ¬ k + 3 ≤ k by omega, show k + 3 ≠ k + 1 by omega,
          show k + 3 ≠ k + 2 by omega, show k + 3 ≤ 2 * k + 2 by omega, ↓reduceIte] at h2_v hmax_v
        have hmax_eq : 2 * (2 * k + 2 - (k + 3)) + 5 = 2 * k + 3 := by omega
        rw [hmax_eq] at hmax_v
        -- `2k + 3 ≤ lo + (j - i)` and `lo ≤ 2` and `j - i ≤ k + 1` → `2k + 3 ≤ k + 3`, contradicting `k ≥ 1`!
        omega
      · -- `k + 3 ≤ i < j ≤ 2k + 3`: strictly decreasing odd values with gap `2*(j-i) > j-i`!
        have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
        have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
        rw [etaPerm_apply_val] at hi_v hj_v
        dsimp only at hi_v hj_v
        split_ifs at hi_v hj_v <;> omega

/-- `etaPerm k` is NOT separable for any `k ≥ 1` (contains `2413` at positions `0, 1, k+1, k+2`: values `1, 4, 0, 2`). -/
public theorem not_isSeparable_etaPerm {k : ℕ} (hk : 1 ≤ k) : ¬ IsSeparable (etaPerm k) := by
  intro hsep
  apply hsep.1
  let f : Fin 4 → Fin (2 * k + 4) := fun a ↦
    match a.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨k + 1, by omega⟩
    | _ => ⟨k + 2, by omega⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab ⊢ <;> simp only [Fin.lt_def] at hab ⊢
    all_goals omega
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  have hv0 : (etaPerm k (f 0)).val = 1 := by rw [etaPerm_apply_val]; simp [f]
  have hv1 : (etaPerm k (f 1)).val = 4 := by
    have : f 1 = ⟨1, by omega⟩ := rfl
    rw [this, etaPerm_apply_val]
    simp only [show (1 : ℕ) ≠ 0 by omega, hk, ↓reduceIte]
  have hv2 : (etaPerm k (f 2)).val = 0 := by
    have : f 2 = ⟨k + 1, by omega⟩ := rfl
    rw [this, etaPerm_apply_val]
    simp only [show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
  have hv3 : (etaPerm k (f 3)).val = 2 := by
    have : f 3 = ⟨k + 2, by omega⟩ := rfl
    rw [this, etaPerm_apply_val]
    simp only [show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega,
      show k + 2 ≠ k + 1 by omega, ↓reduceIte]
  change (etaPerm k (f a)).val < (etaPerm k (f b)).val ↔
    (pattern2413 a).val < (pattern2413 b).val
  fin_cases a <;> fin_cases b <;>
    simp [hv0, hv1, hv2, hv3, pattern2413_apply]

/-- `etaPerm k` is NOT an involution for any `k ≥ 1`. -/
public theorem not_involution_etaPerm {k : ℕ} (hk : 1 ≤ k) :
    (etaPerm k)⁻¹ ≠ etaPerm k := by
  intro h
  have h0 : (etaPerm k (etaPerm k ⟨0, by omega⟩)).val = 0 := by
    have := congrArg (fun p : Perm (Fin (2 * k + 4)) ↦ (p (etaPerm k ⟨0, by omega⟩)).val) h
    simpa using this.symm
  have he0 : etaPerm k ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; rw [etaPerm_apply_val]; simp
  rw [he0, etaPerm_apply_val] at h0
  simp only [show (1 : ℕ) ≠ 0 by omega, hk, ↓reduceIte] at h0
  omega

/-- `etaPerm k` is NOT a reverse-complement involution for any `k ≥ 2`. -/
public theorem not_rcInvolution_etaPerm {k : ℕ} (hk : 2 ≤ k) :
    (etaPerm k)⁻¹ ≠ reversePerm * etaPerm k * reversePerm := by
  intro h
  have h0 := congrArg (fun p : Perm (Fin (2 * k + 4)) ↦ (p ⟨0, by omega⟩).val) h
  change ((etaPerm k).symm ⟨0, by omega⟩).val =
      (reversePerm (etaPerm k (reversePerm ⟨0, by omega⟩))).val at h0
  rw [etaPerm_symm_val, reversePerm_apply, Fin.val_rev, etaPerm_apply_val,
    reversePerm_apply, Fin.val_rev] at h0
  simp only [↓reduceIte] at h0
  have ha : 2 * k + 4 - (0 + 1) ≠ 0 := by omega
  have hb : ¬ 2 * k + 4 - (0 + 1) ≤ k := by omega
  have hc : 2 * k + 4 - (0 + 1) ≠ k + 1 := by omega
  have hd : 2 * k + 4 - (0 + 1) ≠ k + 2 := by omega
  have he : ¬ 2 * k + 4 - (0 + 1) ≤ 2 * k + 2 := by omega
  simp only [ha, hb, hc, hd, he, ↓reduceIte] at h0
  omega

/-- `adjValDescentCount (etaPerm k) = 0` for EVERY `k : ℕ`. -/
public theorem adjValDescentCount_etaPerm (k : ℕ) :
    adjValDescentCount (etaPerm k) = 0 := by
  unfold adjValDescentCount adjValDescentSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rintro ⟨hi, h1, h2⟩
  have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
  have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
  rw [etaPerm_symm_val, etaPerm_symm_val] at h1' h2'
  dsimp only at h1' h2'
  rcases Nat.lt_or_ge i.val 4 with hlt4 | hge4
  · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hcases with h | h | h | h <;>
      · simp only [h] at h1' h2'
        split_ifs at h1' h2' <;> omega
  · have ha0 : i.val ≠ 0 := by omega
    have ha1 : i.val ≠ 1 := by omega
    have ha2 : i.val ≠ 2 := by omega
    have ha3 : i.val ≠ 3 := by omega
    have hb0 : i.val + 1 ≠ 0 := by omega
    have hb1 : i.val + 1 ≠ 1 := by omega
    have hb2 : i.val + 1 ≠ 2 := by omega
    have hb3 : i.val + 1 ≠ 3 := by omega
    have hc0 : i.val + 2 ≠ 0 := by omega
    have hc1 : i.val + 2 ≠ 1 := by omega
    have hc2 : i.val + 2 ≠ 2 := by omega
    have hc3 : i.val + 2 ≠ 3 := by omega
    simp only [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3, ↓reduceIte] at h1' h2'
    split_ifs at h1' h2' <;> omega

/-- `adjPosDescentCount (etaPerm k) = k - 1` for every `k ≥ 1`. -/
public theorem adjPosDescentCount_etaPerm {k : ℕ} (hk : 1 ≤ k) :
    adjPosDescentCount (etaPerm k) = k - 1 := by
  rw [adjPosDescentCount_eq]
  have hmem_iff : ∀ i : Fin (2 * k + 4),
      (∃ hi : i.val + 2 < 2 * k + 4,
        etaPerm k ⟨i.val + 1, by omega⟩ < etaPerm k i ∧
        etaPerm k ⟨i.val + 2, hi⟩ < etaPerm k ⟨i.val + 1, by omega⟩) ↔
      (k + 3 ≤ i.val ∧ i.val ≤ 2 * k + 1) := by
    intro i
    have hilt := i.isLt
    constructor
    · rintro ⟨hi, h1, h2⟩
      have h1' := Fin.lt_def.mp h1
      have h2' := Fin.lt_def.mp h2
      rw [etaPerm_apply_val, etaPerm_apply_val] at h1' h2'
      dsimp only at h1' h2'
      by_cases hge : k + 3 ≤ i.val
      · exact ⟨hge, by omega⟩
      · exfalso
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte, show (0 : ℕ) + 1 ≠ 0 by omega, hk] at h1'; omega
        · by_cases hle : i.val + 1 ≤ k
          · simp only [h0, show i.val ≤ k by omega, show i.val + 1 ≠ 0 by omega, hle, ↓reduceIte] at h1'; omega
          · have hcases : i.val = k ∨ i.val = k + 1 ∨ i.val = k + 2 := by omega
            rcases hcases with h | h | h
            · simp only [h, show k ≠ 0 by omega, le_refl, show k + 1 ≠ 0 by omega,
                show ¬ k + 1 ≤ k by omega, show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega,
                show k + 2 ≠ k + 1 by omega, ↓reduceIte] at h1' h2'; omega
            · simp only [h, show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k by omega,
                show k + 1 + 1 ≠ 0 by omega, show ¬ k + 1 + 1 ≤ k by omega,
                show k + 1 + 1 ≠ k + 1 by omega, show k + 1 + 1 = k + 2 by omega, ↓reduceIte] at h1'; omega
            · simp only [h, show k + 2 ≠ 0 by omega, show ¬ k + 2 ≤ k by omega,
                show k + 2 ≠ k + 1 by omega, show k + 2 + 1 ≠ 0 by omega,
                show ¬ k + 2 + 1 ≤ k by omega, show k + 2 + 1 ≠ k + 1 by omega,
                show k + 2 + 1 ≠ k + 2 by omega, show k + 2 + 1 ≤ 2 * k + 2 by omega, ↓reduceIte] at h1'; omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [Fin.lt_def, etaPerm_apply_val, etaPerm_apply_val]
        dsimp only
        simp only [show i.val ≠ 0 by omega, show ¬ i.val ≤ k by omega,
          show i.val ≠ k + 1 by omega, show i.val ≠ k + 2 by omega,
          show i.val ≤ 2 * k + 2 by omega, show i.val + 1 ≠ 0 by omega,
          show ¬ i.val + 1 ≤ k by omega, show i.val + 1 ≠ k + 1 by omega,
          show i.val + 1 ≠ k + 2 by omega, show i.val + 1 ≤ 2 * k + 2 by omega, ↓reduceIte]
        omega
      · rw [Fin.lt_def, etaPerm_apply_val, etaPerm_apply_val]
        dsimp only
        simp only [show i.val + 1 ≠ 0 by omega, show ¬ i.val + 1 ≤ k by omega,
          show i.val + 1 ≠ k + 1 by omega, show i.val + 1 ≠ k + 2 by omega,
          show i.val + 1 ≤ 2 * k + 2 by omega, show i.val + 2 ≠ 0 by omega,
          show ¬ i.val + 2 ≤ k by omega, show i.val + 2 ≠ k + 1 by omega,
          show i.val + 2 ≠ k + 2 by omega, ↓reduceIte]
        split_ifs <;> omega
  calc _ = ((Finset.univ : Finset (Fin (2 * k + 4))).filter fun i ↦
              k + 3 ≤ i.val ∧ i.val ≤ 2 * k + 1).card := by
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
    _ = (Finset.range (k - 1)).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨k + 3 + a, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
            · intro a₁ _ a₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
              exact ⟨i.val - (k + 3), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    _ = k - 1 := Finset.card_range _

/-- **Universal Non-Self-Duality Theorem for `etaPerm k`**: for EVERY `k ≥ 2` (every even `n ≥ 8`),
`Λ_{η_k}` is NOT poset-self-dual (`Λ_{η_k} ≇ Λ_{η_k}^{op}`). -/
public theorem not_isSelfDualLowerInterval_etaPerm {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSelfDualLowerInterval (etaPerm k) := by
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  rw [adjPosDescentCount_etaPerm (by omega), adjValDescentCount_etaPerm] at heq
  omega

/-! ## Section 3: Exact 3-element independent `insertFin` peeling bijection & `rankGenLower_etaPerm` -/

/-- Exact rank generating polynomial of `etaPerm k` for EVERY `k : ℕ`:
$$F(\Lambda_{\eta_k}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+3]_q
  = [3]_q [5]_q \cdots [2k+1]_q [2k+2]_q.$$ -/
public theorem rankGenLower_etaPerm (k : ℕ) :
    rankGenLower (etaPerm k) =
      qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * j + 3) := by
  classical
  rw [← etaSum_eq_prod_qInt k]
  -- Parameter domain: triples `(v, j, i)` with `v ∈ lowerInterval (spiralPerm k)`,
  -- `(v.symm 0).val + 2 ≤ j.val`, `i.val ≤ (v.symm 0).val + 1`.
  let T : Finset (Perm (Fin (2 * k + 1)) × Fin (2 * k + 3) × Fin (2 * k + 4)) :=
    (lowerInterval (spiralPerm k) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      (t.1.symm ⟨0, by omega⟩).val + 2 ≤ t.2.1.val ∧
      t.2.2.val ≤ (t.1.symm ⟨0, by omega⟩).val + 1
  -- 3-step insertion: `f0 = liftEtaVal ∘ v` → insert `1` at `0` → insert `3` at `j` → insert `0` at `i`.
  let mkF1 (v : Perm (Fin (2 * k + 1))) : Fin (2 * k + 2) → Fin (2 * k + 4) :=
    insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftEtaVal (v p))
  let mkFun (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 3) × Fin (2 * k + 4)) :
      Fin (2 * k + 4) → Fin (2 * k + 4) :=
    insertFin t.2.2 ⟨0, by omega⟩ (insertFin t.2.1 ⟨3, by omega⟩ (mkF1 t.1))
  have hmkF1_ne0 : ∀ v q, mkF1 v q ≠ ⟨0, by omega⟩ := by
    intro v q
    by_cases hq : q = ⟨0, by omega⟩
    · rw [hq]; simp only [mkF1, insertFin_apply_same]; intro h; have := congrArg Fin.val h; simp at this
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
      simp only [mkF1, insertFin_apply_succAbove]; exact liftEtaVal_ne_zero _
  have hmkF1_ne3 : ∀ v q, mkF1 v q ≠ ⟨3, by omega⟩ := by
    intro v q
    by_cases hq : q = ⟨0, by omega⟩
    · rw [hq]; simp only [mkF1, insertFin_apply_same]; intro h; have := congrArg Fin.val h; simp at this
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
      simp only [mkF1, insertFin_apply_succAbove]; exact liftEtaVal_ne_three _
  have hmkF1_inj : ∀ v, Function.Injective (mkF1 v) := by
    intro v q₁ q₂ h
    by_cases h1 : q₁ = ⟨0, by omega⟩ <;> by_cases h2 : q₂ = ⟨0, by omega⟩
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF1] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd h.symm (liftEtaVal_ne_one _)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF1] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd h (liftEtaVal_ne_one _)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF1] at h
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1; exact v.injective (liftEtaVal_injective h)
  have hmkFun_bij : ∀ t, Function.Bijective (mkFun t) := by
    intro ⟨v, j, i⟩
    apply Finite.injective_iff_bijective.mp
    intro p₁ p₂ heq
    by_cases h1 : p₁ = i <;> by_cases h2 : p₂ = i
    · rw [h1, h2]
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq h2
      rw [h1] at heq; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      by_cases hq2 : q₂ = j
      · rw [hq2, insertFin_apply_same] at heq; have := congrArg Fin.val heq; simp at this
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [insertFin_apply_succAbove] at heq; exact absurd heq.symm (hmkF1_ne0 v r₂)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq h1
      rw [h2] at heq; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      by_cases hq1 : q₁ = j
      · rw [hq1, insertFin_apply_same] at heq; have := congrArg Fin.val heq; simp at this
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        rw [insertFin_apply_succAbove] at heq; exact absurd heq (hmkF1_ne0 v r₁)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq h2
      simp only [mkFun, insertFin_apply_succAbove] at heq
      congr 1
      by_cases hq1 : q₁ = j <;> by_cases hq2 : q₂ = j
      · rw [hq1, hq2]
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [hq1, insertFin_apply_same, insertFin_apply_succAbove] at heq
        exact absurd heq.symm (hmkF1_ne3 v r₂)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        rw [hq2, insertFin_apply_same, insertFin_apply_succAbove] at heq
        exact absurd heq (hmkF1_ne3 v r₁)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at heq
        congr 1; exact hmkF1_inj v heq
  let mkPerm (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 3) × Fin (2 * k + 4)) :
      Perm (Fin (2 * k + 4)) :=
    Equiv.ofBijective (mkFun t) (hmkFun_bij t)
  -- Inverse map: peel `0` (at `i = u.symm 0`), peel `3` (at `j` where `f2 j = 3`), peel slot `0` (which is value `1` for `u ∈ lowerInterval`), pull back via `liftEtaVal`!
  let peel (u : Perm (Fin (2 * k + 4))) :
      Perm (Fin (2 * k + 1)) × Fin (2 * k + 3) × Fin (2 * k + 4) :=
    let i := u.symm ⟨0, by omega⟩
    let f2 : Fin (2 * k + 3) → Fin (2 * k + 4) := removeFin i u
    let j : Fin (2 * k + 3) :=
      if h : ∃ q, f2 q = ⟨3, by omega⟩ then h.choose else ⟨0, by omega⟩
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 4) := removeFin j f2
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 4) := removeFin ⟨0, by omega⟩ f1
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftEtaVal x = f0 p then h.choose else ⟨0, by omega⟩
    let v : Perm (Fin (2 * k + 1)) :=
      if hb : Function.Bijective g then Equiv.ofBijective g hb else 1
    (v, j, i)
  -- Spec of `peel u` whenever `u (i.succAbove (j.succAbove 0)) = 1`:
  have hpeel_spec : ∀ (u : Perm (Fin (2 * k + 4))),
      (∀ q : Fin (2 * k + 3), removeFin (u.symm ⟨0, by omega⟩) u q = ⟨3, by omega⟩ →
        removeFin q (removeFin (u.symm ⟨0, by omega⟩) u) ⟨0, by omega⟩ = ⟨1, by omega⟩) →
      let t := peel u
      t.2.2 = u.symm ⟨0, by omega⟩ ∧
      t.2.2.succAbove t.2.1 = u.symm ⟨3, by omega⟩ ∧
      t.2.2.succAbove (t.2.1.succAbove ⟨0, by omega⟩) = u.symm ⟨1, by omega⟩ ∧
      (∀ p : Fin (2 * k + 1),
        liftEtaVal (t.1 p) = u (t.2.2.succAbove (t.2.1.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p)))) := by
    intro u hj_pos
    let i := u.symm ⟨0, by omega⟩
    let f2 : Fin (2 * k + 3) → Fin (2 * k + 4) := removeFin i u
    have hf2_inj : Function.Injective f2 := u.injective.comp Fin.succAbove_right_injective
    have hne_03 : u.symm ⟨3, by omega⟩ ≠ i := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    have hex_j : ∃ q : Fin (2 * k + 3), f2 q = ⟨3, by omega⟩ := by
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_03
      exact ⟨q, by simp [f2, removeFin, hq]⟩
    let j : Fin (2 * k + 3) := hex_j.choose
    have hj_eq : f2 j = ⟨3, by omega⟩ := hex_j.choose_spec
    have hj_succ : i.succAbove j = u.symm ⟨3, by omega⟩ :=
      u.injective (by simpa [f2, removeFin] using hj_eq)
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 4) := removeFin j f2
    have hf1_inj : Function.Injective f1 := hf2_inj.comp Fin.succAbove_right_injective
    have hf1_0 : f1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := hj_pos j hj_eq
    have h1_succ : i.succAbove (j.succAbove ⟨0, by omega⟩) = u.symm ⟨1, by omega⟩ :=
      u.injective (by simpa [f1, f2, removeFin] using hf1_0)
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 4) := removeFin ⟨0, by omega⟩ f1
    have hf0_ne0 : ∀ p, f0 p ≠ ⟨0, by omega⟩ := by
      intro p hp
      have : i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p)) = i :=
        u.injective (by simpa [f0, f1, f2, removeFin, i] using hp)
      exact Fin.succAbove_ne i _ this
    have hf0_ne3 : ∀ p, f0 p ≠ ⟨3, by omega⟩ := by
      intro p hp
      have : j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p) = j :=
        hf2_inj (by simpa [f0, f1, removeFin, hj_eq] using hp)
      exact Fin.succAbove_ne j _ this
    have hf0_ne1 : ∀ p, f0 p ≠ ⟨1, by omega⟩ := by
      intro p hp
      have : (⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p = ⟨0, by omega⟩ :=
        hf1_inj (by
          change f1 ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p) = f1 ⟨0, by omega⟩
          rw [hf1_0]; exact hp)
      exact Fin.succAbove_ne _ p this
    have hex_g : ∀ p, ∃ x : Fin (2 * k + 1), liftEtaVal x = f0 p :=
      fun p ↦ exists_liftEtaVal_of_ne (hf0_ne0 p) (hf0_ne1 p) (hf0_ne3 p)
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftEtaVal x = f0 p then h.choose else ⟨0, by omega⟩
    have hg_lift : ∀ p, liftEtaVal (g p) = f0 p := by
      intro p; simp only [g, hex_g p, ↓reduceDIte]; exact (hex_g p).choose_spec
    have hg_bij : Function.Bijective g := by
      apply Finite.injective_iff_bijective.mp
      intro p₁ p₂ h
      have h1 : f0 p₁ = f0 p₂ := by rw [← hg_lift p₁, ← hg_lift p₂, h]
      exact Fin.succAbove_right_injective (hf1_inj h1)
    have hpeel_eq : peel u = (Equiv.ofBijective g hg_bij, j, i) := by
      simp only [peel, i, f2, hex_j, ↓reduceDIte, j, f1, f0, g, hg_bij]
    rw [hpeel_eq]
    refine ⟨rfl, hj_succ, h1_succ, fun p ↦ ?_⟩
    simpa [Equiv.ofBijective_apply, f0, f1, f2, removeFin] using hg_lift p
  -- Every `u ∈ lowerInterval (etaPerm k)` satisfies the `hj_pos` hypothesis (value `1` sits at slot `0` after peeling `0` and `3`)!
  have hhj_pos_of_low : ∀ u ∈ lowerInterval (etaPerm k),
      let i := u.symm ⟨0, by omega⟩
      let f2 := removeFin i u
      ∀ q : Fin (2 * k + 3), f2 q = ⟨3, by omega⟩ → removeFin q f2 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    intro u hu i f2 q hq
    have hsub : invSet u ⊆ invSet (etaPerm k) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 4), a < b →
        (a, b) ∉ invSet (etaPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    -- For every `b ≥ 2`, `(1, b) ∉ invSet (etaPerm k)`, so `u.symm 1 < u.symm b`!
    have h1_lt : ∀ b : Fin (2 * k + 4), 2 ≤ b.val → u.symm ⟨1, by omega⟩ < u.symm b := by
      intro b hb
      apply hnot_inv ⟨1, by omega⟩ b (Fin.lt_def.mpr (by change 1 < b.val; omega))
      rw [mem_invSet_etaPerm]; rintro ⟨_, h⟩
      change (1 = 0 ∧ _) ∨ (1 = 2 ∧ _) ∨ 1 = 3 ∨ (5 ≤ 1 ∧ _) at h; omega
    -- In particular, `u.symm 1 < u.symm 3 = i.succAbove q`, and `u.symm 1 ≠ i`.
    have h1_ne_i : u.symm ⟨1, by omega⟩ ≠ i := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq h1_ne_i
    have hq_succ : i.succAbove q = u.symm ⟨3, by omega⟩ :=
      u.injective (by simpa [f2, removeFin] using hq)
    have hq1_lt_q : q1 < q :=
      Fin.succAbove_lt_succAbove_iff.mp (by rw [hq1, hq_succ]; exact h1_lt ⟨3, by omega⟩ (by dsimp; omega))
    -- Moreover, `q1 = 0`! Because for any `r < q1`, `u (i.succAbove r)` is neither `0` nor `1`, so `≥ 2`, contradicting `h1_lt`!
    have hq1_zero : q1 = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp only
      by_contra hne0
      have hlt0 : (⟨0, by omega⟩ : Fin (2 * k + 3)) < q1 := Fin.lt_def.mpr (by dsimp; omega)
      let b := u (i.succAbove ⟨0, by omega⟩)
      have hb_ne0 : b.val ≠ 0 := by
        intro h
        have : i.succAbove ⟨0, by omega⟩ = i := u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h)
        exact Fin.succAbove_ne i _ this
      have hb_ne1 : b.val ≠ 1 := by
        intro h
        have : i.succAbove ⟨0, by omega⟩ = i.succAbove q1 := by
          rw [hq1]; exact u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h)
        exact ne_of_lt hlt0 (Fin.succAbove_right_injective this)
      have h1b := h1_lt b (by omega)
      have hub : u.symm b = i.succAbove ⟨0, by omega⟩ := u.symm_apply_apply _
      rw [← hq1, hub] at h1b
      exact lt_asymm hlt0 (Fin.succAbove_lt_succAbove_iff.mp h1b)
    -- Since `0 = q1 < q`, `q.succAbove 0 = 0 = q1`!
    have hsucc0 : q.succAbove ⟨0, by omega⟩ = q1 := by
      rw [hq1_zero]; apply Fin.ext
      have hq_pos : 0 < q.val := by have := Fin.lt_def.mp hq1_lt_q; rw [hq1_zero] at this; dsimp at this; omega
      simp [Fin.succAbove, Fin.lt_def, hq_pos]
    change u (i.succAbove (q.succAbove ⟨0, by omega⟩)) = ⟨1, by omega⟩
    rw [hsucc0, hq1, u.apply_symm_apply]
  -- Weight formula for `mkPerm t` when `t ∈ T`:
  have hmkPerm_length : ∀ t ∈ T, length (mkPerm t) = length t.1 + (t.2.1.val - 2) + t.2.2.val := by
    rintro ⟨v, j, i⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨_, hvj, hvi⟩
    dsimp only at hvj hvi ⊢
    rw [← funcInv_perm (mkPerm (v, j, i))]
    change funcInv (insertFin i ⟨0, by omega⟩ (insertFin j ⟨3, by omega⟩ (mkF1 v))) = _
    rw [funcInv_insertFin, funcInv_insertFin]
    -- Step A: `funcInv (mkF1 v) = length v` (inserting `1` at `0` into `liftEtaVal ∘ v`, all values `≥ 2 > 1`)
    have hA : funcInv (mkF1 v) = length v := by
      change funcInv (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftEtaVal (v p))) = _
      rw [funcInv_insertFin]
      have hA0 : funcInv (fun p : Fin (2 * k + 1) ↦ liftEtaVal (v p)) = length v := by
        rw [← funcInv_perm v]; unfold funcInv; congr 1; ext ⟨p₁, p₂⟩
        simp only [Finset.mem_filter, liftEtaVal_strictMono]
      have hA1 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
          p.val < (⟨0, by omega⟩ : Fin (2 * k + 2)).val ∧ ⟨1, by omega⟩ < liftEtaVal (v p)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ h; dsimp at h; omega
      have hA2 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
          (⟨0, by omega⟩ : Fin (2 * k + 2)).val ≤ p.val ∧ liftEtaVal (v p) < ⟨1, by omega⟩).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ h
        have hlt : (liftEtaVal (v p)).val < 1 := Fin.lt_def.mp h.2
        rw [liftEtaVal_val] at hlt; split_ifs at hlt <;> omega
      rw [hA0, hA1, hA2]; omega
    -- Locate value `2` in `mkF1 v`: it sits at `p2 := (0 : Fin (2k+2)).succAbove (v.symm 0)`!
    let p2 : Fin (2 * k + 2) := (⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)
    have hp2_val : p2.val = (v.symm ⟨0, by omega⟩).val + 1 := by
      simp [p2, Fin.succAbove]
    have hmkF1_p2 : mkF1 v p2 = ⟨2, by omega⟩ := by
      change insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftEtaVal (v p))
        ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)) = ⟨2, by omega⟩
      rw [insertFin_apply_succAbove, v.apply_symm_apply]
      exact Fin.ext (by simp [liftEtaVal_val])
    have hmkF1_lt3_iff : ∀ q : Fin (2 * k + 2), mkF1 v q < ⟨3, by omega⟩ ↔ q = ⟨0, by omega⟩ ∨ q = p2 := by
      intro q
      constructor
      · intro hlt
        by_cases hq0 : q = ⟨0, by omega⟩
        · exact Or.inl hq0
        · right
          obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hq0
          rw [← hp] at hlt ⊢
          change insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftEtaVal (v p))
            ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p) < ⟨3, by omega⟩ at hlt
          rw [insertFin_apply_succAbove] at hlt
          have hlt' : (liftEtaVal (v p)).val < 3 := Fin.lt_def.mp hlt
          rw [liftEtaVal_val] at hlt'
          have hvp0 : (v p).val = 0 := by split_ifs at hlt' <;> omega
          have hp_eq : p = v.symm ⟨0, by omega⟩ :=
            v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hvp0)
          rw [hp_eq]
      · rintro (rfl | rfl)
        · simp only [mkF1, insertFin_apply_same]; exact Fin.lt_def.mpr (by simp)
        · rw [hmkF1_p2]; exact Fin.lt_def.mpr (by simp)
    -- Step B1: elements `q < j` with `3 < mkF1 v q` = all `j.val` elements except `0` and `p2`!
    have hB1 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        q.val < j.val ∧ ⟨3, by omega⟩ < mkF1 v q).card = j.val - 2 := by
      let Slt := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦ q.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have h0mem : (⟨0, by omega⟩ : Fin (2 * k + 2)) ∈ Slt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hp2_ne0 : p2 ≠ ⟨0, by omega⟩ := Fin.succAbove_ne _ _
      have hp2_mem : p2 ∈ Slt.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨hp2_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      have heq : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
            q.val < j.val ∧ ⟨3, by omega⟩ < mkF1 v q) =
          (Slt.erase ⟨0, by omega⟩).erase p2 := by
        ext q
        simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hqj, hgt⟩
          refine ⟨?_, ?_, hqj⟩
          · intro hp; rw [hp, hmkF1_p2] at hgt; have := Fin.lt_def.mp hgt; simp at this
          · intro h0; rw [h0] at hgt; simp only [mkF1, insertFin_apply_same] at hgt
            have := Fin.lt_def.mp hgt; simp at this
        · rintro ⟨hp2ne, h0ne, hqj⟩
          refine ⟨hqj, ?_⟩
          have hnotlt : ¬ mkF1 v q < ⟨3, by omega⟩ := by
            rw [hmkF1_lt3_iff]; push Not; exact ⟨h0ne, hp2ne⟩
          have hne3 := hmkF1_ne3 v q
          exact lt_of_le_of_ne (not_lt.mp hnotlt) hne3.symm
      rw [heq, Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem h0mem, hSlt_card]
      omega
    -- Step B2: elements `q ≥ j` with `mkF1 v q < 3` is EMPTY!
    have hB2 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        j.val ≤ q.val ∧ mkF1 v q < ⟨3, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h
      rcases (hmkF1_lt3_iff q).mp h.2 with rfl | rfl
      · dsimp at h; omega
      · omega
    -- Step C1: elements `q < i` with `0 < insertFin j 3 (mkF1 v) q` = all `i.val` elements!
    have hC1 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        q.val < i.val ∧ ⟨0, by omega⟩ < insertFin j ⟨3, by omega⟩ (mkF1 v) q).card = i.val := by
      have hall : ∀ q : Fin (2 * k + 3), ⟨0, by omega⟩ < insertFin j ⟨3, by omega⟩ (mkF1 v) q := by
        intro q
        by_cases hq : q = j
        · rw [hq, insertFin_apply_same]; exact Fin.lt_def.mpr (by simp)
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
          rw [insertFin_apply_succAbove]
          exact Fin.lt_def.mpr (by
            have hne := hmkF1_ne0 v r
            have : (mkF1 v r).val ≠ 0 := fun h ↦ hne (Fin.ext h)
            dsimp; omega)
      calc _ = (Finset.range i.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hall _⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = i.val := Finset.card_range _
    -- Step C2: elements `q ≥ i` with `f2 q < 0` is EMPTY!
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun q ↦
        i.val ≤ q.val ∧ insertFin j ⟨3, by omega⟩ (mkF1 v) q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h; exact absurd (Fin.lt_def.mp h.2) (by dsimp; omega)
    rw [hA, hB1, hB2, hC1, hC2]
    omega
  -- Factor `hpeel_mem` and `hleft_inv` once!
  have hpeel_mem : ∀ u ∈ lowerInterval (etaPerm k), peel u ∈ T := by
    intro u hu
    have hsub : invSet u ⊆ invSet (etaPerm k) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 4), a < b →
        (a, b) ∉ invSet (etaPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    rcases hpeel_spec u (hhj_pos_of_low u hu) with ⟨hi_eq, hj_eq, h1_eq, hv_eq⟩
    set v := (peel u).1
    set j := (peel u).2.1
    set i := (peel u).2.2
    have hsymmLift : ∀ x : Fin (2 * k + 1),
        u.symm (liftEtaVal x) = i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm x))) := by
      intro x
      have := hv_eq (v.symm x); rw [v.apply_symm_apply] at this
      exact u.injective (by rw [u.apply_symm_apply, this])
    have hv_low : v ∈ lowerInterval (spiralPerm k) := by
      rw [mem_lowerInterval]
      intro ⟨x, y⟩ hxy
      rw [mem_invSet_mk] at hxy
      rw [← mem_invSet_etaPerm_liftEtaVal]
      apply hsub
      rw [mem_invSet_mk]
      refine ⟨liftEtaVal_strictMono.mpr hxy.1, ?_⟩
      rw [hsymmLift x, hsymmLift y]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
        (Fin.succAbove_lt_succAbove_iff.mpr hxy.2))
    have hlift0 : liftEtaVal (k := k) ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [liftEtaVal_val])
    have hu2 : u.symm ⟨2, by omega⟩ =
        i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩))) := by
      rw [← hlift0, hsymmLift]
    -- `(2, 3) ∉ invSet (etaPerm k)` → `pos(2) < pos(3)` → `(v.symm 0).val + 2 ≤ j.val`!
    have hvj : (v.symm ⟨0, by omega⟩).val + 2 ≤ j.val := by
      have h23 : u.symm ⟨2, by omega⟩ < u.symm ⟨3, by omega⟩ := by
        apply hnot_inv ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.lt_def.mpr (by simp))
        rw [mem_invSet_etaPerm]; rintro ⟨_, h⟩
        change (2 = 0 ∧ _) ∨ (2 = 2 ∧ 4 ≤ 3 ∧ _) ∨ 2 = 3 ∨ (5 ≤ 2 ∧ _) at h; omega
      rw [hu2, ← hj_eq] at h23
      have hlt' := (succAbove_lt_iff j ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩))).mp
        (Fin.succAbove_lt_succAbove_iff.mp h23)
      have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)).val =
          (v.symm ⟨0, by omega⟩).val + 1 := by simp [Fin.succAbove]
      omega
    -- `(0, 2) ∉ invSet (etaPerm k)` → `pos(0) < pos(2)` → `i.val ≤ (v.symm 0).val + 1`!
    have hvi : i.val ≤ (v.symm ⟨0, by omega⟩).val + 1 := by
      have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ := by
        apply hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp))
        rw [mem_invSet_etaPerm]; rintro ⟨_, h⟩
        change (0 = 0 ∧ (2 = 1 ∨ 4 ≤ 2 ∧ _)) ∨ (0 = 2 ∧ _) ∨ 0 = 3 ∨ (5 ≤ 0 ∧ _) at h; omega
      rw [← hi_eq, hu2] at h02
      have hle' := (lt_succAbove_iff i (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)))).mp h02
      have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)).val =
          (v.symm ⟨0, by omega⟩).val + 1 := by simp [Fin.succAbove]
      have hval_j : (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩))).val =
          (v.symm ⟨0, by omega⟩).val + 1 := by
        rw [Fin.succAbove]
        split_ifs with hlt
        · exact hval0
        · exfalso; apply hlt; exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; rw [hval0]; omega)
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hvj, hvi⟩
  have hleft_inv : ∀ u ∈ lowerInterval (etaPerm k), mkPerm (peel u) = u := by
    intro u hu
    rcases hpeel_spec u (hhj_pos_of_low u hu) with ⟨hi_eq, hj_eq, h1_eq, hv_eq⟩
    apply Equiv.Perm.ext
    intro p
    change insertFin (peel u).2.2 ⟨0, by omega⟩
      (insertFin (peel u).2.1 ⟨3, by omega⟩ (mkF1 (peel u).1)) p = u p
    by_cases hp : p = (peel u).2.2
    · rw [hp, insertFin_apply_same, hi_eq, u.apply_symm_apply]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
      rw [insertFin_apply_succAbove]
      by_cases hq : q = (peel u).2.1
      · rw [hq, insertFin_apply_same, hj_eq, u.apply_symm_apply]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [insertFin_apply_succAbove]
        by_cases hr : r = ⟨0, by omega⟩
        · rw [hr]; simp only [mkF1, insertFin_apply_same]; rw [h1_eq, u.apply_symm_apply]
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
          simp only [mkF1, insertFin_apply_succAbove]
          exact hv_eq s
  -- Biject `lowerInterval (etaPerm k)` with `T`!
  have hbij_sum :
      rankGenLower (etaPerm k) =
        ∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 2) + t.2.2.val) := by
    rw [rankGenLower]
    refine Finset.sum_nbij' peel mkPerm hpeel_mem ?_ hleft_inv ?_ ?_
    · -- `mkPerm` maps `T` into `lowerInterval (etaPerm k)`
      rintro ⟨v, j, i⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hvj, hvi⟩
      dsimp only at hvj hvi
      have hv_low : v ∈ lowerInterval (spiralPerm k) := (Finset.mem_product.mp ht_mem).1
      have hv_sub : invSet v ⊆ invSet (spiralPerm k) := mem_lowerInterval.mp hv_low
      rw [mem_lowerInterval]
      intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab
      rw [mem_invSet_etaPerm]
      refine ⟨hab.1, ?_⟩
      have hsymm0 : (mkPerm (v, j, i)).symm ⟨0, by omega⟩ = i := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i
        simp [mkFun, insertFin_apply_same]
      have hsymm3 : (mkPerm (v, j, i)).symm ⟨3, by omega⟩ = i.succAbove j := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨3, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
        simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hsymm1 : (mkPerm (v, j, i)).symm ⟨1, by omega⟩ =
          i.succAbove (j.succAbove ⟨0, by omega⟩) := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨1, by omega⟩ = insertFin i ⟨0, by omega⟩
          (insertFin j ⟨3, by omega⟩ (mkF1 v)) (i.succAbove (j.succAbove ⟨0, by omega⟩))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
        exact (insertFin_apply_same _ _ _).symm
      have hsymmLift : ∀ x : Fin (2 * k + 1),
          (mkPerm (v, j, i)).symm (liftEtaVal x) =
            i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm x))) := by
        intro x
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change liftEtaVal x = insertFin i ⟨0, by omega⟩
          (insertFin j ⟨3, by omega⟩ (mkF1 v))
          (i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm x))))
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
        change liftEtaVal x = insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftEtaVal (v p))
          ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm x))
        rw [insertFin_apply_succAbove, v.apply_symm_apply]
      have hlift0 : liftEtaVal (k := k) ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by simp [liftEtaVal_val])
      have hpos0_lt_pos2 : (mkPerm (v, j, i)).symm ⟨0, by omega⟩ < (mkPerm (v, j, i)).symm ⟨2, by omega⟩ := by
        rw [hsymm0, ← hlift0, hsymmLift]
        apply (lt_succAbove_iff i _).mpr
        have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)).val =
            (v.symm ⟨0, by omega⟩).val + 1 := by simp [Fin.succAbove]
        have hval : (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩))).val =
            (v.symm ⟨0, by omega⟩).val + 1 := by
          rw [Fin.succAbove]
          split_ifs with hlt
          · exact hval0
          · exfalso; apply hlt; exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
        omega
      have hpos2_lt_pos3 : (mkPerm (v, j, i)).symm ⟨2, by omega⟩ < (mkPerm (v, j, i)).symm ⟨3, by omega⟩ := by
        rw [← hlift0, hsymmLift, hsymm3]
        apply Fin.succAbove_lt_succAbove_iff.mpr
        apply (succAbove_lt_iff j _).mpr
        have hval0 : ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm ⟨0, by omega⟩)).val =
            (v.symm ⟨0, by omega⟩).val + 1 := by simp [Fin.succAbove]
        omega
      -- Now case split on `a`:
      by_cases ha0 : a.val = 0
      · left; refine ⟨ha0, ?_⟩
        have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        by_cases hb1 : b.val = 1
        · exact Or.inl hb1
        · by_cases hb2 : b.val = 2
          · have hlt := hab.2
            rw [ha_eq, show b = ⟨2, by omega⟩ from Fin.ext hb2] at hlt
            exact absurd hpos0_lt_pos2 (lt_asymm hlt)
          · by_cases hb3 : b.val = 3
            · have hlt := hab.2
              rw [ha_eq, show b = ⟨3, by omega⟩ from Fin.ext hb3] at hlt
              exact absurd (lt_trans hpos0_lt_pos2 hpos2_lt_pos3) (lt_asymm hlt)
            · right
              have hb4 : 4 ≤ b.val := by have := Fin.lt_def.mp hab.1; omega
              refine ⟨hb4, ?_⟩
              by_contra hodd
              -- `b = liftEtaVal y` with `y ≥ 2` even, so `(0, y) ∉ invSet (spiralPerm k)`, hence `v.symm 0 < v.symm y` → `pos(0) < pos(2) < pos(b)`!
              obtain ⟨y, hy⟩ := exists_liftEtaVal_of_ne (v := b)
                (by intro h; have h' : b.val = 0 := congrArg Fin.val h; omega)
                (by intro h; have h' : b.val = 1 := congrArg Fin.val h; omega)
                (by intro h; have h' : b.val = 3 := congrArg Fin.val h; omega)
              have hy_val : y.val = b.val - 3 := by
                have hlv := congrArg Fin.val hy; rw [liftEtaVal_val] at hlv; split_ifs at hlv <;> omega
              have hnot_sp : (⟨0, by omega⟩, y) ∉ invSet (spiralPerm k) := by
                rw [mem_invSet_spiralPerm]; rintro ⟨_, h⟩; dsimp at h; omega
              have hnot_v : (⟨0, by omega⟩, y) ∉ invSet v := fun h ↦ hnot_sp (hv_sub h)
              rw [mem_invSet_mk] at hnot_v
              have hv0y : v.symm ⟨0, by omega⟩ < v.symm y := by
                have hle := not_lt.mp fun hlt ↦ hnot_v ⟨Fin.lt_def.mpr (by dsimp; omega), hlt⟩
                exact lt_of_le_of_ne hle (v.symm.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))))
              have hpos2_b : (mkPerm (v, j, i)).symm ⟨2, by omega⟩ < (mkPerm (v, j, i)).symm b := by
                rw [← hlift0, ← hy, hsymmLift, hsymmLift]
                exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
                  (Fin.succAbove_lt_succAbove_iff.mpr hv0y))
              have hlt := hab.2; rw [ha_eq] at hlt
              exact lt_asymm hlt (lt_trans hpos0_lt_pos2 hpos2_b)
      · by_cases ha1 : a.val = 1
        · -- Impossible! Value `1` sits to the left of EVERY `b ≥ 2`!
          exfalso
          have hlt := hab.2
          rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, hsymm1] at hlt
          by_cases hb3 : b.val = 3
          · rw [show b = ⟨3, by omega⟩ from Fin.ext hb3, hsymm3] at hlt
            have h0j : j.succAbove ⟨0, by omega⟩ < j := (succAbove_lt_iff j _).mpr (by dsimp; omega)
            exact lt_asymm hlt (Fin.succAbove_lt_succAbove_iff.mpr h0j)
          · have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hab.1; omega
            have hb1 : b.val ≠ 1 := by have := Fin.lt_def.mp hab.1; omega
            obtain ⟨y, hy⟩ := exists_liftEtaVal_of_ne (fun h ↦ hb0 (congrArg Fin.val h))
              (fun h ↦ hb1 (congrArg Fin.val h)) (fun h ↦ hb3 (congrArg Fin.val h))
            rw [← hy, hsymmLift] at hlt
            have h0y : (⟨0, by omega⟩ : Fin (2 * k + 2)) < (⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove (v.symm y) :=
              (lt_succAbove_iff _ _).mpr (by dsimp; omega)
            exact lt_asymm hlt (Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h0y))
        · by_cases ha3 : a.val = 3
          · exact Or.inr (Or.inr (Or.inl ha3))
          · -- `a = liftEtaVal x`
            obtain ⟨x, hx⟩ := exists_liftEtaVal_of_ne (fun h ↦ ha0 (congrArg Fin.val h))
              (fun h ↦ ha1 (congrArg Fin.val h)) (fun h ↦ ha3 (congrArg Fin.val h))
            by_cases hb3 : b.val = 3
            · -- Since `a < b = 3` and `a ≠ 0, 1`, `a = 2`, impossible because `pos(2) < pos(3)`!
              exfalso
              have ha2 : a.val = 2 := by have := Fin.lt_def.mp hab.1; omega
              have hlt := hab.2
              rw [show a = ⟨2, by omega⟩ from Fin.ext ha2, show b = ⟨3, by omega⟩ from Fin.ext hb3] at hlt
              exact lt_asymm hlt hpos2_lt_pos3
            · have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hab.1; omega
              have hb1 : b.val ≠ 1 := by have := Fin.lt_def.mp hab.1; omega
              obtain ⟨y, hy⟩ := exists_liftEtaVal_of_ne (fun h ↦ hb0 (congrArg Fin.val h))
                (fun h ↦ hb1 (congrArg Fin.val h)) (fun h ↦ hb3 (congrArg Fin.val h))
              have hxy_inv : (x, y) ∈ invSet v := by
                rw [mem_invSet_mk]
                refine ⟨liftEtaVal_strictMono.mp (by rw [hx, hy]; exact hab.1), ?_⟩
                have hlt := hab.2
                rw [← hx, ← hy, hsymmLift, hsymmLift] at hlt
                exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp
                  (Fin.succAbove_lt_succAbove_iff.mp hlt))
              have hxy_sp := hv_sub hxy_inv
              have heta := (mem_invSet_etaPerm_liftEtaVal k x y).mpr hxy_sp
              rw [hx, hy, mem_invSet_etaPerm] at heta
              exact heta.2
    · -- right inverse: `peel (mkPerm t) = t`
      rintro ⟨v, j, i⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨_, hvj, _⟩
      have hsymm0 : (mkPerm (v, j, i)).symm ⟨0, by omega⟩ = i := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i
        simp [mkFun, insertFin_apply_same]
      have hsymm3 : (mkPerm (v, j, i)).symm ⟨3, by omega⟩ = i.succAbove j := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨3, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
        simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hhj_pos : ∀ q : Fin (2 * k + 3),
          removeFin ((mkPerm (v, j, i)).symm ⟨0, by omega⟩) (mkPerm (v, j, i)) q = ⟨3, by omega⟩ →
          removeFin q (removeFin ((mkPerm (v, j, i)).symm ⟨0, by omega⟩) (mkPerm (v, j, i))) ⟨0, by omega⟩ =
            ⟨1, by omega⟩ := by
        intro q hq
        rw [hsymm0] at hq ⊢
        have hqj : q = j := by
          apply Fin.succAbove_right_injective (p := i)
          rw [← hsymm3]
          apply (mkPerm (v, j, i)).injective
          rw [(mkPerm (v, j, i)).apply_symm_apply]
          exact hq
        rw [hqj]
        change mkFun (v, j, i) (i.succAbove (j.succAbove ⟨0, by omega⟩)) = ⟨1, by omega⟩
        simp [mkFun, mkF1, insertFin_apply_succAbove, insertFin_apply_same]
      rcases hpeel_spec (mkPerm (v, j, i)) hhj_pos with ⟨hi_eq, hj_eq, _, hv_eq⟩
      have hi' : (peel (mkPerm (v, j, i))).2.2 = i := by rw [hi_eq, hsymm0]
      have hj' : (peel (mkPerm (v, j, i))).2.1 = j := by
        apply Fin.succAbove_right_injective (p := i)
        calc i.succAbove (peel (mkPerm (v, j, i))).2.1
            = (peel (mkPerm (v, j, i))).2.2.succAbove (peel (mkPerm (v, j, i))).2.1 := by rw [hi']
          _ = (mkPerm (v, j, i)).symm ⟨3, by omega⟩ := hj_eq
          _ = i.succAbove j := hsymm3
      have hv' : (peel (mkPerm (v, j, i))).1 = v := by
        apply Equiv.Perm.ext; intro p
        apply liftEtaVal_injective
        rw [hv_eq p, hi', hj']
        change insertFin i ⟨0, by omega⟩ (insertFin j ⟨3, by omega⟩ (mkF1 v))
          (i.succAbove (j.succAbove ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p))) =
          liftEtaVal (v p)
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
        change insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun q ↦ liftEtaVal (v q))
          ((⟨0, by omega⟩ : Fin (2 * k + 2)).succAbove p) = liftEtaVal (v p)
        rw [insertFin_apply_succAbove]
      exact Prod.ext hv' (Prod.ext hj' hi')
    · -- weight match
      intro u hu
      conv_lhs => rw [← hleft_inv u hu]
      rw [hmkPerm_length (peel u) (hpeel_mem u hu)]
  rw [hbij_sum]
  -- Evaluate the sum over `T` by grouping over `v ∈ lowerInterval (spiralPerm k)`:
  have hT_sum :
      (∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 2) + t.2.2.val)) =
      ∑ v ∈ lowerInterval (spiralPerm k),
        Polynomial.X ^ (v.symm ⟨0, by omega⟩).val *
          qInt ((v.symm ⟨0, by omega⟩).val + 2) *
          qInt (2 * k + 1 - (v.symm ⟨0, by omega⟩).val) *
          (Polynomial.X : Polynomial ℤ) ^ length v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := lowerInterval (spiralPerm k))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      set r := (v.symm ⟨0, by omega⟩).val
      have hr_le : r ≤ k := posZero_le_of_mem_lowerInterval_spiralPerm hv
      have hfib :
          (∑ t ∈ T.filter (fun t ↦ t.1 = v),
              (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 2) + t.2.2.val)) =
          (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 3))).filter (fun j ↦ r + 2 ≤ j.val),
              (Polynomial.X : Polynomial ℤ) ^ (j.val - 2)) *
            (∑ i ∈ (Finset.univ : Finset (Fin (2 * k + 4))).filter (fun i ↦ i.val ≤ r + 1),
              (Polynomial.X : Polynomial ℤ) ^ i.val) *
            (Polynomial.X : Polynomial ℤ) ^ length v := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ t.2.1)
          (t := (Finset.univ : Finset (Fin (2 * k + 3))).filter fun j ↦ r + 2 ≤ j.val)]
        · rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_ge : r + 2 ≤ j.val := (Finset.mem_filter.mp hj).2
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_nbij' (fun t ↦ t.2.2) (fun i ↦ (v, j, i)) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, _⟩
            rcases Finset.mem_filter.mp htv with ⟨htT, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.2⟩
          · intro i hi
            have hi_le : i.val ≤ r + 1 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
               hj_ge, hi_le⟩, rfl⟩, rfl⟩
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rcases t with ⟨t1, t21, t22⟩
            dsimp only at htv1 htj ⊢; rw [htv1, htj]
          · intro i _; rfl
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rw [htv1, htj, pow_add, pow_add]; ring
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.1⟩
      have hsum_j :
          (∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 3))).filter (fun j ↦ r + 2 ≤ j.val),
              (Polynomial.X : Polynomial ℤ) ^ (j.val - 2)) =
          Polynomial.X ^ r * qInt (2 * k + 1 - r) := by
        rw [qInt, Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun j ↦ j.val - (r + 2))
          (fun a ↦ ⟨min (r + 2 + a) (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
          exact Finset.mem_range.mpr (by omega)
        · intro a ha; rw [Finset.mem_range] at ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
          apply Fin.ext; dsimp; omega
        · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
        · intro j hj; have := (Finset.mem_filter.mp hj).2
          rw [← pow_add]; congr 1; omega
      have hsum_i :
          (∑ i ∈ (Finset.univ : Finset (Fin (2 * k + 4))).filter (fun i ↦ i.val ≤ r + 1),
              (Polynomial.X : Polynomial ℤ) ^ i.val) =
          qInt (r + 2) := by
        rw [qInt]
        refine Finset.sum_nbij'
          (fun i ↦ i.val)
          (fun a ↦ ⟨min a (2 * k + 3), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
        · intro a ha; rw [Finset.mem_range] at ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i _; apply Fin.ext; dsimp; have := i.isLt; omega
        · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
        · intro i _; rfl
      rw [hfib, hsum_j, hsum_i]; ring
    · intro t ht; exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  rw [hT_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Perm (Fin (2 * k + 1)) ↦ (v.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← rankGenLower_spiralPerm_posZero_eq k r (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  · intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_spiralPerm hv))

/-! ## Section 4: Positive memberships & Upgraded All-`n ≥ 7` Flagship Theorem -/

/-- `etaPerm k` belongs to Problem **26(b)** (`F(Λ_{η_k}, q) ∣ [2k+4]!_q`) for every `k : ℕ`. -/
public theorem dividesQFact_etaPerm (k : ℕ) : DividesQFact (etaPerm k) := by
  rw [DividesQFact, rankGenLower_etaPerm]
  have hodd_dvd : (∏ j ∈ Finset.range k, qInt (2 * j + 3)) ∣ qFact (2 * k + 1) := by
    induction k with
    | zero => simp [qFact]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hq : qFact (2 * (m + 1) + 1) =
          qFact (2 * m + 1) * qInt (2 * m + 2) * qInt (2 * m + 3) := by
        have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
        rw [h1, qFact, qFact]
      rw [hq]
      rcases ih with ⟨c, hc⟩
      refine ⟨c * qInt (2 * m + 2), ?_⟩
      rw [hc]; ring
  have hq : qFact (2 * k + 4) =
      qFact (2 * k + 1) * qInt (2 * k + 2) * qInt (2 * k + 3) * qInt (2 * k + 4) := by
    have h1 : 2 * k + 4 = (2 * k + 1) + 1 + 1 + 1 := by omega
    rw [h1, qFact, qFact, qFact]
  rw [hq]
  rcases hodd_dvd with ⟨c, hc⟩
  refine ⟨c * qInt (2 * k + 3) * qInt (2 * k + 4), ?_⟩
  rw [hc]; ring

/-- `etaPerm k` belongs to Problem **26(c)** (`IsCyclotomicProduct`) for every `k : ℕ`. -/
public theorem isCyclotomicProduct_etaPerm (k : ℕ) :
    IsCyclotomicProduct (rankGenLower (etaPerm k)) :=
  isCyclotomicProduct_of_dividesQFact (dividesQFact_etaPerm k)

/-- `etaPerm k` belongs to Problem **26(a)** (`IsRankSymmetric`) for every `k : ℕ`. -/
public theorem isRankSymmetric_etaPerm (k : ℕ) : IsRankSymmetric (etaPerm k) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_etaPerm k)

/-- `etaPerm k` is **rank-symmetric AND rank-unimodal** for every `k : ℕ`. -/
public theorem isRankSymmetricUnimodal_etaPerm (k : ℕ) :
    IsRankSymmetricUnimodal (etaPerm k) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_etaPerm]
  have h1 := symmetricUnimodalPoly_qInt (m := 2 * k + 2) (by omega)
  have h2 := symmetricUnimodalPoly_prod_qInt (Finset.range k) (fun j ↦ 2 * j + 3)
    (fun _ _ ↦ by omega)
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) h2.2.2
    (nonnegPoly_qInt (2 * k + 2)) h2.2.1 h1 h2.1

/-- **Upgraded All-`n ≥ 7` Flagship Theorem (Both Odd AND Even `n`!)**:
For EVERY `n ≥ 7` (combining `spiralPerm` for odd `n` and `etaPerm` for even `n`),
there exists a permutation `π ∈ S_n` which is simultaneously:
1. **Strictly simple** (an irreducible atom of substitution decomposition),
2. **Non-separable**, **not an involution**, and **not a reverse-complement involution**,
3. **NOT poset-self-dual** (`Λ_π ≇ Λ_π^{op}`),
YET simultaneously satisfies:
4. `DividesQFact π` (**Problem 26(b)**),
5. `IsCyclotomicProduct (rankGenLower π)` (**Problem 26(c)**),
6. `IsRankSymmetric π` (**Problem 26(a)**), and
7. `IsRankSymmetricUnimodal π` (**Rank-Symmetric Unimodality**)! -/
public theorem exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact_of_ge_seven
    {n : ℕ} (hn : 7 ≤ n) :
    ∃ π : Perm (Fin n),
      IsSimple π ∧
      ¬ IsSeparable π ∧
      π⁻¹ ≠ π ∧
      π⁻¹ ≠ reversePerm * π * reversePerm ∧
      ¬ IsSelfDualLowerInterval π ∧
      DividesQFact π ∧
      IsCyclotomicProduct (rankGenLower π) ∧
      IsRankSymmetric π ∧
      IsRankSymmetricUnimodal π := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · rw [show m + m = 2 * (m - 2) + 4 by omega]
    exact ⟨etaPerm (m - 2),
      isSimple_etaPerm (by omega),
      not_isSeparable_etaPerm (by omega),
      not_involution_etaPerm (by omega),
      not_rcInvolution_etaPerm (by omega),
      not_isSelfDualLowerInterval_etaPerm (by omega),
      dividesQFact_etaPerm (m - 2),
      isCyclotomicProduct_etaPerm (m - 2),
      isRankSymmetric_etaPerm (m - 2),
      isRankSymmetricUnimodal_etaPerm (m - 2)⟩
  · exact exists_simple_nonSelfDual_rankSymmetric_unimodal_dividesQFact (by omega)

end WeakBruhat
