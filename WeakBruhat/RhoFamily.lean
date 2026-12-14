/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily
public import WeakBruhat.Family24153Master

/-!
# Infinite Simple Non-Self-Dual Family `ρ_k ∈ S_{2k+3}` Separating `26(b) ⊊ 26(c)` (Orbits #6 & #7)

This file cracks and generalizes Orbits #6 (`3746152`) and #7 (`4627513`) of the 7 simple
rank-symmetric orbits in `S_7` to the explicit infinite simple family
$$\rho_k = (4, 6, \dots, 2k+2,\; 2,\; 2k+3, 2k+1, \dots, 5,\; 1, 3) \in \mathfrak{S}_{2k+3}$$
for every `k : ℕ` (`k = 2` is Orbit #7 `4627513`; `k = 3` is `S_9` `26(c)\26(b)` Orbit #5).

Main theorems proved with zero `sorry`, zero `native_decide`, standard axioms only:
* `rankGenLower_rhoPerm`: exact closed-form rank generating polynomial via a 2-element
  `insertFin` peeling bijection onto `lowerInterval (spiralPerm k)` and `rhoSum_eq_prod_qInt`:
  $$F(\Lambda_{\rho_k}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q
    = [4]_q [6]_q \cdots [2k]_q [2k+2]_q^2.$$
* `isSimple_rhoPerm` (`k ≥ 1`), `not_isSeparable_rhoPerm` (`k ≥ 1`), `not_involution_rhoPerm` (`k ≥ 2`),
  `not_rcInvolution_rhoPerm`,
  `not_isSelfDualLowerInterval_rhoPerm` (`k ≥ 2`, via `adjPosDescentCount = k - 1 ≠ 0 = adjValDescentCount`).
* `isCyclotomicProduct_rhoPerm`, `isRankSymmetric_rhoPerm`, `isRankSymmetricUnimodal_rhoPerm`.
* `not_dividesQFact_rhoPerm` (`k ≥ 2`): `Φ_{2k+2}^2 ∣ F(Λ_{ρ_k}, q)` while `Φ_{2k+2}^2 ∤ [2k+3]!_q`.
* **Flagship Theorem** (`exists_simple_nonSelfDual_isCyclotomicProduct_not_dividesQFact`):
  for every `k ≥ 2` (every odd `n = 2k + 3 ≥ 7`), `26(b) ⊊ 26(c)` is already witnessed by a
  **strictly simple, non-self-dual, rank-symmetric, rank-unimodal** permutation!
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Definition, inverse, and inversion set of `rhoPerm k` -/

public def rhoFunVal (k i : ℕ) : ℕ :=
  if i < k then 2 * i + 3
  else if i = k then 1
  else if i < 2 * k + 1 then 2 * (2 * k - i + 2)
  else if i = 2 * k + 1 then 0
  else 2

public def rhoInvVal (k v : ℕ) : ℕ :=
  if v = 0 then 2 * k + 1
  else if v = 1 then k
  else if v = 2 then 2 * k + 2
  else if v % 2 = 1 then (v - 3) / 2
  else 2 * k + 2 - v / 2

/-- The infinite simple `26(c) \ 26(b)` permutation
`ρ_k = (4, 6, ..., 2k+2, 2, 2k+3, 2k+1, ..., 5, 1, 3) ∈ S_{2k+3}`
(0-indexed: `i < k ↦ 2*i+3`, `i = k ↦ 1`, `k < i < 2*k+1 ↦ 2*(2*k-i+2)`,
`i = 2*k+1 ↦ 0`, `i = 2*k+2 ↦ 2`). -/
public def rhoPerm (k : ℕ) : Perm (Fin (2 * k + 3)) where
  toFun i := ⟨rhoFunVal k i.val, by have := i.isLt; unfold rhoFunVal; split_ifs <;> omega⟩
  invFun v := ⟨rhoInvVal k v.val, by have := v.isLt; unfold rhoInvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; change rhoInvVal k (rhoFunVal k i.val) = i.val
    unfold rhoFunVal; split_ifs <;> (unfold rhoInvVal; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt
    ext; change rhoFunVal k (rhoInvVal k v.val) = v.val
    unfold rhoInvVal; split_ifs <;> (unfold rhoFunVal; split_ifs <;> first | contradiction | omega)

private lemma rhoPerm_apply_val (k : ℕ) (i : Fin (2 * k + 3)) :
    (rhoPerm k i).val =
      if i.val < k then 2 * i.val + 3
      else if i.val = k then 1
      else if i.val < 2 * k + 1 then 2 * (2 * k - i.val + 2)
      else if i.val = 2 * k + 1 then 0
      else 2 := rfl

private lemma rhoPerm_symm_val (k : ℕ) (v : Fin (2 * k + 3)) :
    ((rhoPerm k).symm v).val =
      if v.val = 0 then 2 * k + 1
      else if v.val = 1 then k
      else if v.val = 2 then 2 * k + 2
      else if v.val % 2 = 1 then (v.val - 3) / 2
      else 2 * k + 2 - v.val / 2 := rfl

/-- Exact order-preserving value embedding `{0, ..., 2k} ↪ {0, ..., 2k+2}` skipping `0` and `2`:
`0 ↦ 1` and `x ≥ 1 ↦ x + 2`. -/
private def liftRhoVal {k : ℕ} (x : Fin (2 * k + 1)) : Fin (2 * k + 3) :=
  if h : x.val = 0 then ⟨1, by omega⟩ else ⟨x.val + 2, by have := x.isLt; omega⟩

private lemma liftRhoVal_val {k : ℕ} (x : Fin (2 * k + 1)) :
    (liftRhoVal x).val = if x.val = 0 then 1 else x.val + 2 := by
  unfold liftRhoVal; split_ifs <;> rfl

private lemma liftRhoVal_strictMono {k : ℕ} {x y : Fin (2 * k + 1)} :
    liftRhoVal x < liftRhoVal y ↔ x < y := by
  simp only [Fin.lt_def, liftRhoVal_val]
  split_ifs <;> omega

private lemma liftRhoVal_injective {k : ℕ} : Function.Injective (@liftRhoVal k) := by
  intro x y h
  have hv := congrArg Fin.val h
  simp only [liftRhoVal_val] at hv
  apply Fin.ext; split_ifs at hv <;> omega

private lemma liftRhoVal_ne_zero {k : ℕ} (x : Fin (2 * k + 1)) :
    liftRhoVal x ≠ ⟨0, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftRhoVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftRhoVal_ne_two {k : ℕ} (x : Fin (2 * k + 1)) :
    liftRhoVal x ≠ ⟨2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftRhoVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma exists_liftRhoVal_of_ne {k : ℕ} {v : Fin (2 * k + 3)}
    (h0 : v ≠ ⟨0, by omega⟩) (h2 : v ≠ ⟨2, by omega⟩) :
    ∃ x : Fin (2 * k + 1), liftRhoVal x = v := by
  have hv0 : v.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv2 : v.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
  have hvlt := v.isLt
  by_cases hv1 : v.val = 1
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftRhoVal_val, hv1])⟩
  · exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by
      simp only [liftRhoVal_val]
      simp only [show v.val - 2 ≠ 0 by omega, ↓reduceIte]; omega)⟩

/-- Exact characterization of the inversion set of `rhoPerm k`. -/
public lemma mem_invSet_rhoPerm (k : ℕ) (a b : Fin (2 * k + 3)) :
    (a, b) ∈ invSet (rhoPerm k) ↔
      a < b ∧
        ((a.val = 0 ∧ b.val ≠ 2) ∨
         (a.val = 1 ∧ 3 ≤ b.val ∧ b.val % 2 = 1) ∨
         a.val = 2 ∨
         (4 ≤ a.val ∧ a.val % 2 = 0)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    have hplt := Fin.lt_def.mp hpos
    rw [rhoPerm_symm_val, rhoPerm_symm_val] at hplt
    split_ifs at hplt <;> omega
  · rintro ⟨hab, hcond⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, rhoPerm_symm_val, rhoPerm_symm_val]
    split_ifs <;> omega

/-- `liftRhoVal` is an exact order-embedding of `invSet (spiralPerm k)` into `invSet (rhoPerm k)`. -/
private lemma mem_invSet_rhoPerm_liftRhoVal (k : ℕ) (x y : Fin (2 * k + 1)) :
    (liftRhoVal x, liftRhoVal y) ∈ invSet (rhoPerm k) ↔ (x, y) ∈ invSet (spiralPerm k) := by
  rw [mem_invSet_rhoPerm, mem_invSet_spiralPerm, liftRhoVal_strictMono]
  simp only [liftRhoVal_val]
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

/-! ## Section 2: Structural non-triviality (simple, non-involution, non-rc-involution, non-self-dual) -/

/-- `rhoPerm k` is **strictly simple** for every `k ≥ 1` (`n = 2k + 3 ≥ 5`). -/
public theorem isSimple_rhoPerm {k : ℕ} (hk : 1 ≤ k) : IsSimple (rhoPerm k) := by
  intro i j lo hij hj hlen hblock
  have hmem : ∀ (t : ℕ) (ht : t < 2 * k + 3),
      (i ≤ t ∧ t ≤ j) ↔
        (lo ≤ (rhoPerm k ⟨t, ht⟩).val ∧ (rhoPerm k ⟨t, ht⟩).val ≤ lo + (j - i)) :=
    fun t ht ↦ hblock ⟨t, ht⟩
  by_cases hk_in : i ≤ k ∧ k ≤ j
  · have h1 := (hmem k (by omega)).mp hk_in
    rw [rhoPerm_apply_val] at h1
    simp only [lt_irrefl, ↓reduceIte] at h1
    by_cases hkj : k < j
    · have hmax := (hmem (k + 1) (by omega)).mp ⟨by omega, by omega⟩
      rw [rhoPerm_apply_val] at hmax
      simp only [show ¬ k + 1 < k by omega, show k + 1 ≠ k by omega,
        show k + 1 < 2 * k + 1 by omega, ↓reduceIte] at hmax
      have hmax_eq : 2 * (2 * k - (k + 1) + 2) = 2 * k + 2 := by omega
      rw [hmax_eq] at hmax
      have hlo1 : lo = 1 := by omega
      have hji : j - i = 2 * k + 1 := by omega
      have h2in : 2 * k + 2 ≤ j := by
        have h2 := (hmem (2 * k + 2) (by omega)).mpr (by
          rw [rhoPerm_apply_val]; dsimp only; split_ifs <;> omega)
        exact h2.2
      have hi1 : i = 1 := by omega
      have h0in := (hmem (2 * k + 1) (by omega)).mp ⟨by omega, by omega⟩
      rw [rhoPerm_apply_val] at h0in
      simp only [show ¬ 2 * k + 1 < k by omega, show 2 * k + 1 ≠ k by omega,
        show ¬ 2 * k + 1 < 2 * k + 1 by omega, ↓reduceIte] at h0in
      omega
    · have hprev := (hmem (k - 1) (by omega)).mp ⟨by omega, by omega⟩
      rw [rhoPerm_apply_val] at hprev
      simp only [show k - 1 < k by omega, ↓reduceIte] at hprev
      omega
  · by_cases hjk : j < k
    · have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
      have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
      rw [rhoPerm_apply_val] at hi_v hj_v
      simp only [show i < k by omega, show j < k by omega, ↓reduceIte] at hi_v hj_v
      omega
    · have hki : k < i := by omega
      by_cases hj2k : j < 2 * k + 1
      · have hi_v := (hmem i (by omega)).mp ⟨le_rfl, by omega⟩
        have hj_v := (hmem j (by omega)).mp ⟨by omega, le_rfl⟩
        rw [rhoPerm_apply_val] at hi_v hj_v
        simp only [show ¬ i < k by omega, show i ≠ k by omega, show i < 2 * k + 1 by omega,
          show ¬ j < k by omega, show j ≠ k by omega, show j < 2 * k + 1 by omega, ↓reduceIte] at hi_v hj_v
        omega
      · by_cases hi2k1 : i = 2 * k + 1
        · have h0_v := (hmem (2 * k + 1) (by omega)).mp ⟨by omega, by omega⟩
          have h2_v := (hmem (2 * k + 2) (by omega)).mp ⟨by omega, by omega⟩
          rw [rhoPerm_apply_val] at h0_v h2_v
          simp only [show ¬ 2 * k + 1 < k by omega, show 2 * k + 1 ≠ k by omega,
            show ¬ 2 * k + 1 < 2 * k + 1 by omega,
            show ¬ 2 * k + 2 < k by omega, show 2 * k + 2 ≠ k by omega,
            show ¬ 2 * k + 2 < 2 * k + 1 by omega, show 2 * k + 2 ≠ 2 * k + 1 by omega, ↓reduceIte] at h0_v h2_v
          omega
        · have h0_v := (hmem (2 * k + 1) (by omega)).mp ⟨by omega, by omega⟩
          have h4_v := (hmem (2 * k) (by omega)).mp ⟨by omega, by omega⟩
          rw [rhoPerm_apply_val] at h0_v h4_v
          simp only [show ¬ 2 * k + 1 < k by omega, show 2 * k + 1 ≠ k by omega,
            show ¬ 2 * k + 1 < 2 * k + 1 by omega,
            show ¬ 2 * k < k by omega, show 2 * k ≠ k by omega,
            show 2 * k < 2 * k + 1 by omega, ↓reduceIte] at h0_v h4_v
          have h1_in := (hmem k (by omega)).mpr (by
            rw [rhoPerm_apply_val]; simp only [lt_irrefl, ↓reduceIte]; omega)
          omega

/-- `rhoPerm k` is NOT separable for any `k ≥ 1` (`2k + 3 ≥ 5 ≥ 4` and simple). -/
public theorem not_isSeparable_rhoPerm {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSeparable (rhoPerm k) :=
  not_isSeparable_of_isSimple (by omega) (isSimple_rhoPerm hk)

/-- `rhoPerm k` is NOT an involution for any `k ≥ 2`. -/
public theorem not_involution_rhoPerm {k : ℕ} (hk : 2 ≤ k) :
    (rhoPerm k)⁻¹ ≠ rhoPerm k := by
  intro h
  have h0 : (rhoPerm k (rhoPerm k ⟨0, by omega⟩)).val = 0 := by
    have := congrArg (fun p : Perm (Fin (2 * k + 3)) ↦ (p (rhoPerm k ⟨0, by omega⟩)).val) h
    simpa using this.symm
  have hr0 : rhoPerm k ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
    apply Fin.ext; rw [rhoPerm_apply_val]; simp [show 0 < k by omega]
  rw [hr0, rhoPerm_apply_val] at h0
  dsimp only at h0
  split_ifs at h0
  all_goals omega

/-- `rhoPerm k` is NOT a reverse-complement involution for ANY `k : ℕ`. -/
public theorem not_rcInvolution_rhoPerm (k : ℕ) :
    (rhoPerm k)⁻¹ ≠ reversePerm * rhoPerm k * reversePerm := by
  intro h
  have h0 := congrArg (fun p : Perm (Fin (2 * k + 3)) ↦ (p ⟨0, by omega⟩).val) h
  change ((rhoPerm k).symm ⟨0, by omega⟩).val =
      (reversePerm (rhoPerm k (reversePerm ⟨0, by omega⟩))).val at h0
  rw [rhoPerm_symm_val] at h0
  simp only [↓reduceIte] at h0
  have hrev0 : reversePerm (⟨0, by omega⟩ : Fin (2 * k + 3)) = ⟨2 * k + 2, by omega⟩ := by
    apply Fin.ext
    simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev]
    omega
  rw [hrev0] at h0
  have hr : rhoPerm k ⟨2 * k + 2, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext; rw [rhoPerm_apply_val]; dsimp only; split_ifs <;> omega
  rw [hr] at h0
  simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev] at h0
  omega

/-- `adjValDescentCount (rhoPerm k) = 0` for EVERY `k : ℕ`. -/
public theorem adjValDescentCount_rhoPerm (k : ℕ) :
    adjValDescentCount (rhoPerm k) = 0 := by
  unfold adjValDescentCount adjValDescentSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rintro ⟨hi, h1, h2⟩
  have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
  have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
  rw [rhoPerm_symm_val, rhoPerm_symm_val] at h1' h2'
  dsimp only at h1' h2'
  split_ifs at h1' h2' <;> omega

/-- `adjPosDescentCount (rhoPerm k) = k - 1` for every `k ≥ 1`. -/
public theorem adjPosDescentCount_rhoPerm {k : ℕ} (hk : 1 ≤ k) :
    adjPosDescentCount (rhoPerm k) = k - 1 := by
  rw [adjPosDescentCount_eq]
  have hmem_iff : ∀ i : Fin (2 * k + 3),
      (∃ hi : i.val + 2 < 2 * k + 3,
        rhoPerm k ⟨i.val + 1, by omega⟩ < rhoPerm k i ∧
        rhoPerm k ⟨i.val + 2, hi⟩ < rhoPerm k ⟨i.val + 1, by omega⟩) ↔
      (k + 1 ≤ i.val ∧ i.val ≤ 2 * k - 1) := by
    intro i
    have hilt := i.isLt
    constructor
    · rintro ⟨hi, h1, h2⟩
      have h1' := Fin.lt_def.mp h1
      have h2' := Fin.lt_def.mp h2
      rw [rhoPerm_apply_val, rhoPerm_apply_val] at h1' h2'
      dsimp only at h1' h2'
      split_ifs at h1' h2' <;> omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, ?_⟩ <;>
      · rw [Fin.lt_def, rhoPerm_apply_val, rhoPerm_apply_val]
        dsimp only; split_ifs <;> omega
  calc _ = ((Finset.univ : Finset (Fin (2 * k + 3))).filter fun i ↦
              k + 1 ≤ i.val ∧ i.val ≤ 2 * k - 1).card := by
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
    _ = (Finset.range (k - 1)).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨k + 1 + a, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
            · intro a₁ _ a₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
            · intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
              exact ⟨i.val - (k + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    _ = k - 1 := Finset.card_range _

/-- **Universal Non-Self-Duality Theorem for `rhoPerm k`**: for EVERY `k ≥ 2`,
`Λ_{ρ_k}` is NOT poset-self-dual (`Λ_{ρ_k} ≇ Λ_{ρ_k}^{op}`). -/
public theorem not_isSelfDualLowerInterval_rhoPerm {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSelfDualLowerInterval (rhoPerm k) := by
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  rw [adjPosDescentCount_rhoPerm (by omega), adjValDescentCount_rhoPerm] at heq
  omega

/-! ## Section 3: Exact 2-element `insertFin` peeling bijection & `rankGenLower_rhoPerm` -/

/-- Exact rank generating polynomial of `rhoPerm k` for EVERY `k : ℕ`:
$$F(\Lambda_{\rho_k}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q
  = [4]_q [6]_q \cdots [2k]_q [2k+2]_q^2.$$ -/
public theorem rankGenLower_rhoPerm (k : ℕ) :
    rankGenLower (rhoPerm k) =
      qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 2)) := by
  classical
  rw [← rhoSum_eq_prod_qInt k]
  -- Parameter domain: triples `(v, j, i)` with `v ∈ lowerInterval (spiralPerm k)`,
  -- `(v.symm 0).val < j.val`, `i.val ≤ j.val`.
  let T : Finset (Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) :=
    (lowerInterval (spiralPerm k) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      (t.1.symm ⟨0, by omega⟩).val < t.2.1.val ∧ t.2.2.val ≤ t.2.1.val
  -- Helper: build `Fin (2*k+3) → Fin (2*k+3)` from `(v, j, i)` by two `insertFin` steps.
  let mkFun (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) :
      Fin (2 * k + 3) → Fin (2 * k + 3) :=
    insertFin t.2.2 ⟨0, by omega⟩
      (insertFin t.2.1 ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftRhoVal (t.1 p)))
  have hmkFun_bij : ∀ t, Function.Bijective (mkFun t) := by
    intro ⟨v, j, i⟩
    apply Finite.injective_iff_bijective.mp
    intro p₁ p₂ heq
    by_cases h1 : p₁ = i <;> by_cases h2 : p₂ = i
    · rw [h1, h2]
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq h2
      rw [h1] at heq
      simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      by_cases hq2 : q₂ = j
      · rw [hq2, insertFin_apply_same] at heq
        have := congrArg Fin.val heq; simp at this
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [insertFin_apply_succAbove] at heq
        exact absurd heq.symm (liftRhoVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq h1
      rw [h2] at heq
      simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at heq
      by_cases hq1 : q₁ = j
      · rw [hq1, insertFin_apply_same] at heq
        have := congrArg Fin.val heq; simp at this
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        rw [insertFin_apply_succAbove] at heq
        exact absurd heq (liftRhoVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq h2
      simp only [mkFun, insertFin_apply_succAbove] at heq
      congr 1
      by_cases hq1 : q₁ = j <;> by_cases hq2 : q₂ = j
      · rw [hq1, hq2]
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [hq1, insertFin_apply_same, insertFin_apply_succAbove] at heq
        exact absurd heq.symm (liftRhoVal_ne_two _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        rw [hq2, insertFin_apply_same, insertFin_apply_succAbove] at heq
        exact absurd heq (liftRhoVal_ne_two _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq1
        obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq2
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at heq
        congr 1
        exact v.injective (liftRhoVal_injective heq)
  let mkPerm (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) :
      Perm (Fin (2 * k + 3)) :=
    Equiv.ofBijective (mkFun t) (hmkFun_bij t)
  -- Inverse map: peel `0` (at `i = u.symm 0`), then peel `2` (at `j` where `f1 j = 2`), then pull back via `liftRhoVal`.
  let peel (u : Perm (Fin (2 * k + 3))) :
      Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3) :=
    let i := u.symm ⟨0, by omega⟩
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 3) := removeFin i u
    let j : Fin (2 * k + 2) :=
      if h : ∃ q, f1 q = ⟨2, by omega⟩ then h.choose else ⟨0, by omega⟩
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 3) := removeFin j f1
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftRhoVal x = f0 p then h.choose else ⟨0, by omega⟩
    let v : Perm (Fin (2 * k + 1)) :=
      if hb : Function.Bijective g then Equiv.ofBijective g hb else 1
    (v, j, i)
  -- Helper lemmas describing `peel u` for EVERY `u : Perm (Fin (2*k+3))`!
  have hpeel_spec : ∀ u : Perm (Fin (2 * k + 3)),
      let t := peel u
      t.2.2 = u.symm ⟨0, by omega⟩ ∧
      t.2.2.succAbove t.2.1 = u.symm ⟨2, by omega⟩ ∧
      (∀ p : Fin (2 * k + 1), liftRhoVal (t.1 p) = u (t.2.2.succAbove (t.2.1.succAbove p))) := by
    intro u
    let i := u.symm ⟨0, by omega⟩
    let f1 : Fin (2 * k + 2) → Fin (2 * k + 3) := removeFin i u
    have hf1_inj : Function.Injective f1 := u.injective.comp (Fin.succAbove_right_injective)
    have hne_02 : u.symm ⟨2, by omega⟩ ≠ i := by
      intro h; have := congrArg Fin.val (u.symm.injective h); simp at this
    have hex_j : ∃ q : Fin (2 * k + 2), f1 q = ⟨2, by omega⟩ := by
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_02
      exact ⟨q, by simp [f1, removeFin, hq]⟩
    let j : Fin (2 * k + 2) := hex_j.choose
    have hj_eq : f1 j = ⟨2, by omega⟩ := hex_j.choose_spec
    have hj_succ : i.succAbove j = u.symm ⟨2, by omega⟩ :=
      u.injective (by simpa [f1, removeFin] using hj_eq)
    let f0 : Fin (2 * k + 1) → Fin (2 * k + 3) := removeFin j f1
    have hf0_ne0 : ∀ p, f0 p ≠ ⟨0, by omega⟩ := by
      intro p hp
      have : i.succAbove (j.succAbove p) = i :=
        u.injective (by simpa [f0, f1, removeFin, i] using hp)
      exact Fin.succAbove_ne i (j.succAbove p) this
    have hf0_ne2 : ∀ p, f0 p ≠ ⟨2, by omega⟩ := by
      intro p hp
      have : j.succAbove p = j := hf1_inj (by simpa [f0, removeFin, hj_eq] using hp)
      exact Fin.succAbove_ne j p this
    have hex_g : ∀ p, ∃ x : Fin (2 * k + 1), liftRhoVal x = f0 p :=
      fun p ↦ exists_liftRhoVal_of_ne (hf0_ne0 p) (hf0_ne2 p)
    let g : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦
      if h : ∃ x, liftRhoVal x = f0 p then h.choose else ⟨0, by omega⟩
    have hg_lift : ∀ p, liftRhoVal (g p) = f0 p := by
      intro p; simp only [g, hex_g p, ↓reduceDIte]; exact (hex_g p).choose_spec
    have hg_bij : Function.Bijective g := by
      apply Finite.injective_iff_bijective.mp
      intro p₁ p₂ h
      have h1 : f0 p₁ = f0 p₂ := by rw [← hg_lift p₁, ← hg_lift p₂, h]
      exact Fin.succAbove_right_injective (hf1_inj h1)
    have hpeel_eq : peel u = (Equiv.ofBijective g hg_bij, j, i) := by
      simp only [peel, i, f1, hex_j, ↓reduceDIte, j, f0, g, hg_bij]
    rw [hpeel_eq]
    refine ⟨rfl, hj_succ, fun p ↦ ?_⟩
    simpa [Equiv.ofBijective_apply, f0, f1, removeFin] using hg_lift p
  -- Weight formula for `mkPerm t` when `t ∈ T`:
  have hmkPerm_length : ∀ t ∈ T, length (mkPerm t) = length t.1 + (t.2.1.val - 1) + t.2.2.val := by
    rintro ⟨v, j, i⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨_, hvj, hij⟩
    dsimp only at hvj hij ⊢
    rw [← funcInv_perm (mkPerm (v, j, i))]
    change funcInv (insertFin i ⟨0, by omega⟩
      (insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftRhoVal (v p)))) = _
    rw [funcInv_insertFin, funcInv_insertFin]
    -- Step A: `funcInv (liftRhoVal ∘ v) = length v`
    have hA : funcInv (fun p : Fin (2 * k + 1) ↦ liftRhoVal (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      congr 1; ext ⟨p₁, p₂⟩
      simp only [Finset.mem_filter, liftRhoVal_strictMono]
    -- Step B: elements `< j` with `2 < liftRhoVal (v p)` = all `j.val` elements except `v.symm 0`!
    have hB1 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        p.val < j.val ∧ ⟨2, by omega⟩ < liftRhoVal (v p)).card = j.val - 1 := by
      let Slt := (Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦ p.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have h0mem : v.symm ⟨0, by omega⟩ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have heq_erase :
          ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
              p.val < j.val ∧ ⟨2, by omega⟩ < liftRhoVal (v p)) =
          Slt.erase (v.symm ⟨0, by omega⟩) := by
        ext p
        simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpj, hgt⟩
          refine ⟨?_, hpj⟩
          intro hpeq; rw [hpeq, v.apply_symm_apply] at hgt
          have := Fin.lt_def.mp hgt; simp [liftRhoVal_val] at this
        · rintro ⟨hpne, hpj⟩
          refine ⟨hpj, ?_⟩
          have hvne : (v p).val ≠ 0 := by
            intro h; exact hpne (v.injective (by rw [v.apply_symm_apply]; exact Fin.ext h))
          rw [Fin.lt_def, liftRhoVal_val]; simp only [hvne, ↓reduceIte]; omega
      rw [heq_erase, Finset.card_erase_of_mem h0mem, hSlt_card]
    -- Step C: elements `≥ j` with `liftRhoVal (v p) < 2` is EMPTY (only `v p = 0` has `liftRhoVal < 2`, and `v.symm 0 < j`)!
    have hB2 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        j.val ≤ p.val ∧ liftRhoVal (v p) < ⟨2, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      rcases h with ⟨hge, hlt⟩
      have hlt' := Fin.lt_def.mp hlt
      simp only [liftRhoVal_val] at hlt'
      have hv0 : (v p).val = 0 := by split_ifs at hlt' <;> omega
      have hpeq : p = v.symm ⟨0, by omega⟩ := v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hv0)
      rw [hpeq] at hge; omega
    -- Step D: elements `< i` with `0 < f1 q` = all `i.val` elements!
    have hC1 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        q.val < i.val ∧
          ⟨0, by omega⟩ < insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftRhoVal (v p)) q).card =
        i.val := by
      have hall : ∀ q : Fin (2 * k + 2),
          ⟨0, by omega⟩ < insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftRhoVal (v p)) q := by
        intro q
        by_cases hq : q = j
        · rw [hq, insertFin_apply_same]; exact Fin.lt_def.mpr (by dsimp; omega)
        · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
          rw [insertFin_apply_succAbove]
          exact Fin.lt_def.mpr (by rw [liftRhoVal_val]; split_ifs <;> dsimp <;> omega)
      calc _ = (Finset.range i.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hall _⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = i.val := Finset.card_range _
    -- Step E: elements `≥ i` with `f1 q < 0` is EMPTY!
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        i.val ≤ q.val ∧
          insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftRhoVal (v p)) q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h; exact absurd (Fin.lt_def.mp h.2) (by dsimp; omega)
    rw [hA, hB1, hB2, hC1, hC2]
    omega
  -- Factor out `peel` membership and left-inverse so they are proved once and reused cleanly!
  have hpeel_mem : ∀ u ∈ lowerInterval (rhoPerm k), peel u ∈ T := by
    intro u hu
    have hsub : invSet u ⊆ invSet (rhoPerm k) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 3), a < b →
        (a, b) ∉ invSet (rhoPerm k) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    rcases hpeel_spec u with ⟨hi_eq, hj_eq, hv_eq⟩
    set v := (peel u).1
    set j := (peel u).2.1
    set i := (peel u).2.2
    have hv_low : v ∈ lowerInterval (spiralPerm k) := by
      rw [mem_lowerInterval]
      intro ⟨x, y⟩ hxy
      rw [mem_invSet_mk] at hxy
      rw [← mem_invSet_rhoPerm_liftRhoVal]
      apply hsub
      rw [mem_invSet_mk]
      refine ⟨liftRhoVal_strictMono.mpr hxy.1, ?_⟩
      have hux : u.symm (liftRhoVal x) = i.succAbove (j.succAbove (v.symm x)) := by
        have := hv_eq (v.symm x); rw [v.apply_symm_apply] at this
        exact u.injective (by rw [u.apply_symm_apply, this])
      have huy : u.symm (liftRhoVal y) = i.succAbove (j.succAbove (v.symm y)) := by
        have := hv_eq (v.symm y); rw [v.apply_symm_apply] at this
        exact u.injective (by rw [u.apply_symm_apply, this])
      rw [hux, huy]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr hxy.2)
    have hij : i.val ≤ j.val := by
      have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
        hnot_inv _ _ (Fin.lt_def.mpr (by dsimp; omega)) (by rw [mem_invSet_rhoPerm]; dsimp; omega)
      rw [← hi_eq, ← hj_eq] at h02
      exact (lt_succAbove_iff i j).mp h02
    have hvj : (v.symm ⟨0, by omega⟩).val < j.val := by
      have h12 : u.symm ⟨1, by omega⟩ < u.symm ⟨2, by omega⟩ := by
        apply hnot_inv ⟨1, by omega⟩ ⟨2, by omega⟩
        · exact Fin.lt_def.mpr (by simp)
        · rw [mem_invSet_rhoPerm]
          rintro ⟨_, h⟩
          change (1 = 0 ∧ 2 ≠ 2) ∨ (1 = 1 ∧ 3 ≤ 2 ∧ 2 % 2 = 1) ∨ 1 = 2 ∨ (4 ≤ 1 ∧ 1 % 2 = 0) at h
          omega
      have hu1 : u.symm ⟨1, by omega⟩ = i.succAbove (j.succAbove (v.symm ⟨0, by omega⟩)) := by
        have := hv_eq (v.symm ⟨0, by omega⟩)
        rw [v.apply_symm_apply] at this
        have hlift0 : liftRhoVal (k := k) ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [liftRhoVal_val])
        rw [hlift0] at this
        exact u.injective (by rw [u.apply_symm_apply, this])
      rw [hu1, ← hj_eq] at h12
      exact (succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mp (Fin.succAbove_lt_succAbove_iff.mp h12)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hvj, hij⟩
  have hleft_inv : ∀ u : Perm (Fin (2 * k + 3)), mkPerm (peel u) = u := by
    intro u
    rcases hpeel_spec u with ⟨hi_eq, hj_eq, hv_eq⟩
    apply Equiv.Perm.ext
    intro p
    change insertFin (peel u).2.2 ⟨0, by omega⟩
      (insertFin (peel u).2.1 ⟨2, by omega⟩ (fun q ↦ liftRhoVal ((peel u).1 q))) p = u p
    by_cases hp : p = (peel u).2.2
    · rw [hp, insertFin_apply_same, hi_eq, u.apply_symm_apply]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
      rw [insertFin_apply_succAbove]
      by_cases hq : q = (peel u).2.1
      · rw [hq, insertFin_apply_same, hj_eq, u.apply_symm_apply]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [insertFin_apply_succAbove]
        exact hv_eq r
  -- Biject `lowerInterval (rhoPerm k)` with `T`!
  have hbij_sum :
      rankGenLower (rhoPerm k) =
        ∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val) := by
    rw [rankGenLower]
    refine Finset.sum_nbij' peel mkPerm hpeel_mem ?_ (fun u _ ↦ hleft_inv u) ?_ ?_
    · -- `mkPerm` maps `T` into `lowerInterval (rhoPerm k)`
      rintro ⟨v, j, i⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hvj, hij⟩
      have hv_low : v ∈ lowerInterval (spiralPerm k) := (Finset.mem_product.mp ht_mem).1
      have hv_sub : invSet v ⊆ invSet (spiralPerm k) := mem_lowerInterval.mp hv_low
      rw [mem_lowerInterval]
      intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab
      rw [mem_invSet_rhoPerm]
      refine ⟨hab.1, ?_⟩
      have hsymm0 : (mkPerm (v, j, i)).symm ⟨0, by omega⟩ = i := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i
        simp [mkFun, insertFin_apply_same]
      have hsymm2 : (mkPerm (v, j, i)).symm ⟨2, by omega⟩ = i.succAbove j := by
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨2, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
        simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hsymmLift : ∀ x : Fin (2 * k + 1),
          (mkPerm (v, j, i)).symm (liftRhoVal x) = i.succAbove (j.succAbove (v.symm x)) := by
        intro x
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change liftRhoVal x = mkFun (v, j, i) (i.succAbove (j.succAbove (v.symm x)))
        simp [mkFun, insertFin_apply_succAbove]
      by_cases ha0 : a.val = 0
      · left; refine ⟨ha0, ?_⟩
        intro hb2
        have hlt := hab.2
        have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        have hb_eq : b = ⟨2, by omega⟩ := Fin.ext hb2
        rw [ha_eq, hb_eq, hsymm0, hsymm2] at hlt
        exact lt_asymm hlt ((lt_succAbove_iff i j).mpr hij)
      · by_cases ha2 : a.val = 2
        · exact Or.inr (Or.inr (Or.inl ha2))
        · obtain ⟨x, hx⟩ := exists_liftRhoVal_of_ne (fun h ↦ ha0 (congrArg Fin.val h))
            (fun h ↦ ha2 (congrArg Fin.val h))
          by_cases hb2 : b.val = 2
          · have ha1 : a.val = 1 := by have := Fin.lt_def.mp hab.1; omega
            have hx0 : x = ⟨0, by omega⟩ := by
              have hlv := congrArg Fin.val hx; rw [liftRhoVal_val, ha1] at hlv
              apply Fin.ext; split_ifs at hlv <;> omega
            have hlt := hab.2
            rw [← hx, hx0, show b = ⟨2, by omega⟩ from Fin.ext hb2, hsymmLift, hsymm2] at hlt
            have hlt' : j < j.succAbove (v.symm ⟨0, by omega⟩) :=
              Fin.succAbove_lt_succAbove_iff.mp hlt
            exact absurd ((succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mpr hvj) (lt_asymm hlt')
          · have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hab.1; omega
            obtain ⟨y, hy⟩ := exists_liftRhoVal_of_ne (fun h ↦ hb0 (congrArg Fin.val h))
              (fun h ↦ hb2 (congrArg Fin.val h))
            have hxy_inv : (x, y) ∈ invSet v := by
              rw [mem_invSet_mk]
              refine ⟨liftRhoVal_strictMono.mp (by rw [hx, hy]; exact hab.1), ?_⟩
              have hlt := hab.2
              rw [← hx, ← hy, hsymmLift, hsymmLift] at hlt
              exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hlt)
            have hxy_sp := hv_sub hxy_inv
            have hrho := (mem_invSet_rhoPerm_liftRhoVal k x y).mpr hxy_sp
            rw [hx, hy, mem_invSet_rhoPerm] at hrho
            exact hrho.2
    · -- right inverse: `peel (mkPerm t) = t`
      rintro ⟨v, j, i⟩ _
      rcases hpeel_spec (mkPerm (v, j, i)) with ⟨hi_eq, hj_eq, hv_eq⟩
      have hi' : (peel (mkPerm (v, j, i))).2.2 = i := by
        rw [hi_eq]
        apply (mkPerm (v, j, i)).injective
        rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i
        simp [mkFun, insertFin_apply_same]
      have hj' : (peel (mkPerm (v, j, i))).2.1 = j := by
        apply Fin.succAbove_right_injective (p := i)
        calc i.succAbove (peel (mkPerm (v, j, i))).2.1
            = (peel (mkPerm (v, j, i))).2.2.succAbove (peel (mkPerm (v, j, i))).2.1 := by rw [hi']
          _ = (mkPerm (v, j, i)).symm ⟨2, by omega⟩ := hj_eq
          _ = i.succAbove j := by
                apply (mkPerm (v, j, i)).injective
                rw [(mkPerm (v, j, i)).apply_symm_apply]
                change ⟨2, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
                simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hv' : (peel (mkPerm (v, j, i))).1 = v := by
        apply Equiv.Perm.ext; intro p
        apply liftRhoVal_injective
        rw [hv_eq p, hi', hj']
        change mkFun (v, j, i) (i.succAbove (j.succAbove p)) = liftRhoVal (v p)
        simp [mkFun, insertFin_apply_succAbove]
      exact Prod.ext hv' (Prod.ext hj' hi')
    · -- weight match
      intro u hu
      conv_lhs => rw [← hleft_inv u]
      rw [hmkPerm_length (peel u) (hpeel_mem u hu)]
  rw [hbij_sum]
  -- Now evaluate the sum over `T` by summing over `v ∈ lowerInterval (spiralPerm k)`,
  -- grouped by `r = (v.symm 0).val ∈ Finset.range (k + 1)`!
  have hT_sum :
      (∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
      ∑ v ∈ lowerInterval (spiralPerm k),
        (Polynomial.X : Polynomial ℤ) ^ length v *
          ∑ j ∈ Finset.Icc ((v.symm ⟨0, by omega⟩).val + 1) (2 * k + 1),
            (Polynomial.X : Polynomial ℤ) ^ (j - 1) * qInt (j + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := lowerInterval (spiralPerm k))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      -- Fiber over `v` is pairs `(j, i)` with `(v.symm 0).val < j.val` and `i.val ≤ j.val`!
      have hfib :
          (∑ t ∈ T.filter (fun t ↦ t.1 = v),
              (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
          ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 2))).filter (fun j ↦ (v.symm ⟨0, by omega⟩).val < j.val),
            ∑ i ∈ (Finset.univ : Finset (Fin (2 * k + 3))).filter (fun i ↦ i.val ≤ j.val),
              (Polynomial.X : Polynomial ℤ) ^ (length v + (j.val - 1) + i.val) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ t.2.1)
          (t := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun j ↦ (v.symm ⟨0, by omega⟩).val < j.val)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : (v.symm ⟨0, by omega⟩).val < j.val := (Finset.mem_filter.mp hj).2
          refine Finset.sum_nbij' (fun t ↦ t.2.2) (fun i ↦ (v, j, i)) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, rfl⟩
            rcases Finset.mem_filter.mp htv with ⟨htT, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.2⟩
          · intro i hi
            have hij : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
               hj_lt, hij⟩, rfl⟩, rfl⟩
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rcases t with ⟨t1, t21, t22⟩
            dsimp only at htv1 htj ⊢
            rw [htv1, htj]
          · intro i _; rfl
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rw [htv1, htj]
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.1⟩
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun j ↦ j.val)
        (fun jn ↦ ⟨min jn (2 * k + 1), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro jn hjn
        rcases Finset.mem_Icc.mp hjn with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (v.symm ⟨0, by omega⟩).val < min jn (2 * k + 1); omega⟩
      · intro j _; apply Fin.ext; dsimp; have := j.isLt; omega
      · intro jn hjn; rcases Finset.mem_Icc.mp hjn with ⟨_, h2⟩; dsimp; omega
      · intro j hj
        have hinner_i :
            (∑ i ∈ (Finset.univ : Finset (Fin (2 * k + 3))).filter (fun i ↦ i.val ≤ j.val),
                (Polynomial.X : Polynomial ℤ) ^ (length v + (j.val - 1) + i.val)) =
            (Polynomial.X : Polynomial ℤ) ^ length v * ((Polynomial.X : Polynomial ℤ) ^ (j.val - 1) * qInt (j.val + 1)) := by
          rw [qInt, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_nbij'
            (fun i ↦ i.val)
            (fun a ↦ ⟨min a (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
          · intro a ha; rw [Finset.mem_range] at ha; have := j.isLt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro i _; apply Fin.ext; dsimp; have := i.isLt; omega
          · intro a ha; rw [Finset.mem_range] at ha; have := j.isLt; dsimp; omega
          · intro i _; rw [pow_add, pow_add, mul_assoc]
        exact hinner_i
    · intro t ht
      exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  rw [hT_sum]
  -- Group `v ∈ lowerInterval (spiralPerm k)` by `r = (v.symm 0).val ∈ range (k + 1)`!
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

/-! ## Section 4: `26(c)` membership, unimodality, and `¬ DividesQFact` (`26(b) ⊊ 26(c)`) -/

/-- `rhoPerm k` belongs to Problem **26(c)** (`IsCyclotomicProduct`) for every `k : ℕ`. -/
public theorem isCyclotomicProduct_rhoPerm (k : ℕ) :
    IsCyclotomicProduct (rankGenLower (rhoPerm k)) := by
  rw [rankGenLower_rhoPerm]
  have hprod : IsCyclotomicProduct (∏ j ∈ Finset.range k, qInt (2 * (j + 2))) := by
    induction k with
    | zero => simpa using isCyclotomicProduct_one
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact isCyclotomicProduct_mul ih (isCyclotomicProduct_qInt (by omega))
  exact isCyclotomicProduct_mul (isCyclotomicProduct_qInt (by omega)) hprod

/-- `rhoPerm k` belongs to Problem **26(a)** (`IsRankSymmetric`) for every `k : ℕ`. -/
public theorem isRankSymmetric_rhoPerm (k : ℕ) : IsRankSymmetric (rhoPerm k) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_rhoPerm k)

/-- `rhoPerm k` is **rank-symmetric AND rank-unimodal** for every `k : ℕ`. -/
public theorem isRankSymmetricUnimodal_rhoPerm (k : ℕ) :
    IsRankSymmetricUnimodal (rhoPerm k) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_rhoPerm]
  have h1 := symmetricUnimodalPoly_qInt (m := 2 * k + 2) (by omega)
  have h2 := symmetricUnimodalPoly_prod_qInt (Finset.range k) (fun j ↦ 2 * (j + 2))
    (fun _ _ ↦ by omega)
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) h2.2.2
    (nonnegPoly_qInt (2 * k + 2)) h2.2.1 h1 h2.1

/-- For EVERY `k ≥ 2`, `rhoPerm k` does **NOT** belong to Problem **26(b)**:
`Φ_{2k+2}^2` divides `F(Λ_{ρ_k}, q)`, whereas `Φ_{2k+2}^2` does NOT divide `[2k+3]!_q`. -/
public theorem not_dividesQFact_rhoPerm {k : ℕ} (hk : 2 ≤ k) :
    ¬ DividesQFact (rhoPerm k) := by
  intro hdvd
  rw [DividesQFact, rankGenLower_rhoPerm] at hdvd
  let d := 2 * k + 2
  let Φ := Polynomial.cyclotomic d ℤ
  have hd2 : 2 ≤ d := by omega
  have hprime : Prime Φ := (Polynomial.cyclotomic.irreducible (by omega : 0 < d)).prime
  -- Step 1: `Φ ^ 2 ∣ rankGenLower (rhoPerm k)` since `qInt d` appears BOTH outside and at `j = k - 1`!
  have hΦ_dvd_lhs : Φ ^ 2 ∣ qInt d * ∏ j ∈ Finset.range k, qInt (2 * (j + 2)) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hprod_split : (∏ j ∈ Finset.range k, qInt (2 * (j + 2))) =
        (∏ j ∈ Finset.range (k - 1), qInt (2 * (j + 2))) * qInt d := by
      conv_lhs => rw [hk_eq]
      rw [Finset.prod_range_succ]
      congr 1; congr 1; omega
    rw [hprod_split, sq]
    have h1 : Φ ∣ qInt d := (cyclotomic_dvd_qInt_iff hd2 (by omega)).mpr dvd_rfl
    have h2 : Φ * Φ ∣ qInt d * qInt d := mul_dvd_mul h1 h1
    exact dvd_trans h2 ⟨∏ j ∈ Finset.range (k - 1), qInt (2 * (j + 2)), by ring⟩
  have hdvd_fact : Φ ^ 2 ∣ qFact (2 * k + 3) := dvd_trans hΦ_dvd_lhs hdvd
  -- Step 2: `qFact (2*k+3) = ∏_{m ∈ Icc 1 (2k+3)} qInt m`; ONLY `m = d` is divisible by `d`!
  have hfact_prod : ∀ N : ℕ, qFact N = ∏ m ∈ Finset.Icc 1 N, qInt m := by
    intro N
    induction N with
    | zero => simp [qFact]
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ← ih, qFact, mul_comm]
  rw [hfact_prod] at hdvd_fact
  have hd_mem : d ∈ Finset.Icc 1 (2 * k + 3) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.mul_prod_erase _ _ hd_mem] at hdvd_fact
  have hnot_rest : ¬ (Φ ∣ ∏ m ∈ (Finset.Icc 1 (2 * k + 3)).erase d, qInt m) := by
    intro h
    rcases (hprime.dvd_finsetProd_iff _).mp h with ⟨m, hm, hm_dvd⟩
    have hne : m ≠ d := (Finset.mem_erase.mp hm).1
    rcases Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2 with ⟨hm1, hm2⟩
    have hdm : d ∣ m := (cyclotomic_dvd_qInt_iff hd2 hm1).mp hm_dvd
    rcases hdm with ⟨q, hq⟩
    have hq_ge1 : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · omega
      · omega
    have hq_le1 : q ≤ 1 := by
      by_contra h2
      have : d * 2 ≤ d * q := Nat.mul_le_mul_left d (by omega)
      omega
    have : q = 1 := by omega
    subst this; exact hne (by omega)
  -- Cancel the coprime cofactor from `Φ ^ 2 ∣ qInt d * rest` to get `Φ ^ 2 ∣ qInt d`!
  have hΦ2_dvd_qInt : Φ ^ 2 ∣ qInt d := by
    rw [sq] at hdvd_fact ⊢
    have h1 : Φ ∣ qInt d * ∏ m ∈ (Finset.Icc 1 (2 * k + 3)).erase d, qInt m :=
      dvd_trans ⟨Φ, rfl⟩ hdvd_fact
    rcases (hprime.dvd_or_dvd h1).resolve_right hnot_rest with ⟨R, hR⟩
    rw [hR] at hdvd_fact ⊢
    have hcancel : Φ ∣ R * ∏ m ∈ (Finset.Icc 1 (2 * k + 3)).erase d, qInt m := by
      apply (mul_dvd_mul_iff_left (Polynomial.cyclotomic_ne_zero d ℤ)).mp
      simpa [mul_assoc] using hdvd_fact
    exact mul_dvd_mul_left Φ ((hprime.dvd_or_dvd hcancel).resolve_right hnot_rest)
  exact not_cyclotomic_sq_dvd_qInt hd2 (by omega) hΦ2_dvd_qInt

/-- **Flagship Simple `26(b) ⊊ 26(c)` Theorem (Orbits #6 & #7 Generalized)**:
For EVERY `k ≥ 2` (i.e., every odd `n = 2k + 3 ≥ 7`), there exists a permutation
`π ∈ S_{2k + 3}` (namely `rhoPerm k`) which is:
1. **Strictly simple** (an irreducible atom of substitution decomposition),
2. **Neither an involution nor a reverse-complement involution**,
3. **NOT poset-self-dual** (`Λ_π ≇ Λ_π^{op}`),
4. **Cyclotomic** (**Problem 26(c)**), **rank-symmetric** (**Problem 26(a)**), and **rank-unimodal**,
5. YET **does NOT divide `[2k+3]!_q`** (**NOT in Problem 26(b)**)! -/
public theorem exists_simple_nonSelfDual_isCyclotomicProduct_not_dividesQFact
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ π : Perm (Fin (2 * k + 3)),
      IsSimple π ∧
      π⁻¹ ≠ π ∧
      π⁻¹ ≠ reversePerm * π * reversePerm ∧
      ¬ IsSelfDualLowerInterval π ∧
      IsCyclotomicProduct (rankGenLower π) ∧
      IsRankSymmetric π ∧
      IsRankSymmetricUnimodal π ∧
      ¬ DividesQFact π :=
  ⟨rhoPerm k,
   isSimple_rhoPerm (by omega),
   not_involution_rhoPerm hk,
   not_rcInvolution_rhoPerm k,
   not_isSelfDualLowerInterval_rhoPerm hk,
   isCyclotomicProduct_rhoPerm k,
   isRankSymmetric_rhoPerm k,
   isRankSymmetricUnimodal_rhoPerm k,
   not_dividesQFact_rhoPerm hk⟩

end WeakBruhat
