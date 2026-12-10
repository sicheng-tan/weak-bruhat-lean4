/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Hierarchy

/-!
# Infinite Non-Cyclotomic Rank-Symmetric Family `24153[1, id_b, 1, 1, 1]` (26(a) \ 26(c))

This file analyzes the middle-fixed-point inflation family
`ω_{1,b} = 24153[1, id_b, 1, 1, 1] ∈ S_{b + 4}` (`(1, 3, 4, ..., b+2, 0, b+3, 2)` in 0-indexed
one-line notation).

Main theorems proved in this file (with zero `sorry`, standard axioms only):
* `isRankSymmetric_omega24153Mid`: `ω_{1,b}` is a reverse-complement involution, hence
  rank-symmetric for every `b : ℕ`.
* `rankGenLower_omega24153Mid`: exact generating polynomial formula
  $$F(\Lambda_{\omega_{1,b}}, q) = [b + 2]_q + q^{b + 2} [b + 1]_q +
    q \sum_{0 \le r \le s \le b} q^{r + s}.$$
* `eval_neg_one_rankGenLower_omega24153Mid`: exact evaluation at `q = -1`:
  $$F(\Lambda_{\omega_{1,b}}, -1) = -\lfloor b / 2 \rfloor.$$
* `not_isCyclotomicProduct_omega24153Mid`: for every `b ≥ 2`, `F(Λ_{ω_{1,b}}, q)` is NOT a
  product of cyclotomic polynomials `Φ_d` (`d ≥ 2`).
* `exists_rankSymmetric_not_isCyclotomicProduct`: **sharp infinite separation 26(c) ⊊ 26(a)**
  for every `n ≥ 6` (with growing degree `2n - 6` and non-padded rc-involution witnesses).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## The permutation `omega24153Mid b = 24153[1, id_b, 1, 1, 1] ∈ S_{b + 4}` -/

/-- The permutation `24153[1, id_b, 1, 1, 1] ∈ S_{b + 4}`:
`0 ↦ 1`, `i ↦ i + 2` (`1 ≤ i ≤ b`), `b + 1 ↦ 0`, `b + 2 ↦ b + 3`, `b + 3 ↦ 2`. -/
public def omega24153Mid (b : ℕ) : Perm (Fin (b + 4)) where
  toFun i :=
    if h0 : i.val = 0 then ⟨1, by omega⟩
    else if h1 : i.val ≤ b then ⟨i.val + 2, by omega⟩
    else if h2 : i.val = b + 1 then ⟨0, by omega⟩
    else if h3 : i.val = b + 2 then ⟨b + 3, by omega⟩
    else ⟨2, by omega⟩
  invFun v :=
    if h0 : v.val = 0 then ⟨b + 1, by omega⟩
    else if h1 : v.val = 1 then ⟨0, by omega⟩
    else if h2 : v.val = 2 then ⟨b + 3, by omega⟩
    else if h3 : v.val = b + 3 then ⟨b + 2, by omega⟩
    else ⟨v.val - 2, by have := v.isLt; omega⟩
  left_inv i := by
    have hi := i.isLt
    ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; simp
    · by_cases h1 : i.val ≤ b
      · simp only [h0, h1, ↓reduceDIte]
        have ha0 : i.val + 2 ≠ 0 := by omega
        have ha1 : i.val + 2 ≠ 1 := by omega
        have ha2 : i.val + 2 ≠ 2 := by omega
        have ha3 : i.val + 2 ≠ b + 3 := by omega
        simp only [ha0, ha1, ha2, ha3, ↓reduceDIte]
        omega
      · by_cases h2 : i.val = b + 1
        · simp only [h2, ↓reduceDIte]; simp
        · by_cases h3 : i.val = b + 2
          · simp only [h3, ↓reduceDIte]
            have hb1 : b + 3 ≠ 1 := by omega
            have hb2 : b + 3 ≠ 2 := by omega
            simp [hb1, hb2]
          · simp only [h0, h1, h2, h3, ↓reduceDIte]
            have : i.val = b + 3 := by omega
            simp [this]
  right_inv v := by
    have hv := v.isLt
    ext
    dsimp only
    by_cases h0 : v.val = 0
    · simp only [h0, ↓reduceDIte]
      have hb1 : ¬ b + 1 ≤ b := by omega
      simp [hb1]
    · by_cases h1 : v.val = 1
      · simp only [h1, ↓reduceDIte]; simp
      · by_cases h2 : v.val = 2
        · simp only [h2, ↓reduceDIte]
          have hb1 : ¬ b + 3 ≤ b := by omega
          simp [hb1]
        · by_cases h3 : v.val = b + 3
          · simp only [h3, ↓reduceDIte]
            have hb1 : ¬ b + 2 ≤ b := by omega
            simp [hb1]
          · simp only [h0, h1, h2, h3, ↓reduceDIte]
            have hc0 : v.val - 2 ≠ 0 := by omega
            have hc1 : v.val - 2 ≤ b := by omega
            simp only [hc0, hc1, ↓reduceDIte]
            omega

private lemma omega24153Mid_val (b : ℕ) (i : Fin (b + 4)) :
    (omega24153Mid b i).val =
      if i.val = 0 then 1
      else if i.val ≤ b then i.val + 2
      else if i.val = b + 1 then 0
      else if i.val = b + 2 then b + 3
      else 2 := by
  have hi := i.isLt
  change (if h0 : i.val = 0 then (⟨1, by omega⟩ : Fin (b + 4))
    else if h1 : i.val ≤ b then ⟨i.val + 2, by omega⟩
    else if h2 : i.val = b + 1 then ⟨0, by omega⟩
    else if h3 : i.val = b + 2 then ⟨b + 3, by omega⟩
    else ⟨2, by omega⟩).val = _
  split_ifs <;> rfl

private lemma omega24153Mid_symm_val (b : ℕ) (v : Fin (b + 4)) :
    ((omega24153Mid b).symm v).val =
      if v.val = 0 then b + 1
      else if v.val = 1 then 0
      else if v.val = 2 then b + 3
      else if v.val = b + 3 then b + 2
      else v.val - 2 := by
  have hv := v.isLt
  change (if h0 : v.val = 0 then (⟨b + 1, by omega⟩ : Fin (b + 4))
    else if h1 : v.val = 1 then ⟨0, by omega⟩
    else if h2 : v.val = 2 then ⟨b + 3, by omega⟩
    else if h3 : v.val = b + 3 then ⟨b + 2, by omega⟩
    else ⟨v.val - 2, by omega⟩).val = _
  split_ifs <;> rfl

/-- `omega24153Mid b` is a reverse-complement involution for every `b : ℕ`. -/
public lemma omega24153Mid_inv_eq_rc (b : ℕ) :
    (omega24153Mid b)⁻¹ = reversePerm * omega24153Mid b * reversePerm := by
  ext v
  have hv := v.isLt
  change ((omega24153Mid b).symm v).val =
    (reversePerm (omega24153Mid b (reversePerm v))).val
  rw [omega24153Mid_symm_val, reversePerm_apply, Fin.val_rev, omega24153Mid_val,
    reversePerm_apply, Fin.val_rev]
  split_ifs <;> omega

/-- Every `omega24153Mid b` is rank-symmetric (`26(a)`). -/
public theorem isRankSymmetric_omega24153Mid (b : ℕ) : IsRankSymmetric (omega24153Mid b) :=
  rcInvolution_implies_rankSymmetric (omega24153Mid b) (omega24153Mid_inv_eq_rc b)

/-- Exact inversion set of `omega24153Mid b`. -/
private lemma mem_invSet_omega24153Mid (b : ℕ) {x y : Fin (b + 4)} :
    (x, y) ∈ invSet (omega24153Mid b) ↔
      (x.val = 0 ∧ y.val = 1) ∨
      (x.val = 0 ∧ 3 ≤ y.val ∧ y.val ≤ b + 2) ∨
      (x.val = 2 ∧ 3 ≤ y.val ∧ y.val ≤ b + 2) ∨
      (x.val = 2 ∧ y.val = b + 3) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [mem_invSet_mk]
  change (x.val < y.val ∧ ((omega24153Mid b).symm y).val < ((omega24153Mid b).symm x).val) ↔ _
  rw [omega24153Mid_symm_val, omega24153Mid_symm_val]
  split_ifs <;> omega

/-- Block sizes for the identity inflation `perm24153[id_1, id_b, id_1, id_1, id_1]`. -/
public def size24153Mid (b : ℕ) : Fin 5 → ℕ := ![1, b, 1, 1, 1]

/-- Total size of `size24153Mid b`. -/
public lemma sum_size24153Mid (b : ℕ) : (∑ r : Fin 5, size24153Mid b r) = b + 4 := by
  simp [size24153Mid, Fin.sum_univ_five]; omega

private lemma mem_invSet_castPerm_mid {m n : ℕ} (h : m = n) (π : Perm (Fin m)) (x y : Fin n) :
    (x, y) ∈ invSet (castPerm h π) ↔ (finCongr h.symm x, finCongr h.symm y) ∈ invSet π := by
  rw [mem_invSet_mk, mem_invSet_mk]
  change (x < y ∧ finCongr h (π.symm (finCongr h.symm y)) <
      finCongr h (π.symm (finCongr h.symm x))) ↔
    finCongr h.symm x < finCongr h.symm y ∧
      π.symm (finCongr h.symm y) < π.symm (finCongr h.symm x)
  simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]

private lemma valBlockEquiv_24153Mid_val (b : ℕ) (v : Fin 5)
    (j : Fin (size24153Mid b (perm24153.symm v))) :
    (valBlockEquiv perm24153 (size24153Mid b) ⟨v, j⟩).val =
      match v with
      | ⟨0, _⟩ => j.val
      | ⟨1, _⟩ => 1 + j.val
      | ⟨2, _⟩ => 2 + j.val
      | ⟨3, _⟩ => 3 + j.val
      | ⟨4, _⟩ => b + 3 + j.val := by
  change (finSigmaFinEquiv (n := fun u ↦ size24153Mid b (perm24153.symm u)) ⟨v, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  have h0 : perm24153.symm 0 = 2 := by decide
  have h1 : perm24153.symm 1 = 0 := by decide
  have h2 : perm24153.symm 2 = 4 := by decide
  have h3 : perm24153.symm 3 = 1 := by decide
  match v with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [size24153Mid, h0]
  | ⟨2, _⟩ => simp [Fin.sum_univ_succ, size24153Mid, h0, h1]
  | ⟨3, _⟩ => simp [Fin.sum_univ_succ, size24153Mid, h0, h1, h2]
  | ⟨4, _⟩ => simp [Fin.sum_univ_succ, size24153Mid, h0, h1, h2, h3]; omega

private lemma size24153Mid_symm (b : ℕ) (v : Fin 5) :
    size24153Mid b (perm24153.symm v) =
      match v with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => b | ⟨4, _⟩ => 1 := by
  have h0 : perm24153.symm 0 = 2 := by decide
  have h1 : perm24153.symm 1 = 0 := by decide
  have h2 : perm24153.symm 2 = 4 := by decide
  have h3 : perm24153.symm 3 = 1 := by decide
  have h4 : perm24153.symm 4 = 3 := by decide
  fin_cases v <;> simp [size24153Mid, h0, h1, h2, h3, h4]

private lemma mem_invSet_perm24153_mid (a b : Fin 5) :
    (a, b) ∈ invSet perm24153 ↔
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 3) ∨
      (a.val = 2 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 4) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `omega24153Mid b` equals the identity inflation `perm24153[id_1, id_b, id_1, id_1, id_1]`. -/
public theorem omega24153Mid_eq_inflateIdPerm (b : ℕ) :
    omega24153Mid b =
      castPerm (sum_size24153Mid b) (inflateIdPerm perm24153 (size24153Mid b)) := by
  apply invSet_inj
  ext ⟨x, y⟩
  obtain ⟨⟨v₁, j₁⟩, hx⟩ := (valBlockEquiv perm24153 (size24153Mid b)).surjective
    (finCongr (sum_size24153Mid b).symm x)
  obtain ⟨⟨v₂, j₂⟩, hy⟩ := (valBlockEquiv perm24153 (size24153Mid b)).surjective
    (finCongr (sum_size24153Mid b).symm y)
  have hxval : x.val = (valBlockEquiv perm24153 (size24153Mid b) ⟨v₁, j₁⟩).val := by
    simpa only [finCongr_apply, Fin.val_cast] using (congrArg Fin.val hx).symm
  have hyval : y.val = (valBlockEquiv perm24153 (size24153Mid b) ⟨v₂, j₂⟩).val := by
    simpa only [finCongr_apply, Fin.val_cast] using (congrArg Fin.val hy).symm
  rw [mem_invSet_castPerm_mid, ← hx, ← hy, inflateIdPerm, mem_invSet_inflatePerm]
  have hnone : ¬ ∃ h : v₁ = v₂,
      (j₁.cast (by rw [h]), j₂) ∈ invSet (1 : Perm (Fin (size24153Mid b (perm24153.symm v₂)))) := by
    rintro ⟨_, hmem⟩
    rw [mem_invSet_mk] at hmem
    change _ < j₂ ∧ j₂ < _ at hmem
    exact asymm hmem.1 hmem.2
  rw [or_iff_left hnone, mem_invSet_omega24153Mid, mem_invSet_perm24153_mid]
  have hj1 := lt_of_lt_of_eq j₁.isLt (size24153Mid_symm b v₁)
  have hj2 := lt_of_lt_of_eq j₂.isLt (size24153Mid_symm b v₂)
  rw [valBlockEquiv_24153Mid_val] at hxval hyval
  rw [hxval, hyval]
  fin_cases v₁ <;> fin_cases v₂ <;> dsimp at hj1 hj2 ⊢ <;> omega

/-! ## Explicit state parameterization of `lowerInterval (omega24153Mid b)` -/

/-- Position of value `v ∈ {0, ..., b + 3}` in `midStatePerm b b01 b2m r s`. -/
private def midStatePos (b : ℕ) (b01 b2m : Bool) (r s v : ℕ) : ℕ :=
  if v = 0 then (if b01 then r + 1 else 0)
  else if v = 1 then (if b01 then 0 else 1)
  else if v = 2 then (if b2m then b + 3 else s + 2)
  else if v = b + 3 then (if b2m then b + 2 else b + 3)
  else if v < 3 + r then v - 2
  else if v < 3 + s then v - 1
  else v

private lemma midStatePos_lt {b r s v : ℕ} (b01 b2m : Bool)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b)
    (hv : v < b + 4) :
    midStatePos b b01 b2m r s v < b + 4 := by
  unfold midStatePos
  cases b01 <;> cases b2m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

private lemma midStatePos_zero (b r s : ℕ) (b01 b2m : Bool) :
    midStatePos b b01 b2m r s 0 = if b01 then r + 1 else 0 := by
  unfold midStatePos; simp

private lemma midStatePos_one (b r s : ℕ) (b01 b2m : Bool) :
    midStatePos b b01 b2m r s 1 = if b01 then 0 else 1 := by
  unfold midStatePos; simp

private lemma midStatePos_two (b r s : ℕ) (b01 b2m : Bool) :
    midStatePos b b01 b2m r s 2 = if b2m then b + 3 else s + 2 := by
  unfold midStatePos; simp

private lemma midStatePos_top (b r s : ℕ) (b01 b2m : Bool) :
    midStatePos b b01 b2m r s (b + 3) = if b2m then b + 2 else b + 3 := by
  unfold midStatePos
  have h1 : b + 3 ≠ 1 := by omega
  have h2 : b + 3 ≠ 2 := by omega
  simp [h1, h2]

private lemma midStatePos_mid (b r s : ℕ) (b01 b2m : Bool) {v : ℕ}
    (hv1 : 3 ≤ v) (hv2 : v ≤ b + 2) :
    midStatePos b b01 b2m r s v =
      if v < 3 + r then v - 2 else if v < 3 + s then v - 1 else v := by
  unfold midStatePos
  have h0 : v ≠ 0 := by omega
  have h1 : v ≠ 1 := by omega
  have h2 : v ≠ 2 := by omega
  have h3 : v ≠ b + 3 := by omega
  simp [h0, h1, h2, h3]

private lemma midStatePos_inj {b r s x y : ℕ} (b01 b2m : Bool)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b)
    (hx : x < b + 4) (hy : y < b + 4)
    (heq : midStatePos b b01 b2m r s x = midStatePos b b01 b2m r s y) :
    x = y := by
  have hcases : ∀ v : ℕ, v < b + 4 →
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = b + 3 ∨ (3 ≤ v ∧ v ≤ b + 2) := by
    intro v hv; omega
  rcases hcases x hx with rfl | rfl | rfl | rfl | ⟨hx1, hx2⟩ <;>
    rcases hcases y hy with rfl | rfl | rfl | rfl | ⟨hy1, hy2⟩
  all_goals
    first
    | rfl
    | ( try rw [midStatePos_zero] at heq
        try rw [midStatePos_one] at heq
        try rw [midStatePos_two] at heq
        try rw [midStatePos_top] at heq
        try rw [midStatePos_mid _ _ _ _ _ hx1 hx2] at heq
        try rw [midStatePos_mid _ _ _ _ _ hy1 hy2] at heq
        cases hb01 : b01 <;> cases hb2m : b2m
        all_goals
          try simp only [hb01, hb2m, Bool.false_eq_true, ↓reduceIte] at heq
          try (have := h0 hb01)
          try (have := h2 hb2m)
          try split_ifs at heq
          all_goals omega )

/-- Permutation in `lowerInterval (omega24153Mid b)` determined by `(b01, b2m, r, s)`. -/
private noncomputable def midStatePerm (b : ℕ) (b01 b2m : Bool) (r s : ℕ)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b) :
    Perm (Fin (b + 4)) :=
  let invF : Fin (b + 4) → Fin (b + 4) := fun v ↦
    ⟨midStatePos b b01 b2m r s v.val, midStatePos_lt b01 b2m hrs hsb h0 h2 v.isLt⟩
  have hinj : Function.Injective invF := fun v₁ v₂ h ↦
    Fin.ext (midStatePos_inj b01 b2m hrs hsb h0 h2 v₁.isLt v₂.isLt (congrArg Fin.val h))
  (Equiv.ofBijective invF (Finite.injective_iff_bijective.mp hinj)).symm

private lemma midStatePerm_symm_val (b : ℕ) (b01 b2m : Bool) (r s : ℕ)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b)
    (v : Fin (b + 4)) :
    ((midStatePerm b b01 b2m r s hrs hsb h0 h2).symm v).val = midStatePos b b01 b2m r s v.val := by
  unfold midStatePerm
  simp only [Equiv.symm_symm, Equiv.ofBijective_apply]

/-- Exact inversion set of `midStatePerm`. -/
private lemma mem_invSet_midStatePerm (b : ℕ) (b01 b2m : Bool) (r s : ℕ)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b)
    {x y : Fin (b + 4)} :
    (x, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
      (b01 = true ∧ x.val = 0 ∧ y.val = 1) ∨
      (x.val = 0 ∧ 3 ≤ y.val ∧ y.val < 3 + r) ∨
      (x.val = 2 ∧ 3 ≤ y.val ∧ y.val < 3 + s) ∨
      (b2m = true ∧ x.val = 2 ∧ y.val = b + 3) := by
  rw [mem_invSet_mk]
  change (x.val < y.val ∧ ((midStatePerm b b01 b2m r s hrs hsb h0 h2).symm y).val <
      ((midStatePerm b b01 b2m r s hrs hsb h0 h2).symm x).val) ↔ _
  rw [midStatePerm_symm_val, midStatePerm_symm_val]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · rintro ⟨hxy, hpos⟩
    have hxcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = b + 3 ∨
        (3 ≤ x.val ∧ x.val ≤ b + 2) := by omega
    rcases hxcases with hx0 | hx1 | hx2 | hxt | ⟨hx1, hx2⟩
    · rw [hx0, midStatePos_zero] at hpos
      have hycases : y.val = 1 ∨ y.val = 2 ∨ y.val = b + 3 ∨ (3 ≤ y.val ∧ y.val ≤ b + 2) := by omega
      rcases hycases with hy1 | hy2 | hyt | ⟨hy1, hy2⟩
      · rw [hy1, midStatePos_one] at hpos
        cases hb01 : b01
        · simp [hb01] at hpos
        · exact Or.inl ⟨rfl, hx0, hy1⟩
      · rw [hy2, midStatePos_two] at hpos
        cases hb01 : b01 <;> cases hb2m : b2m
        · simp [hb01, hb2m] at hpos
        · simp [hb01, hb2m] at hpos
        · simp [hb01, hb2m] at hpos; omega
        · simp [hb01, hb2m] at hpos; omega
      · rw [hyt, midStatePos_top] at hpos
        cases hb01 : b01 <;> cases hb2m : b2m
        · simp [hb01, hb2m] at hpos
        · simp [hb01, hb2m] at hpos
        · simp [hb01, hb2m] at hpos; omega
        · simp [hb01, hb2m] at hpos; omega
      · rw [midStatePos_mid _ _ _ _ _ hy1 hy2] at hpos
        cases hb01 : b01
        · have hr0 := h0 hb01
          simp only [hb01, Bool.false_eq_true, ↓reduceIte] at hpos
          split_ifs at hpos <;> omega
        · simp only [hb01, ↓reduceIte] at hpos
          split_ifs at hpos
          · exact Or.inr (Or.inl ⟨hx0, hy1, by omega⟩)
          · omega
          · omega
    · rw [hx1, midStatePos_one] at hpos
      have hycases : y.val = 2 ∨ y.val = b + 3 ∨ (3 ≤ y.val ∧ y.val ≤ b + 2) := by omega
      rcases hycases with hy2 | hyt | ⟨hy1, hy2⟩
      · rw [hy2, midStatePos_two] at hpos
        cases b01 <;> cases b2m <;> simp at hpos
      · rw [hyt, midStatePos_top] at hpos
        cases b01 <;> cases b2m <;> simp at hpos
      · rw [midStatePos_mid _ _ _ _ _ hy1 hy2] at hpos
        cases hb01 : b01
        · have hr0 := h0 hb01
          simp only [hb01, Bool.false_eq_true, ↓reduceIte] at hpos
          split_ifs at hpos <;> omega
        · simp only [hb01, ↓reduceIte] at hpos
          split_ifs at hpos <;> omega
    · rw [hx2, midStatePos_two] at hpos
      have hycases : y.val = b + 3 ∨ (3 ≤ y.val ∧ y.val ≤ b + 2) := by omega
      rcases hycases with hyt | ⟨hy1, hy2⟩
      · rw [hyt, midStatePos_top] at hpos
        cases hb2m : b2m
        · simp [hb2m] at hpos; omega
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hx2, hyt⟩))
      · rw [midStatePos_mid _ _ _ _ _ hy1 hy2] at hpos
        cases hb2m : b2m
        · simp only [hb2m, Bool.false_eq_true, ↓reduceIte] at hpos
          split_ifs at hpos
          · exact Or.inr (Or.inr (Or.inl ⟨hx2, hy1, by omega⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hx2, hy1, by omega⟩))
          · omega
        · have hsb_eq := h2 hb2m
          exact Or.inr (Or.inr (Or.inl ⟨hx2, hy1, by omega⟩))
    · omega
    · rw [midStatePos_mid _ _ _ _ _ hx1 hx2] at hpos
      have hycases : y.val = b + 3 ∨ (3 ≤ y.val ∧ y.val ≤ b + 2) := by omega
      rcases hycases with hyt | ⟨hy1, hy2⟩
      · rw [hyt, midStatePos_top] at hpos
        cases hb2m : b2m
        · simp only [hb2m, Bool.false_eq_true, ↓reduceIte] at hpos
          split_ifs at hpos <;> omega
        · have hsb_eq := h2 hb2m
          simp only [hb2m, ↓reduceIte] at hpos
          split_ifs at hpos <;> omega
      · rw [midStatePos_mid _ _ _ _ _ hy1 hy2] at hpos
        split_ifs at hpos <;> omega
  · rintro (⟨hb01, h1, h2'⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨hb2m, h1, h2'⟩)
    · rw [h1, h2', midStatePos_zero, midStatePos_one, hb01]; simp
    · rw [h1, midStatePos_zero, midStatePos_mid _ _ _ _ _ h2' (by omega)]
      cases hb01 : b01
      · have hr0 := h0 hb01; omega
      · simp only [↓reduceIte, h3]
        exact ⟨by omega, by omega⟩
    · rw [h1, midStatePos_two, midStatePos_mid _ _ _ _ _ h2' (by omega)]
      cases hb2m : b2m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> exact ⟨by omega, by omega⟩
    · rw [h1, h2', midStatePos_two, midStatePos_top, hb2m]; simp

private lemma midStatePerm_weakLE (b : ℕ) (b01 b2m : Bool) (r s : ℕ)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b) :
    midStatePerm b b01 b2m r s hrs hsb h0 h2 ≤ᵂ omega24153Mid b := by
  intro ⟨x, y⟩ hxy
  rw [mem_invSet_midStatePerm] at hxy
  rw [mem_invSet_omega24153Mid]
  rcases hxy with ⟨_, h1, h2'⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨_, h1, h2'⟩
  · exact Or.inl ⟨h1, h2'⟩
  · exact Or.inr (Or.inl ⟨h1, h2', by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2', by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2'⟩))

private lemma card_prefix_interval (b k : ℕ) (hk : k ≤ b) :
    ((Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + k).card = k := by
  let f : Fin k → Fin (b + 4) := fun i ↦ ⟨3 + i.val, by have := i.isLt; omega⟩
  have hbij : ((Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + k).card =
      (Finset.univ : Finset (Fin k)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      have := i.isLt; omega
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      exact Fin.ext (by omega)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y.val - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [f]; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma length_midStatePerm (b : ℕ) (b01 b2m : Bool) (r s : ℕ)
    (hrs : r ≤ s) (hsb : s ≤ b) (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b) :
    length (midStatePerm b b01 b2m r s hrs hsb h0 h2) =
      (if b01 then 1 else 0) + (if b2m then 1 else 0) + r + s := by
  classical
  let u := midStatePerm b b01 b2m r s hrs hsb h0 h2
  let I01 := (invSet u).filter fun p ↦ p.1.val = 0 ∧ p.2.val = 1
  let I0m := (invSet u).filter fun p ↦ p.1.val = 0 ∧ 3 ≤ p.2.val ∧ p.2.val ≤ b + 2
  let I2m := (invSet u).filter fun p ↦ p.1.val = 2 ∧ 3 ≤ p.2.val ∧ p.2.val ≤ b + 2
  let I2t := (invSet u).filter fun p ↦ p.1.val = 2 ∧ p.2.val = b + 3
  have hunion : invSet u = I01 ∪ I0m ∪ I2m ∪ I2t := by
    ext ⟨x, y⟩
    simp only [I01, I0m, I2m, I2t, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmem
      have h' := (mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mp hmem
      rcases h' with ⟨_, h1, h2'⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨_, h1, h2'⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hmem, h1, h2'⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hmem, h1, h2', by omega⟩))
      · exact Or.inl (Or.inr ⟨hmem, h1, h2', by omega⟩)
      · exact Or.inr ⟨hmem, h1, h2'⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint I01 I0m := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2'
    simp only [I01, I0m, Finset.mem_filter] at h1 h2'; omega
  have hd2 : Disjoint (I01 ∪ I0m) I2m := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2'
    simp only [I01, I0m, I2m, Finset.mem_union, Finset.mem_filter] at h1 h2'
    rcases h1 with h1 | h1 <;> omega
  have hd3 : Disjoint (I01 ∪ I0m ∪ I2m) I2t := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2'
    simp only [I01, I0m, I2m, I2t, Finset.mem_union, Finset.mem_filter] at h1 h2'
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hc01 : I01.card = if b01 then 1 else 0 := by
    cases hb1 : b01
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x, y⟩ hmem ⟨h1, h2'⟩
      have h' := (mem_invSet_midStatePerm b false b2m r s hrs hsb (by simpa [hb1] using h0) h2).mp
        (by simpa [u, hb1] using hmem)
      rcases h' with ⟨h, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp_all
    · simp only [↓reduceIte]
      have hsing : I01 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
        ext ⟨x, y⟩
        simp only [I01, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, u]
        constructor
        · rintro ⟨_, h1, h2'⟩; exact ⟨Fin.ext h1, Fin.ext h2'⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨(mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mpr (Or.inl ⟨hb1, rfl, rfl⟩),
            rfl, rfl⟩
      rw [hsing, Finset.card_singleton]
  have hc2t : I2t.card = if b2m then 1 else 0 := by
    cases hb2 : b2m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x, y⟩ hmem ⟨h1, h2'⟩
      have h' := (mem_invSet_midStatePerm b b01 false r s hrs hsb h0 (by simp)).mp
        (by simpa [u, hb2] using hmem)
      dsimp only at h1 h2'
      rcases h' with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · exact Bool.noConfusion h
    · simp only [↓reduceIte]
      have hsing : I2t = {(⟨2, by omega⟩, ⟨b + 3, by omega⟩)} := by
        ext ⟨x, y⟩
        simp only [I2t, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, u]
        constructor
        · rintro ⟨_, h1, h2'⟩; exact ⟨Fin.ext h1, Fin.ext h2'⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨(mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mpr
            (Or.inr (Or.inr (Or.inr ⟨hb2, rfl, rfl⟩))), rfl, rfl⟩
      rw [hsing, Finset.card_singleton]
  have hc0m : I0m.card = r := by
    have hbij : I0m.card = ((Finset.univ : Finset (Fin (b + 4))).filter
        fun y ↦ 3 ≤ y.val ∧ y.val < 3 + r).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I0m, Finset.mem_filter, Finset.mem_univ, true_and, u] at hp ⊢
        have h' := (mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mp hp.1
        rcases h' with ⟨_, _, _⟩ | ⟨_, h1, h2'⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
        · omega
        · exact ⟨h1, h2'⟩
        · omega
        · omega
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [I0m, Finset.mem_filter] at hp₁ hp₂
        have hx₁ : x₁.val = 0 := hp₁.2.1
        have hx₂ : x₂.val = 0 := hp₂.2.1
        exact Prod.ext (Fin.ext (hx₁.trans hx₂.symm)) hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(⟨0, by omega⟩, y), ?_, rfl⟩
        simp only [I0m, Finset.mem_filter, u]
        exact ⟨(mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mpr
          (Or.inr (Or.inl ⟨rfl, hy.1, hy.2⟩)), trivial, hy.1, by omega⟩
    rw [hbij, card_prefix_interval b r (by omega)]
  have hc2m : I2m.card = s := by
    have hbij : I2m.card = ((Finset.univ : Finset (Fin (b + 4))).filter
        fun y ↦ 3 ≤ y.val ∧ y.val < 3 + s).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I2m, Finset.mem_filter, Finset.mem_univ, true_and, u] at hp ⊢
        have h' := (mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mp hp.1
        rcases h' with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, h1, h2'⟩ | ⟨_, _, _⟩
        · omega
        · omega
        · exact ⟨h1, h2'⟩
        · omega
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [I2m, Finset.mem_filter] at hp₁ hp₂
        have hx₁ : x₁.val = 2 := hp₁.2.1
        have hx₂ : x₂.val = 2 := hp₂.2.1
        exact Prod.ext (Fin.ext (hx₁.trans hx₂.symm)) hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(⟨2, by omega⟩, y), ?_, rfl⟩
        simp only [I2m, Finset.mem_filter, u]
        exact ⟨(mem_invSet_midStatePerm b b01 b2m r s hrs hsb h0 h2).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, hy.1, hy.2⟩))), trivial, hy.1, by omega⟩
    rw [hbij, card_prefix_interval b s hsb]
  change (invSet u).card = _
  rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hc01, hc0m, hc2m, hc2t]
  omega

/-- Every `u ≤ᵂ omega24153Mid b` equals `midStatePerm b b01 b2m r s` for a unique valid tuple. -/
private lemma exists_midStatePerm_of_weakLE {b : ℕ} {u : Perm (Fin (b + 4))}
    (hu : u ≤ᵂ omega24153Mid b) :
    ∃ (b01 b2m : Bool) (r s : ℕ) (hrs : r ≤ s) (hsb : s ≤ b)
      (h0 : b01 = false → r = 0) (h2 : b2m = true → s = b),
      u = midStatePerm b b01 b2m r s hrs hsb h0 h2 := by
  classical
  have hord_not : ∀ x y : Fin (b + 4), x < y → (x, y) ∉ invSet (omega24153Mid b) →
      u.symm x < u.symm y := by
    intro x y hxy hnot
    have hnotu : (x, y) ∉ invSet u := fun hmem ↦ hnot (hu hmem)
    rcases lt_trichotomy (u.symm x) (u.symm y) with h | h | h
    · exact h
    · exact absurd (u.symm.injective h) (ne_of_lt hxy)
    · exact absurd (mem_invSet_mk.mpr ⟨hxy, h⟩) hnotu
  have hchain : ∀ x y : Fin (b + 4), 3 ≤ x.val → x.val < y.val → y.val ≤ b + 2 →
      u.symm x < u.symm y := by
    intro x y hx1 hxy hy2
    exact hord_not x y (Fin.lt_def.mpr hxy) (by
      rw [mem_invSet_omega24153Mid]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> omega)
  have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
    hord_not ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp)) (by
      rw [mem_invSet_omega24153Mid]
      rintro (⟨_, h2'⟩ | ⟨_, h2', _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp only at * <;> omega)
  let b01 : Bool := decide ((⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet u)
  let b2m : Bool := decide ((⟨2, by omega⟩, ⟨b + 3, by omega⟩) ∈ invSet u)
  let S0 := (Finset.univ : Finset (Fin (b + 4))).filter
    fun y ↦ 3 ≤ y.val ∧ y.val ≤ b + 2 ∧ (⟨0, by omega⟩, y) ∈ invSet u
  let S2 := (Finset.univ : Finset (Fin (b + 4))).filter
    fun y ↦ 3 ≤ y.val ∧ y.val ≤ b + 2 ∧ (⟨2, by omega⟩, y) ∈ invSet u
  let r := S0.card
  let s := S2.card
  have hSsub : S0 ⊆ S2 := by
    intro y hy
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨hy.1, hy.2.1, ?_⟩
    rw [mem_invSet_mk] at hy ⊢
    exact ⟨Fin.lt_def.mpr (by show 2 < y.val; omega), lt_trans hy.2.2.2 h02⟩
  have hrs : r ≤ s := Finset.card_le_card hSsub
  have hsb : s ≤ b := by
    have hsub : S2 ⊆ (Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + b := by
      intro y hy
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      omega
    calc s ≤ ((Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + b).card :=
          Finset.card_le_card hsub
      _ = b := card_prefix_interval b b le_rfl
  have hprefix : ∀ (T : Finset (Fin (b + 4))),
      (∀ y ∈ T, 3 ≤ y.val ∧ y.val ≤ b + 2) →
      (∀ x y : Fin (b + 4), y ∈ T → 3 ≤ x.val → x.val < y.val → x ∈ T) →
      ∀ y : Fin (b + 4), y ∈ T ↔ 3 ≤ y.val ∧ y.val < 3 + T.card := by
    intro T hT hdown
    have hTc : T.card ≤ b := by
      have hsub : T ⊆ (Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + b := by
        intro y hy
        have := hT y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ = b := card_prefix_interval b b le_rfl
    have hsub_or_sup : T ⊆ (Finset.univ : Finset (Fin (b + 4))).filter
        fun y ↦ 3 ≤ y.val ∧ y.val < 3 + T.card := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hyb := hT y hy
      refine ⟨hyb.1, ?_⟩
      by_contra hge
      have hpre : ((Finset.univ : Finset (Fin (b + 4))).filter
          fun x ↦ 3 ≤ x.val ∧ x.val < 3 + (y.val - 2)) ⊆ T := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases hxy : x.val < y.val
        · exact hdown x y hy hx.1 hxy
        · have : x = y := Fin.ext (by omega)
          rwa [this]
      have hcard := Finset.card_le_card hpre
      rw [card_prefix_interval b (y.val - 2) (by omega)] at hcard
      omega
    have heq : T = (Finset.univ : Finset (Fin (b + 4))).filter
        fun y ↦ 3 ≤ y.val ∧ y.val < 3 + T.card :=
      Finset.eq_of_subset_of_card_le hsub_or_sup (by rw [card_prefix_interval b T.card hTc])
    intro y
    conv_lhs => rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hS0_iff : ∀ y : Fin (b + 4), y ∈ S0 ↔ 3 ≤ y.val ∧ y.val < 3 + r :=
    hprefix S0 (fun y hy ↦ by simp only [S0, Finset.mem_filter] at hy; exact ⟨hy.2.1, hy.2.2.1⟩)
      (fun x y hy hx1 hxy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨_, _, hy2, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, by omega, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by show 0 < x.val; omega), lt_trans (hchain x y hx1 hxy hy2) hinv.2⟩)
  have hS2_iff : ∀ y : Fin (b + 4), y ∈ S2 ↔ 3 ≤ y.val ∧ y.val < 3 + s :=
    hprefix S2 (fun y hy ↦ by simp only [S2, Finset.mem_filter] at hy; exact ⟨hy.2.1, hy.2.2.1⟩)
      (fun x y hy hx1 hxy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨_, _, hy2, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, by omega, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by show 2 < x.val; omega), lt_trans (hchain x y hx1 hxy hy2) hinv.2⟩)
  have h0 : b01 = false → r = 0 := by
    intro hb1
    have hnot01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉ invSet u := by
      intro hmem
      have : b01 = true := decide_eq_true hmem
      rw [hb1] at this; exact Bool.noConfusion this
    rw [show r = S0.card from rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hy1, hy2, h0y⟩
    have h1y : u.symm ⟨1, by omega⟩ < u.symm y :=
      hord_not ⟨1, by omega⟩ y (Fin.lt_def.mpr (by show 1 < y.val; omega)) (by
        rw [mem_invSet_omega24153Mid]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp only at h1 <;> omega)
    exact hnot01 (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by simp), lt_trans h1y (mem_invSet_mk.mp h0y).2⟩)
  have h2 : b2m = true → s = b := by
    intro hb2
    have h2t : (⟨2, by omega⟩, ⟨b + 3, by omega⟩) ∈ invSet u := of_decide_eq_true hb2
    have hlt2t : u.symm ⟨b + 3, by omega⟩ < u.symm ⟨2, by omega⟩ := (mem_invSet_mk.mp h2t).2
    have hall : S2 = (Finset.univ : Finset (Fin (b + 4))).filter fun y ↦ 3 ≤ y.val ∧ y.val < 3 + b := by
      ext y
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy1, hy2, _⟩; omega
      · rintro ⟨hy1, hy2⟩
        refine ⟨hy1, by omega, ?_⟩
        have hyt : u.symm y < u.symm ⟨b + 3, by omega⟩ :=
          hord_not y ⟨b + 3, by omega⟩ (Fin.lt_def.mpr (by show y.val < b + 3; omega)) (by
            rw [mem_invSet_omega24153Mid]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> omega)
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by show 2 < y.val; omega), lt_trans hyt hlt2t⟩
    show S2.card = b
    rw [hall, card_prefix_interval b b le_rfl]
  refine ⟨b01, b2m, r, s, hrs, hsb, h0, h2, invSet_inj ?_⟩
  ext ⟨x, y⟩
  rw [mem_invSet_midStatePerm]
  constructor
  · intro hxy
    have hω := (mem_invSet_omega24153Mid b).mp (hu hxy)
    rcases hω with ⟨h1, h2'⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2'⟩
    · left
      have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      have hy : y = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := Fin.ext h2'
      exact ⟨decide_eq_true (hx ▸ hy ▸ hxy), h1, h2'⟩
    · right; left
      have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      have hmem : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2', h3, hx ▸ hxy⟩
      have hb := (hS0_iff y).mp hmem
      exact ⟨h1, hb.1, hb.2⟩
    · right; right; left
      have hx : x = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := Fin.ext h1
      have hmem : y ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2', h3, hx ▸ hxy⟩
      have hb := (hS2_iff y).mp hmem
      exact ⟨h1, hb.1, hb.2⟩
    · right; right; right
      have hx : x = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := Fin.ext h1
      have hy : y = ⟨b + 3, Nat.lt_succ_self _⟩ := Fin.ext h2'
      exact ⟨decide_eq_true (hx ▸ hy ▸ hxy), h1, h2'⟩
  · rintro (⟨hb1, h1, h2'⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨hb2, h1, h2'⟩)
    · have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      have hy : y = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := Fin.ext h2'
      rw [hx, hy]; exact of_decide_eq_true hb1
    · have hx : x = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      rw [hx]; exact (Finset.mem_filter.mp ((hS0_iff y).mpr ⟨h2', h3⟩)).2.2.2
    · have hx : x = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := Fin.ext h1
      rw [hx]; exact (Finset.mem_filter.mp ((hS2_iff y).mpr ⟨h2', h3⟩)).2.2.2
    · have hx : x = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := Fin.ext h1
      have hy : y = ⟨b + 3, Nat.lt_succ_self _⟩ := Fin.ext h2'
      rw [hx, hy]; exact of_decide_eq_true hb2

/-! ## Exact rank generating polynomial and evaluation at `q = -1` -/

/-- Valid state index type for `lowerInterval (omega24153Mid b)`:
* `inl s`: `b01 = false, b2m = false, r = 0, s ∈ [0..b]` (weight `s`), plus `s = b + 1` for
  `b01 = false, b2m = true, r = 0, s = b` (weight `b + 1`),
* `inr (inl r)`: `b01 = true, b2m = true, r ∈ [0..b], s = b` (weight `b + 2 + r`),
* `inr (inr p)`: `b01 = true, b2m = false, 0 ≤ r ≤ s ≤ b` (weight `1 + r + s`). -/
private abbrev MidState (b : ℕ) :=
  Fin (b + 2) ⊕ (Fin (b + 1) ⊕ { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val })

private noncomputable def midStateToPerm (b : ℕ) : MidState b → Perm (Fin (b + 4))
  | Sum.inl s =>
      if h : s.val ≤ b then
        midStatePerm b false false 0 s.val (Nat.zero_le _) h (fun _ ↦ rfl) (by simp)
      else
        midStatePerm b false true 0 b (Nat.zero_le _) le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  | Sum.inr (Sum.inl r) =>
      midStatePerm b true true r.val b (by have := r.isLt; omega) le_rfl (by simp) (fun _ ↦ rfl)
  | Sum.inr (Sum.inr ⟨⟨r, s⟩, hrs⟩) =>
      midStatePerm b true false r.val s.val hrs (by have := s.isLt; omega) (by simp) (by simp)

private lemma midStatePerm_params_eq {b : ℕ}
    {b01 b2m b01' b2m' : Bool} {r s r' s' : ℕ}
    {hrs : r ≤ s} {hsb : s ≤ b} {h0 : b01 = false → r = 0} {h2 : b2m = true → s = b}
    {hrs' : r' ≤ s'} {hsb' : s' ≤ b} {h0' : b01' = false → r' = 0} {h2' : b2m' = true → s' = b}
    (h : invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) =
      invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2')) :
    b01 = b01' ∧ b2m = b2m' ∧ r = r' ∧ s = s' := by
  have h01 : b01 = b01' := by
    have hm : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
        (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
      rw [h]
    rw [mem_invSet_midStatePerm, mem_invSet_midStatePerm] at hm
    cases b01 <;> cases b01' <;> simp at hm <;> rfl
  have h2t : b2m = b2m' := by
    have hm : (⟨2, by omega⟩, ⟨b + 3, by omega⟩) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
        (⟨2, by omega⟩, ⟨b + 3, by omega⟩) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
      rw [h]
    rw [mem_invSet_midStatePerm, mem_invSet_midStatePerm] at hm
    cases b2m <;> cases b2m' <;> simp at hm <;> (first | rfl | omega)
  have hr : r = r' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let y : Fin (b + 4) := ⟨3 + r, by omega⟩
      have hm : (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
          (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
        rw [h]
      have hR : (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') :=
        (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩))
      have hL := (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mp (hm.mpr hR)
      rcases hL with ⟨_, _, h2'⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ <;>
        dsimp only [y] at * <;> omega
    · let y : Fin (b + 4) := ⟨3 + r', by omega⟩
      have hm : (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
          (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
        rw [h]
      have hL : (⟨0, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) :=
        (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩))
      have hR := (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mp (hm.mp hL)
      rcases hR with ⟨_, _, h2'⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ <;>
        dsimp only [y] at * <;> omega
  have hs : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let y : Fin (b + 4) := ⟨3 + s, by omega⟩
      have hm : (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
          (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
        rw [h]
      have hR : (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') :=
        (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩)))
      have hL := (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mp (hm.mpr hR)
      rcases hL with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h2'⟩ <;>
        dsimp only [y] at * <;> omega
    · let y : Fin (b + 4) := ⟨3 + s', by omega⟩
      have hm : (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) ↔
          (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01' b2m' r' s' hrs' hsb' h0' h2') := by
        rw [h]
      have hL : (⟨2, by omega⟩, y) ∈ invSet (midStatePerm b b01 b2m r s hrs hsb h0 h2) :=
        (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [y]; omega, by dsimp [y]; omega⟩)))
      have hR := (mem_invSet_midStatePerm _ _ _ _ _ _ _ _ _).mp (hm.mp hL)
      rcases hR with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h2'⟩ <;>
        dsimp only [y] at * <;> omega
  exact ⟨h01, h2t, hr, hs⟩

/-- **Exact rank generating polynomial of `omega24153Mid b`**:
$$F(\Lambda_{\omega_{1,b}}, q) = [b + 2]_q + q^{b + 2} [b + 1]_q +
  \sum_{\substack{0 \le r \le s \le b}} q^{1 + r + s}.$$ -/
public theorem rankGenLower_omega24153Mid (b : ℕ) :
    rankGenLower (omega24153Mid b) =
      qInt (b + 2) + Polynomial.X ^ (b + 2) * qInt (b + 1) +
        ∑ p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val },
          Polynomial.X ^ (1 + p.1.1.val + p.1.2.val) := by
  classical
  have hrhs :
      qInt (b + 2) + Polynomial.X ^ (b + 2) * qInt (b + 1) +
        ∑ p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val },
          Polynomial.X ^ (1 + p.1.1.val + p.1.2.val) =
      ∑ st : MidState b,
        match st with
        | Sum.inl s => Polynomial.X ^ s.val
        | Sum.inr (Sum.inl r) => Polynomial.X ^ (b + 2 + r.val)
        | Sum.inr (Sum.inr p) => Polynomial.X ^ (1 + p.1.1.val + p.1.2.val) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : qInt (b + 2) = ∑ s : Fin (b + 2), Polynomial.X ^ s.val := by
      rw [qInt, Fin.sum_univ_eq_sum_range (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ i) (b + 2)]
    have h2 : Polynomial.X ^ (b + 2) * qInt (b + 1) =
        ∑ r : Fin (b + 1), Polynomial.X ^ (b + 2 + r.val) := by
      rw [qInt, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (Polynomial.X : Polynomial ℤ) ^ (b + 2 + i)) (b + 1)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add]
    rw [h1, h2]
    ring
  rw [hrhs, rankGenLower]
  symm
  refine Finset.sum_bij (fun st _ ↦ midStateToPerm b st) ?_ ?_ ?_ ?_
  · intro st _
    rw [mem_lowerInterval]
    rcases st with s | (r | ⟨⟨r, s⟩, hrs⟩)
    · dsimp only [midStateToPerm]
      split_ifs <;> exact midStatePerm_weakLE ..
    · dsimp only [midStateToPerm]
      exact midStatePerm_weakLE ..
    · dsimp only [midStateToPerm]
      exact midStatePerm_weakLE ..
  · intro st₁ _ st₂ _ hEq
    have hinv : invSet (midStateToPerm b st₁) = invSet (midStateToPerm b st₂) := by rw [hEq]
    rcases st₁ with s₁ | (r₁ | ⟨⟨r₁, s₁⟩, hrs₁⟩) <;>
      rcases st₂ with s₂ | (r₂ | ⟨⟨r₂, s₂⟩, hrs₂⟩) <;>
      dsimp only [midStateToPerm] at hinv
    all_goals try split_ifs at hinv
    all_goals
      rcases midStatePerm_params_eq hinv with ⟨h1, h2, h3, h4⟩
      first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | (have := s₁.isLt; have := s₂.isLt; exact congrArg Sum.inl (Fin.ext (by omega)))
      | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
      | exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · intro u hu
    rcases exists_midStatePerm_of_weakLE (mem_lowerInterval.mp hu) with
      ⟨b01, b2m, r, s, hrs, hsb, h0, h2, rfl⟩
    cases b01
    · have hr0 : r = 0 := h0 rfl
      subst r
      cases b2m
      · refine ⟨Sum.inl ⟨s, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [midStateToPerm]
        simp only [hsb, ↓reduceDIte]
      · have hsb_eq : s = b := h2 rfl
        subst s
        refine ⟨Sum.inl ⟨b + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [midStateToPerm]
        have hnot : ¬ b + 1 ≤ b := by omega
        simp only [hnot, ↓reduceDIte]
    · cases b2m
      · refine ⟨Sum.inr (Sum.inr ⟨(⟨r, by omega⟩, ⟨s, by omega⟩), hrs⟩), Finset.mem_univ _, rfl⟩
      · have hsb_eq : s = b := h2 rfl
        subst s
        refine ⟨Sum.inr (Sum.inl ⟨r, by omega⟩), Finset.mem_univ _, rfl⟩
  · intro st _
    rcases st with s | (r | ⟨⟨r, s⟩, hrs⟩)
    · dsimp only [midStateToPerm]
      have hs := s.isLt
      split_ifs with h
      · rw [length_midStatePerm]; simp
      · rw [length_midStatePerm]; simp; congr 1; omega
    · dsimp only [midStateToPerm]
      rw [length_midStatePerm]; simp; congr 1; omega
    · dsimp only [midStateToPerm]
      rw [length_midStatePerm]; simp

/-! ## Exact evaluation at `q = -1` and infinite separation 26(c) ⊊ 26(a) -/

private lemma eval_neg_one_qInt (m : ℕ) : (qInt m).eval (-1) = if m % 2 = 0 then 0 else 1 := by
  induction m with
  | zero => simp [qInt]
  | succ k ih =>
    rw [qInt, Finset.sum_range_succ, Polynomial.eval_add, ← qInt, ih, Polynomial.eval_pow,
      Polynomial.eval_X]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : (j + j) % 2 = 0 := by omega
      have h2 : (j + j + 1) % 2 ≠ 0 := by omega
      have h3 : (-1 : ℤ) ^ (j + j) = 1 := by
        rw [show j + j = 2 * j by omega, pow_mul]; norm_num
      simp [h1, h2, h3]
    · have h2 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h3 : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      simp [h2, h3]

private lemma sum_neg_one_triangle (b : ℕ) :
    (∑ p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val },
      (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) = -(↑(b / 2) + 1) := by
  induction b with
  | zero =>
    have hcard : (Finset.univ : Finset { p : Fin 1 × Fin 1 // p.1.val ≤ p.2.val }) =
        {⟨(0, 0), le_rfl⟩} := by
      ext ⟨⟨r, s⟩, hrs⟩
      simp [Fin.eq_zero r, Fin.eq_zero s]
    rw [hcard, Finset.sum_singleton]
    norm_num
  | succ m ih =>
    -- Split `0 ≤ r ≤ s ≤ m + 1` into `s ≤ m` (the IH) and `s = m + 1` (`r ∈ [0..m+1]`).
    let T := (Finset.univ : Finset { p : Fin (m + 2) × Fin (m + 2) // p.1.val ≤ p.2.val })
    let T_le := T.filter fun p ↦ p.1.2.val ≤ m
    let T_top := T.filter fun p ↦ ¬ (p.1.2.val ≤ m)
    have hsplit : ∑ p ∈ T, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val) =
        (∑ p ∈ T_le, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) +
        (∑ p ∈ T_top, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) :=
      (Finset.sum_filter_add_sum_filter_not T (fun p ↦ p.1.2.val ≤ m) _).symm
    have hle : (∑ p ∈ T_le, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) = -(↑(m / 2) + 1) := by
      rw [← ih]
      symm
      refine Finset.sum_bij (fun p _ ↦
        ⟨(⟨p.1.1.val, by have := p.1.1.isLt; omega⟩, ⟨p.1.2.val, by have := p.1.2.isLt; omega⟩), p.2⟩)
        ?_ ?_ ?_ ?_
      · intro p _
        simp only [T_le, T, Finset.mem_filter, Finset.mem_univ, true_and]
        have := p.1.2.isLt; omega
      · intro p₁ _ p₂ _ h
        have h1 := congrArg (fun x ↦ x.1.1.val) h
        have h2 := congrArg (fun x ↦ x.1.2.val) h
        exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · intro p hp
        simp only [T_le, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hr : p.1.1.val ≤ m := le_trans p.2 hp
        refine ⟨⟨(⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, by omega⟩), p.2⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      · intro _ _; rfl
    have htop : (∑ p ∈ T_top, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) =
        (-1 : ℤ) ^ (m + 2) * (qInt (m + 2)).eval (-1) := by
      have hbij : (∑ p ∈ T_top, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val)) =
          ∑ r : Fin (m + 2), (-1 : ℤ) ^ (1 + r.val + (m + 1)) := by
        symm
        refine Finset.sum_bij (fun r _ ↦
          ⟨(r, ⟨m + 1, by omega⟩), by have := r.isLt; dsimp; omega⟩) ?_ ?_ ?_ ?_
        · intro r _
          simp only [T_top, T, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro r₁ _ r₂ _ h
          exact Fin.ext (congrArg (fun x ↦ x.1.1.val) h)
        · intro p hp
          simp only [T_top, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hs_eq : p.1.2.val = m + 1 := by have := p.1.2.isLt; omega
          refine ⟨p.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl (Fin.ext hs_eq.symm))⟩
        · intro _ _; rfl
      rw [hbij, qInt, Polynomial.eval_finsetSum, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ (1 + i + (m + 1))) (m + 2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.eval_pow, Polynomial.eval_X, ← pow_add]
      congr 1; omega
    rw [show ∑ p : { p : Fin (m + 2) × Fin (m + 2) // p.1.val ≤ p.2.val },
        (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val) = ∑ p ∈ T, (-1 : ℤ) ^ (1 + p.1.1.val + p.1.2.val) from rfl,
      hsplit, hle, htop, eval_neg_one_qInt]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hmod : (j + j + 2) % 2 = 0 := by omega
      have hdiv1 : (j + j) / 2 = j := by omega
      have hdiv2 : (j + j + 1) / 2 = j := by omega
      simp [hmod, hdiv1, hdiv2]
    · have hmod : (2 * j + 1 + 2) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * j + 1) / 2 = j := by omega
      have hdiv2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hpow : (-1 : ℤ) ^ (2 * j + 1 + 2) = -1 := by
        rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul]; norm_num
      simp only [hmod, ↓reduceIte, mul_one, hpow, hdiv1, hdiv2, Nat.cast_add, Nat.cast_one]
      ring

/-- **Exact evaluation at `q = -1`**:
$$F(\Lambda_{24153[1, \mathrm{id}_b, 1, 1, 1]}, -1) = -\lfloor b / 2 \rfloor.$$ -/
public theorem eval_neg_one_rankGenLower_omega24153Mid (b : ℕ) :
    (rankGenLower (omega24153Mid b)).eval (-1) = -(↑(b / 2) : ℤ) := by
  rw [rankGenLower_omega24153Mid, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [eval_neg_one_qInt (b + 2), eval_neg_one_qInt (b + 1), sum_neg_one_triangle]
  rcases Nat.even_or_odd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : (j + j) % 2 = 0 := by omega
    have h2 : (j + j + 1) % 2 ≠ 0 := by omega
    have hpow : (-1 : ℤ) ^ (j + j + 2) = 1 := by
      rw [show j + j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    simp [h1, h2, hpow]
  · have h2 : (2 * j + 1 + 1) % 2 = 0 := by omega
    simp [h2]

/-- For every `b ≥ 2`, `F(Λ_{24153[1, id_b, 1, 1, 1]}, q)` is **NOT** a product of cyclotomic
polynomials `Φ_d` (`d ≥ 2`), because its value at `-1` is `-⌊b / 2⌋ < 0`. -/
public theorem not_isCyclotomicProduct_omega24153Mid {b : ℕ} (hb : 2 ≤ b) :
    ¬ IsCyclotomicProduct (rankGenLower (omega24153Mid b)) := by
  intro hcyc
  have hnn := eval_neg_one_nonneg_of_isCyclotomicProduct hcyc
  rw [eval_neg_one_rankGenLower_omega24153Mid] at hnn
  have hpos : 1 ≤ b / 2 := by omega
  omega

/-- **Sharp Infinite Separation Theorem for 26(c) ⊊ 26(a)**:
for every `n ≥ 6`, there exists a rank-symmetric permutation `π ∈ S_n` (in fact an rc-involution
of growing degree `2n - 6`) whose rank generating polynomial is NOT a cyclotomic product. -/
public theorem exists_rankSymmetric_not_isCyclotomicProduct {n : ℕ} (hn : 6 ≤ n) :
    ∃ π : Perm (Fin n), IsRankSymmetric π ∧ ¬ IsCyclotomicProduct (rankGenLower π) := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b + 4 := ⟨n - 4, by omega⟩
  exact ⟨omega24153Mid b, isRankSymmetric_omega24153Mid b,
    not_isCyclotomicProduct_omega24153Mid (by omega)⟩

end WeakBruhat
