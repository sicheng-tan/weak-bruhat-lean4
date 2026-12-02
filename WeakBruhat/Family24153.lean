/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Inflation
public import WeakBruhat.Conjecture

/-!
# Infinite non-separable family from `24153` for Problems 26(a), 26(b), and 26(c)

This file formalizes the asymmetric inflation family discovered by our automated conjecturing
experiments: for any `m : ℕ` and any permutation `τ : Perm (Fin m)`, let
`inflate24153Last τ : Perm (Fin (m + 4))` be the substitution `24153[1, 1, 1, 1, τ]`.

Main theorems proved in this file (with zero `sorry`):
* `rankGenLower_omega24153`: for every `m : ℕ`,
  $$F(\Lambda_{24153[1,1,1,1,\mathrm{id}_m]}, q) = [m + 1]_q \cdot [m + 3]_q.$$
* `rankGenLower_inflate24153Last`: by the Master Substitution Factorization Law, for EVERY
  `τ : Perm (Fin m)`,
  $$F(\Lambda_{24153[1,1,1,1,\tau]}, q) = [m + 1]_q \cdot [m + 3]_q \cdot F(\Lambda_\tau, q).$$
* `not_isSeparable_inflate24153Last`: for every `m ≥ 1`, `inflate24153Last τ` contains `2413`
  and is therefore **never separable**.
* **Simultaneous infinite non-separable families** for ALL THREE open questions:
  * Problem 26(a): `isRankSymmetric_inflate24153Last` (whenever `τ` is rank-symmetric).
  * Problem 26(b): `dividesQFact_inflate24153Last` (whenever `DividesQFact τ`, e.g. any separable `τ`).
  * Problem 26(c): `isCyclotomicProduct_inflate24153Last` (whenever `IsCyclotomicProduct (F(Λ_τ))`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Explicit weight permutation `ω_m = 24153[1, 1, 1, 1, id_m]` -/

/-- Explicit permutation `ω_m = 24153[1, 1, 1, 1, id_m] ∈ S_{m + 4}`:
one-line notation `[1, m+2, 0, m+3, 2, 3, ..., m+1]`. -/
public def omega24153 (m : ℕ) : Perm (Fin (m + 4)) where
  toFun i :=
    if h0 : i.val = 0 then ⟨1, by omega⟩
    else if h1 : i.val = 1 then ⟨m + 2, by omega⟩
    else if h2 : i.val = 2 then ⟨0, by omega⟩
    else if h3 : i.val = 3 then ⟨m + 3, by omega⟩
    else ⟨i.val - 2, by have := i.isLt; omega⟩
  invFun v :=
    if h0 : v.val = 0 then ⟨2, by omega⟩
    else if h1 : v.val = 1 then ⟨0, by omega⟩
    else if h2 : v.val = m + 2 then ⟨1, by omega⟩
    else if h3 : v.val = m + 3 then ⟨3, by omega⟩
    else ⟨v.val + 2, by have := v.isLt; omega⟩
  left_inv i := by
    have hi := i.isLt
    ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; simp
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceDIte]
        have hm1 : m + 2 ≠ 1 := by omega
        simp [hm1]
      · by_cases h2 : i.val = 2
        · simp only [h2, ↓reduceDIte]; simp
        · by_cases h3 : i.val = 3
          · simp only [h3, ↓reduceDIte]
            have hm1 : m + 3 ≠ 1 := by omega
            simp [hm1]
          · simp only [h0, h1, h2, h3, ↓reduceDIte]
            have he0 : i.val - 2 ≠ 0 := by omega
            have he1 : i.val - 2 ≠ 1 := by omega
            have he2 : i.val - 2 ≠ m + 2 := by omega
            have he3 : i.val - 2 ≠ m + 3 := by omega
            simp only [he0, he1, he2, he3, ↓reduceDIte]
            omega
  right_inv v := by
    have hv := v.isLt
    ext
    dsimp only
    split_ifs <;> simp_all

private lemma omega24153_symm_val (m : ℕ) (v : Fin (m + 4)) :
    ((omega24153 m).symm v).val =
      if v.val = 0 then 2
      else if v.val = 1 then 0
      else if v.val = m + 2 then 1
      else if v.val = m + 3 then 3
      else v.val + 2 := by
  have hv := v.isLt
  change (if h0 : v.val = 0 then (⟨2, by omega⟩ : Fin (m + 4))
    else if h1 : v.val = 1 then ⟨0, by omega⟩
    else if h2 : v.val = m + 2 then ⟨1, by omega⟩
    else if h3 : v.val = m + 3 then ⟨3, by omega⟩
    else ⟨v.val + 2, by omega⟩).val = _
  split_ifs <;> rfl

/-- Exact inversion set of `omega24153 m`. -/
private lemma mem_invSet_omega24153 (m : ℕ) {a b : Fin (m + 4)} :
    (a, b) ∈ invSet (omega24153 m) ↔
      (a.val = 0 ∧ b.val = 1) ∨
      (a.val = 0 ∧ b.val = m + 2) ∨
      (2 ≤ a.val ∧ a.val ≤ m + 1 ∧ b.val = m + 2) ∨
      (2 ≤ a.val ∧ a.val ≤ m + 1 ∧ b.val = m + 3) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [mem_invSet_mk]
  change (a.val < b.val ∧ ((omega24153 m).symm b).val < ((omega24153 m).symm a).val) ↔ _
  rw [omega24153_symm_val, omega24153_symm_val]
  split_ifs <;> omega

/-! ## Explicit bijection `Fin (m + 1) × Fin (m + 3) ≃ lowerInterval (omega24153 m)` -/

/-- Position of value `v ∈ {0, ..., m + 3}` in `statePerm m b01 b0m2 r s`. -/
private def statePos (m : ℕ) (b01 b0m2 : Bool) (r s v : ℕ) : ℕ :=
  if b0m2 then
    if v = 0 then 2
    else if v = 1 then 0
    else if v = m + 2 then 1
    else if v = m + 3 then m + 3 - s
    else if v < m + 2 - s then v + 1
    else v + 2
  else
    if v = 0 then (if b01 then 1 else 0)
    else if v = 1 then (if b01 then 0 else 1)
    else if v = m + 2 then m + 2 - r
    else if v = m + 3 then m + 3 - s
    else if v < m + 2 - r then v
    else if v < m + 2 - s then v + 1
    else v + 2

private lemma statePos_lt {m r s v : ℕ} (b01 b0m2 : Bool)
    (hsr : s ≤ r) (hrm : r ≤ m) (hv : v < m + 4) :
    statePos m b01 b0m2 r s v < m + 4 := by
  unfold statePos
  cases b0m2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases b01 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  · split_ifs <;> omega

private lemma statePos_zero (m r s : ℕ) (b01 b0m2 : Bool) :
    statePos m b01 b0m2 r s 0 = if b0m2 then 2 else if b01 then 1 else 0 := by
  unfold statePos; cases b0m2 <;> simp

private lemma statePos_one (m r s : ℕ) (b01 b0m2 : Bool) :
    statePos m b01 b0m2 r s 1 = if b0m2 then 0 else if b01 then 0 else 1 := by
  unfold statePos; cases b0m2 <;> simp

private lemma statePos_m2 (m r s : ℕ) (b01 b0m2 : Bool) :
    statePos m b01 b0m2 r s (m + 2) = if b0m2 then 1 else m + 2 - r := by
  unfold statePos
  have h2 : m + 2 ≠ 1 := by omega
  cases b0m2 <;> simp [h2]

private lemma statePos_m3 (m r s : ℕ) (b01 b0m2 : Bool) :
    statePos m b01 b0m2 r s (m + 3) = m + 3 - s := by
  unfold statePos
  have h2 : m + 3 ≠ 1 := by omega
  cases b0m2 <;> simp [h2]

private lemma statePos_mid (m r s : ℕ) (b01 b0m2 : Bool) {x : ℕ} (hx1 : 2 ≤ x) (hx2 : x ≤ m + 1) :
    statePos m b01 b0m2 r s x =
      if b0m2 then (if x < m + 2 - s then x + 1 else x + 2)
      else (if x < m + 2 - r then x else if x < m + 2 - s then x + 1 else x + 2) := by
  unfold statePos
  have h0 : x ≠ 0 := by omega
  have h1 : x ≠ 1 := by omega
  have h2 : x ≠ m + 2 := by omega
  have h3 : x ≠ m + 3 := by omega
  cases b0m2 <;> simp [h0, h1, h2, h3]

private lemma statePos_inj {m r s v₁ v₂ : ℕ} (b01 b0m2 : Bool)
    (hsr : s ≤ r) (hrm : r ≤ m)
    (hv₁ : v₁ < m + 4) (hv₂ : v₂ < m + 4)
    (heq : statePos m b01 b0m2 r s v₁ = statePos m b01 b0m2 r s v₂) : v₁ = v₂ := by
  have hcases : ∀ x < m + 4, x = 0 ∨ x = 1 ∨ x = m + 2 ∨ x = m + 3 ∨ (2 ≤ x ∧ x ≤ m + 1) := by
    intro x hx; omega
  rcases hcases v₁ hv₁ with rfl | rfl | rfl | rfl | ⟨ha1, ha2⟩ <;>
    rcases hcases v₂ hv₂ with rfl | rfl | rfl | rfl | ⟨hb1, hb2⟩
  all_goals try rfl
  all_goals
    try rw [statePos_zero] at heq
    try rw [statePos_one] at heq
    try rw [statePos_m2] at heq
    try rw [statePos_m3] at heq
    try rw [statePos_mid _ _ _ _ _ ha1 ha2] at heq
    try rw [statePos_mid _ _ _ _ _ hb1 hb2] at heq
    cases b0m2 <;> cases b01 <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
      (try split_ifs at heq) <;> omega

/-- Permutation in `lowerInterval (omega24153 m)` determined by `(b01, b0m2, r, s)`. -/
private noncomputable def statePerm (m : ℕ) (b01 b0m2 : Bool) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r ≤ m) (_himp : b0m2 = true → b01 = true ∧ r = m) :
    Perm (Fin (m + 4)) :=
  let invF : Fin (m + 4) → Fin (m + 4) := fun v ↦
    ⟨statePos m b01 b0m2 r s v.val, statePos_lt b01 b0m2 hsr hrm v.isLt⟩
  have hinj : Function.Injective invF := fun v₁ v₂ h ↦
    Fin.ext (statePos_inj b01 b0m2 hsr hrm v₁.isLt v₂.isLt (congrArg Fin.val h))
  (Equiv.ofBijective invF (Finite.injective_iff_bijective.mp hinj)).symm

private lemma statePerm_symm_val (m : ℕ) (b01 b0m2 : Bool) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r ≤ m) (himp : b0m2 = true → b01 = true ∧ r = m)
    (v : Fin (m + 4)) :
    ((statePerm m b01 b0m2 r s hsr hrm himp).symm v).val = statePos m b01 b0m2 r s v.val := by
  unfold statePerm
  simp only [Equiv.symm_symm, Equiv.ofBijective_apply]

/-- Exact inversion set of `statePerm`. -/
private lemma mem_invSet_statePerm (m : ℕ) (b01 b0m2 : Bool) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r ≤ m) (himp : b0m2 = true → b01 = true ∧ r = m)
    {a b : Fin (m + 4)} :
    (a, b) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
      (b01 = true ∧ a.val = 0 ∧ b.val = 1) ∨
      (b0m2 = true ∧ a.val = 0 ∧ b.val = m + 2) ∨
      (m + 2 - r ≤ a.val ∧ a.val ≤ m + 1 ∧ b.val = m + 2) ∨
      (m + 2 - s ≤ a.val ∧ a.val ≤ m + 1 ∧ b.val = m + 3) := by
  rw [mem_invSet_mk]
  change (a.val < b.val ∧ ((statePerm m b01 b0m2 r s hsr hrm himp).symm b).val <
      ((statePerm m b01 b0m2 r s hsr hrm himp).symm a).val) ↔ _
  rw [statePerm_symm_val, statePerm_symm_val]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩
    have hbcases : b.val = 0 ∨ b.val = 1 ∨ b.val = m + 2 ∨ b.val = m + 3 ∨
        (2 ≤ b.val ∧ b.val ≤ m + 1) := by omega
    rcases hbcases with hb0 | hb1 | hbm2 | hbm3 | ⟨hb1, hb2⟩
    · omega
    · have ha0 : a.val = 0 := by omega
      rw [ha0, hb1, statePos_zero, statePos_one] at hpos
      cases hbm : b0m2
      · cases hb01 : b01
        · simp [hbm, hb01] at hpos
        · exact Or.inl ⟨rfl, ha0, hb1⟩
      · exact Or.inl ⟨(himp hbm).1, ha0, hb1⟩
    · rw [hbm2, statePos_m2] at hpos
      have hacases : a.val = 0 ∨ a.val = 1 ∨ (2 ≤ a.val ∧ a.val ≤ m + 1) := by omega
      rcases hacases with ha0 | ha1 | ⟨ha1, ha2⟩
      · rw [ha0, statePos_zero] at hpos
        cases hbm : b0m2
        · rw [hbm] at hpos
          cases b01
          · simp at hpos
          · simp at hpos; omega
        · exact Or.inr (Or.inl ⟨rfl, ha0, hbm2⟩)
      · rw [ha1, statePos_one] at hpos
        cases hbm : b0m2 <;> rw [hbm] at hpos
        · cases b01
          · simp at hpos; omega
          · simp at hpos
        · simp at hpos
      · rw [statePos_mid _ _ _ _ _ ha1 ha2] at hpos
        cases hbm : b0m2
        · rw [hbm] at hpos
          simp only [Bool.false_eq_true, ↓reduceIte] at hpos
          split_ifs at hpos <;> exact Or.inr (Or.inr (Or.inl ⟨by omega, ha2, hbm2⟩))
        · have hr := (himp hbm).2
          exact Or.inr (Or.inr (Or.inl ⟨by omega, ha2, hbm2⟩))
    · rw [hbm3, statePos_m3] at hpos
      have hacases : a.val = 0 ∨ a.val = 1 ∨ a.val = m + 2 ∨ (2 ≤ a.val ∧ a.val ≤ m + 1) := by omega
      rcases hacases with ha0 | ha1 | ham2 | ⟨ha1, ha2⟩
      · rw [ha0, statePos_zero] at hpos
        cases b0m2 <;> cases b01 <;> simp at hpos <;> omega
      · rw [ha1, statePos_one] at hpos
        cases b0m2
        · cases b01
          · simp at hpos; omega
          · simp at hpos
        · simp at hpos
      · rw [ham2, statePos_m2] at hpos
        cases b0m2 <;> (simp at hpos; omega)
      · rw [statePos_mid _ _ _ _ _ ha1 ha2] at hpos
        cases b0m2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;>
          split_ifs at hpos <;> exact Or.inr (Or.inr (Or.inr ⟨by omega, ha2, hbm3⟩))
    · rw [statePos_mid _ _ _ _ _ hb1 hb2] at hpos
      have hacases : a.val = 0 ∨ a.val = 1 ∨ (2 ≤ a.val ∧ a.val ≤ m + 1) := by omega
      rcases hacases with ha0 | ha1 | ⟨ha1, ha2⟩
      · rw [ha0, statePos_zero] at hpos
        cases b0m2 <;> cases b01 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;>
          split_ifs at hpos <;> omega
      · rw [ha1, statePos_one] at hpos
        cases b0m2 <;> cases b01 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;>
          split_ifs at hpos <;> omega
      · rw [statePos_mid _ _ _ _ _ ha1 ha2] at hpos
        cases b0m2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos <;>
          split_ifs at hpos <;> omega
  · rintro (⟨hb01, h1, h2⟩ | ⟨hb02, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [h1, h2, statePos_zero, statePos_one, hb01]
      cases b0m2 <;> simp
    · rw [h1, h2, statePos_zero, statePos_m2, hb02]
      simp
    · rw [h3, statePos_m2, statePos_mid _ _ _ _ _ (by omega) h2]
      cases b0m2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> exact ⟨by omega, by omega⟩
    · rw [h3, statePos_m3, statePos_mid _ _ _ _ _ (by omega) h2]
      cases b0m2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> exact ⟨by omega, by omega⟩

/-- `statePerm` always lies in `lowerInterval (omega24153 m)`. -/
private lemma statePerm_weakLE_omega24153 (m : ℕ) (b01 b0m2 : Bool) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r ≤ m) (himp : b0m2 = true → b01 = true ∧ r = m) :
    statePerm m b01 b0m2 r s hsr hrm himp ≤ᵂ omega24153 m := by
  intro ⟨a, b⟩ hab
  rw [mem_invSet_statePerm] at hab
  rw [mem_invSet_omega24153]
  rcases hab with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h2, h3⟩))

/-- Exact Coxeter length of `statePerm`: `(if b01 then 1 else 0) + (if b0m2 then 1 else 0) + r + s`. -/
private lemma length_statePerm (m : ℕ) (b01 b0m2 : Bool) (r s : ℕ)
    (hsr : s ≤ r) (hrm : r ≤ m) (himp : b0m2 = true → b01 = true ∧ r = m) :
    length (statePerm m b01 b0m2 r s hsr hrm himp) =
      (if b01 then 1 else 0) + (if b0m2 then 1 else 0) + r + s := by
  let u := statePerm m b01 b0m2 r s hsr hrm himp
  let I01 := (invSet u).filter fun p ↦ p.1.val = 0 ∧ p.2.val = 1
  let I02 := (invSet u).filter fun p ↦ p.1.val = 0 ∧ p.2.val = m + 2
  let Im2 := (invSet u).filter fun p ↦ 2 ≤ p.1.val ∧ p.2.val = m + 2
  let Im3 := (invSet u).filter fun p ↦ 2 ≤ p.1.val ∧ p.2.val = m + 3
  have hpart : invSet u = I01 ∪ I02 ∪ Im2 ∪ Im3 := by
    ext ⟨a, b⟩
    simp only [I01, I02, Im2, Im3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have h' := (mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mp h
      rcases h' with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, h1, h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, h1, h2⟩))
      · exact Or.inl (Or.inr ⟨h, by omega, h3⟩)
      · exact Or.inr ⟨h, by omega, h3⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint I01 I02 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hd2 : Disjoint (I01 ∪ I02) Im2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h2).2.1
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> have := (Finset.mem_filter.mp h1).2.1 <;> omega
  have hd3 : Disjoint (I01 ∪ I02 ∪ Im2) Im3 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1 <;> have := (Finset.mem_filter.mp h1).2.2 <;> omega
    · have := (Finset.mem_filter.mp h1).2.2; omega
  have hc01 : I01.card = if b01 then 1 else 0 := by
    cases hb1 : b01
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ hmem ⟨h1, h2⟩
      have h' := (mem_invSet_statePerm m false b0m2 r s hsr hrm (by simpa [hb1] using himp)).mp
        (by simpa [u, hb1] using hmem)
      rcases h' with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
    · simp only [↓reduceIte]
      have hsing : I01 = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [I01, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, u]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨(mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mpr (Or.inl ⟨hb1, rfl, rfl⟩),
            rfl, rfl⟩
      rw [hsing, Finset.card_singleton]
  have hc02 : I02.card = if b0m2 then 1 else 0 := by
    cases hb2 : b0m2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ hmem ⟨h1, h2⟩
      have h' := (mem_invSet_statePerm m b01 false r s hsr hrm (by simp)).mp
        (by simpa [u, hb2] using hmem)
      rcases h' with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
      · simp_all
      · simp_all
      · simp_all; omega
      · simp_all
    · simp only [↓reduceIte]
      have hsing : I02 = {(⟨0, by omega⟩, ⟨m + 2, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [I02, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, u]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨(mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mpr
            (Or.inr (Or.inl ⟨hb2, rfl, rfl⟩)), rfl, rfl⟩
      rw [hsing, Finset.card_singleton]
  have hcm2 : Im2.card = r := by
    rw [← Finset.card_range r]
    symm
    refine Finset.card_bij
      (fun t ht ↦ (⟨m + 2 - r + t, by have := Finset.mem_range.mp ht; omega⟩, ⟨m + 2, by omega⟩))
      ?_ ?_ ?_
    · intro t ht
      have ht' : t < r := Finset.mem_range.mp ht
      dsimp only [Im2, u]
      rw [Finset.mem_filter]
      refine ⟨(mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mpr ?_, by dsimp; omega, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, rfl⟩))
    · intro t₁ _ t₂ _ heq
      have := congrArg (fun p : Fin (m + 4) × Fin (m + 4) ↦ p.1.val) heq
      dsimp only at this; omega
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hinv, ha2, hbm2⟩
      dsimp only at ha2 hbm2
      have h' := (mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mp hinv
      have ha_bounds : m + 2 - r ≤ a.val ∧ a.val ≤ m + 1 := by
        rcases h' with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
        · omega
        · omega
        · exact ⟨h1, h2⟩
        · omega
      refine ⟨a.val - (m + 2 - r), Finset.mem_range.mpr (by omega),
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
  have hcm3 : Im3.card = s := by
    rw [← Finset.card_range s]
    symm
    refine Finset.card_bij
      (fun t ht ↦ (⟨m + 2 - s + t, by have := Finset.mem_range.mp ht; omega⟩, ⟨m + 3, by omega⟩))
      ?_ ?_ ?_
    · intro t ht
      have ht' : t < s := Finset.mem_range.mp ht
      dsimp only [Im3, u]
      rw [Finset.mem_filter]
      refine ⟨(mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mpr ?_, by dsimp; omega, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, rfl⟩))
    · intro t₁ _ t₂ _ heq
      have := congrArg (fun p : Fin (m + 4) × Fin (m + 4) ↦ p.1.val) heq
      dsimp only at this; omega
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hinv, ha2, hbm3⟩
      dsimp only at ha2 hbm3
      have h' := (mem_invSet_statePerm m b01 b0m2 r s hsr hrm himp).mp hinv
      have ha_bounds : m + 2 - s ≤ a.val ∧ a.val ≤ m + 1 := by
        rcases h' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, h2, _⟩
        · omega
        · omega
        · omega
        · exact ⟨h1, h2⟩
      refine ⟨a.val - (m + 2 - s), Finset.mem_range.mpr (by omega),
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
  show (invSet u).card = _
  rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hc01, hc02, hcm2, hcm3]

/-- Card of `{a : Fin (m + 4) | lo ≤ a.val ∧ a.val ≤ m + 1}` is `m + 2 - lo` when `lo ≤ m + 2`. -/
private lemma card_mid_interval (m lo : ℕ) (hlo : lo ≤ m + 2) :
    ((Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ lo ≤ a.val ∧ a.val ≤ m + 1).card =
      m + 2 - lo := by
  rw [← Finset.card_range (m + 2 - lo)]
  symm
  refine Finset.card_bij (fun t ht ↦ ⟨lo + t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_
  · intro t ht
    have ht' : t < m + 2 - lo := Finset.mem_range.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
  · intro t₁ _ t₂ _ heq
    have := congrArg Fin.val heq; dsimp at this; omega
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨_, h1, h2⟩
    exact ⟨a.val - lo, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

/-- Every `u ≤ᵂ omega24153 m` is of the form `statePerm m b01 b0m2 r s`. -/
private lemma exists_statePerm_of_weakLE {m : ℕ} {u : Perm (Fin (m + 4))}
    (hu : u ≤ᵂ omega24153 m) :
    ∃ (b01 b0m2 : Bool) (r s : ℕ) (hsr : s ≤ r) (hrm : r ≤ m)
      (himp : b0m2 = true → b01 = true ∧ r = m),
      u = statePerm m b01 b0m2 r s hsr hrm himp := by
  classical
  have hord_not : ∀ a b : Fin (m + 4), a < b → (a, b) ∉ invSet (omega24153 m) →
      u.symm a < u.symm b := by
    intro a b hab hnot
    have hnotu : (a, b) ∉ invSet u := fun h ↦ hnot (hu h)
    rw [mem_invSet_mk] at hnotu
    exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnotu ⟨hab, hlt⟩)
      (u.symm.injective.ne (ne_of_lt hab))
  have hchain : ∀ a b : Fin (m + 4), 2 ≤ a.val → a.val < b.val → b.val ≤ m + 1 →
      u.symm a < u.symm b := by
    intro a b ha hab hb
    apply hord_not a b (Fin.lt_def.mpr hab)
    rw [mem_invSet_omega24153]; omega
  have hm23 : u.symm ⟨m + 2, by omega⟩ < u.symm ⟨m + 3, by omega⟩ := by
    apply hord_not ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ (Fin.lt_def.mpr (by simp))
    rw [mem_invSet_omega24153]; dsimp; omega
  let b01 : Bool := decide ((⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet u)
  let b0m2 : Bool := decide ((⟨0, by omega⟩, ⟨m + 2, by omega⟩) ∈ invSet u)
  let Sr := (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦
    2 ≤ a.val ∧ a.val ≤ m + 1 ∧ (a, ⟨m + 2, by omega⟩) ∈ invSet u
  let Ss := (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦
    2 ≤ a.val ∧ a.val ≤ m + 1 ∧ (a, ⟨m + 3, by omega⟩) ∈ invSet u
  let r := Sr.card
  let s := Ss.card
  have hSsub : Ss ⊆ Sr := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨_, ha1, ha2, hinv⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, ha2, ?_⟩
    rw [mem_invSet_mk] at hinv ⊢
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), lt_trans hm23 hinv.2⟩
  have hsr : s ≤ r := Finset.card_le_card hSsub
  have hrm : r ≤ m := by
    have hsub : Sr ⊆ (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ 2 ≤ a.val ∧ a.val ≤ m + 1 :=
      fun a ha ↦ let h := (Finset.mem_filter.mp ha).2; Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
    calc r ≤ ((Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ 2 ≤ a.val ∧ a.val ≤ m + 1).card :=
            Finset.card_le_card hsub
      _ = m + 2 - 2 := card_mid_interval m 2 (by omega)
      _ = m := by omega
  have hsuffix : ∀ (T : Finset (Fin (m + 4))),
      (∀ a ∈ T, 2 ≤ a.val ∧ a.val ≤ m + 1) →
      (∀ a b : Fin (m + 4), a ∈ T → a.val < b.val → b.val ≤ m + 1 → b ∈ T) →
      ∀ a : Fin (m + 4), a ∈ T ↔ m + 2 - T.card ≤ a.val ∧ a.val ≤ m + 1 := by
    intro T hbounds hup
    have hcard_le : T.card ≤ m := by
      have hsub : T ⊆ (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ 2 ≤ a.val ∧ a.val ≤ m + 1 :=
        fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbounds a ha).1, (hbounds a ha).2⟩
      calc T.card ≤ ((Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ 2 ≤ a.val ∧ a.val ≤ m + 1).card :=
              Finset.card_le_card hsub
        _ = m + 2 - 2 := card_mid_interval m 2 (by omega)
        _ = m := by omega
    let Suff := (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦
      m + 2 - T.card ≤ a.val ∧ a.val ≤ m + 1
    have hcard_suff : Suff.card = T.card := by
      rw [card_mid_interval m (m + 2 - T.card) (by omega)]; omega
    have hT_eq : T = Suff := by
      apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard_suff)
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hbounds a ha).2⟩
      by_contra hlt
      have hge : a.val < m + 2 - T.card := by omega
      let Above := (Finset.univ : Finset (Fin (m + 4))).filter fun b ↦ a.val ≤ b.val ∧ b.val ≤ m + 1
      have hsub : Above ⊆ T := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨_, h1, h2⟩
        rcases eq_or_lt_of_le h1 with heq | hlt'
        · exact (Fin.ext heq : a = b) ▸ ha
        · exact hup a b ha hlt' h2
      have hcard_above : Above.card = m + 2 - a.val :=
        card_mid_interval m a.val (by have := (hbounds a ha).2; omega)
      have := Finset.card_le_card hsub
      rw [hcard_above] at this
      omega
    intro a
    conv_lhs => rw [hT_eq]
    simp [Suff]
  have hSr_iff : ∀ a : Fin (m + 4), a ∈ Sr ↔ m + 2 - r ≤ a.val ∧ a.val ≤ m + 1 :=
    hsuffix Sr (fun a ha ↦ let h := (Finset.mem_filter.mp ha).2; ⟨h.1, h.2.1⟩)
      (fun a b ha hab hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨_, ha1, _, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hb, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), lt_trans hinv.2 (hchain a b ha1 hab hb)⟩)
  have hSs_iff : ∀ a : Fin (m + 4), a ∈ Ss ↔ m + 2 - s ≤ a.val ∧ a.val ≤ m + 1 :=
    hsuffix Ss (fun a ha ↦ let h := (Finset.mem_filter.mp ha).2; ⟨h.1, h.2.1⟩)
      (fun a b ha hab hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨_, ha1, _, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hb, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), lt_trans hinv.2 (hchain a b ha1 hab hb)⟩)
  have himp : b0m2 = true → b01 = true ∧ r = m := by
    intro hb2
    have h0m2 : (⟨0, by omega⟩, ⟨m + 2, by omega⟩) ∈ invSet u := of_decide_eq_true hb2
    have hlt0m2 : u.symm ⟨m + 2, by omega⟩ < u.symm ⟨0, by omega⟩ := (mem_invSet_mk.mp h0m2).2
    have h1m2 : u.symm ⟨1, by omega⟩ < u.symm ⟨m + 2, by omega⟩ :=
      hord_not ⟨1, by omega⟩ ⟨m + 2, by omega⟩ (Fin.lt_def.mpr (by simp))
        (by rw [mem_invSet_omega24153]
            rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> dsimp only at h1 <;> omega)
    refine ⟨decide_eq_true (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by simp), lt_trans h1m2 hlt0m2⟩), ?_⟩
    have hall : Sr = (Finset.univ : Finset (Fin (m + 4))).filter fun a ↦ 2 ≤ a.val ∧ a.val ≤ m + 1 := by
      ext a
      simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha1, ha2, _⟩; exact ⟨ha1, ha2⟩
      · rintro ⟨ha1, ha2⟩
        refine ⟨ha1, ha2, ?_⟩
        have h0a : u.symm ⟨0, by omega⟩ < u.symm a :=
          hord_not ⟨0, by omega⟩ a (Fin.lt_def.mpr (by show 0 < a.val; omega))
            (by rw [mem_invSet_omega24153]; omega)
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by show a.val < m + 2; omega), lt_trans hlt0m2 h0a⟩
    show Sr.card = m
    rw [hall, card_mid_interval m 2 (by omega)]
    omega
  refine ⟨b01, b0m2, r, s, hsr, hrm, himp, invSet_inj ?_⟩
  ext ⟨a, b⟩
  rw [mem_invSet_statePerm]
  constructor
  · intro hab
    have hω := (mem_invSet_omega24153 m).mp (hu hab)
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      have ha : a = ⟨0, by omega⟩ := Fin.ext h1
      have hb : b = ⟨1, by omega⟩ := Fin.ext h2
      exact ⟨decide_eq_true (ha ▸ hb ▸ hab), h1, h2⟩
    · right; left
      have ha : a = ⟨0, by omega⟩ := Fin.ext h1
      have hb : b = ⟨m + 2, by omega⟩ := Fin.ext h2
      exact ⟨decide_eq_true (ha ▸ hb ▸ hab), h1, h2⟩
    · right; right; left
      have hb : b = ⟨m + 2, by omega⟩ := Fin.ext h3
      have hmem : a ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hb ▸ hab⟩
      have hbounds := (hSr_iff a).mp hmem
      exact ⟨hbounds.1, hbounds.2, h3⟩
    · right; right; right
      have hb : b = ⟨m + 3, by omega⟩ := Fin.ext h3
      have hmem : a ∈ Ss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hb ▸ hab⟩
      have hbounds := (hSs_iff a).mp hmem
      exact ⟨hbounds.1, hbounds.2, h3⟩
  · rintro (⟨hb1, h1, h2⟩ | ⟨hb2, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have ha : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      have hb : b = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := Fin.ext h2
      rw [ha, hb]; exact of_decide_eq_true hb1
    · have ha : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h1
      have hb : b = ⟨m + 2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ := Fin.ext h2
      rw [ha, hb]; exact of_decide_eq_true hb2
    · have hb : b = ⟨m + 2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ := Fin.ext h3
      rw [hb]; exact (Finset.mem_filter.mp ((hSr_iff a).mpr ⟨h1, h2⟩)).2.2.2
    · have hb : b = ⟨m + 3, Nat.lt_succ_self _⟩ := Fin.ext h3
      rw [hb]; exact (Finset.mem_filter.mp ((hSs_iff a).mpr ⟨h1, h2⟩)).2.2.2

/-- Map `(x, y) : Fin (m + 1) × Fin (m + 3)` bijectively onto `lowerInterval (omega24153 m)`
with `length (pairToPerm m p) = p.1.val + p.2.val`. -/
private noncomputable def pairToPerm (m : ℕ) (p : Fin (m + 1) × Fin (m + 3)) : Perm (Fin (m + 4)) :=
  if h1 : p.2.val ≤ m then
    if h2 : p.1.val ≤ p.2.val then
      statePerm m false false p.2.val p.1.val h2 h1 (by simp)
    else
      statePerm m true false (p.1.val - 1) p.2.val (by omega) (by have := p.1.isLt; omega) (by simp)
  else if h3 : p.2.val = m + 1 then
    statePerm m true false m p.1.val (by have := p.1.isLt; omega) le_rfl (by simp)
  else
    statePerm m true true m p.1.val (by have := p.1.isLt; omega) le_rfl (fun _ ↦ ⟨rfl, rfl⟩)

/-- **Closed-form weight theorem for `24153[1, 1, 1, 1, id_m]`**:
$$F(\Lambda_{\omega_m}, q) = [m + 1]_q \cdot [m + 3]_q.$$ -/
public theorem rankGenLower_omega24153 (m : ℕ) :
    rankGenLower (omega24153 m) = qInt (m + 1) * qInt (m + 3) := by
  classical
  have hq : qInt (m + 1) * qInt (m + 3) =
      ∑ p : Fin (m + 1) × Fin (m + 3), Polynomial.X ^ (p.1.val + p.2.val) := by
    rw [qInt, qInt, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.isLt, Finset.mem_range.mpr p.2.isLt⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      exact ⟨(⟨a, Finset.mem_range.mp ha⟩, ⟨b, Finset.mem_range.mp hb⟩), Finset.mem_univ _, rfl⟩
    · intro p _; rw [pow_add]
  rw [hq, rankGenLower]
  symm
  refine Finset.sum_bij (fun p _ ↦ pairToPerm m p) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_lowerInterval]
    unfold pairToPerm
    split_ifs <;> exact statePerm_weakLE_omega24153 _ _ _ _ _ _ _ _
  · intro p₁ _ p₂ _ heq
    have hp1a := p₁.1.isLt; have hp1b := p₁.2.isLt
    have hp2a := p₂.1.isLt; have hp2b := p₂.2.isLt
    have hinv := congrArg invSet heq
    have hrec : ∀ {b01 b0m2 b01' b0m2' : Bool} {r s r' s' : ℕ}
        {hsr : s ≤ r} {hrm : r ≤ m} {himp : b0m2 = true → b01 = true ∧ r = m}
        {hsr' : s' ≤ r'} {hrm' : r' ≤ m} {himp' : b0m2' = true → b01' = true ∧ r' = m},
        invSet (statePerm m b01 b0m2 r s hsr hrm himp) =
          invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') →
        b01 = b01' ∧ b0m2 = b0m2' ∧ r = r' ∧ s = s' := by
      intro b01 b0m2 b01' b0m2' r s r' s' hsr hrm himp hsr' hrm' himp' h
      have h01 : b01 = b01' := by
        have hm : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
            (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
          rw [h]
        rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
        cases b01 <;> cases b01' <;> simp at hm <;> rfl
      have h02 : b0m2 = b0m2' := by
        have hm : (⟨0, by omega⟩, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
            (⟨0, by omega⟩, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
          rw [h]
        rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
        cases b0m2 <;> cases b0m2' <;> simp at hm <;> try rfl
        all_goals omega
      have hr : r = r' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let a : Fin (m + 4) := ⟨m + 2 - r', by omega⟩
          have hm : (a, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
              (a, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
            rw [h]
          rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
          have hL := hm.mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [a]; omega, by dsimp [a]; omega, rfl⟩)))
          rcases hL with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ <;> dsimp [a] at h1 <;> omega
        · let a : Fin (m + 4) := ⟨m + 2 - r, by omega⟩
          have hm : (a, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
              (a, ⟨m + 2, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
            rw [h]
          rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
          have hR := hm.mp (Or.inr (Or.inr (Or.inl ⟨by dsimp [a]; omega, by dsimp [a]; omega, rfl⟩)))
          rcases hR with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩ <;> dsimp [a] at h1 <;> omega
      have hs : s = s' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let a : Fin (m + 4) := ⟨m + 2 - s', by omega⟩
          have hm : (a, ⟨m + 3, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
              (a, ⟨m + 3, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
            rw [h]
          rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
          have hL := hm.mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp [a]; omega, by dsimp [a]; omega, rfl⟩)))
          rcases hL with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨h1, _, _⟩ <;> dsimp [a] at h1 <;> omega
        · let a : Fin (m + 4) := ⟨m + 2 - s, by omega⟩
          have hm : (a, ⟨m + 3, by omega⟩) ∈ invSet (statePerm m b01 b0m2 r s hsr hrm himp) ↔
              (a, ⟨m + 3, by omega⟩) ∈ invSet (statePerm m b01' b0m2' r' s' hsr' hrm' himp') := by
            rw [h]
          rw [mem_invSet_statePerm, mem_invSet_statePerm] at hm
          have hR := hm.mp (Or.inr (Or.inr (Or.inr ⟨by dsimp [a]; omega, by dsimp [a]; omega, rfl⟩)))
          rcases hR with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨h1, _, _⟩ <;> dsimp [a] at h1 <;> omega
      exact ⟨h01, h02, hr, hs⟩
    unfold pairToPerm at hinv
    split_ifs at hinv <;> rcases hrec hinv with ⟨h1, h2, h3, h4⟩
    all_goals first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro u hu
    rcases exists_statePerm_of_weakLE (mem_lowerInterval.mp hu) with
      ⟨b01, b0m2, r, s, hsr, hrm, himp, rfl⟩
    cases b0m2
    · cases b01
      · refine ⟨(⟨s, by omega⟩, ⟨r, by omega⟩), Finset.mem_univ _, ?_⟩
        unfold pairToPerm
        simp only [hrm, ↓reduceDIte, hsr]
      · by_cases hrm_eq : r = m
        · subst r
          refine ⟨(⟨s, by omega⟩, ⟨m + 1, by omega⟩), Finset.mem_univ _, ?_⟩
          unfold pairToPerm
          have h1 : ¬ m + 1 ≤ m := by omega
          simp only [h1, ↓reduceDIte]
        · refine ⟨(⟨r + 1, by omega⟩, ⟨s, by omega⟩), Finset.mem_univ _, ?_⟩
          unfold pairToPerm
          have h1 : s ≤ m := by omega
          have h2 : ¬ r + 1 ≤ s := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    · have ⟨hb1, hr⟩ := himp rfl
      subst hb1; subst r
      refine ⟨(⟨s, by omega⟩, ⟨m + 2, by omega⟩), Finset.mem_univ _, ?_⟩
      unfold pairToPerm
      have h1 : ¬ m + 2 ≤ m := by omega
      have h2 : ¬ m + 2 = m + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
  · intro p _
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    congr 1
    unfold pairToPerm
    split_ifs with h1 h2 h3 <;> rw [length_statePerm] <;> simp <;> omega

/-! ## General block inflation `24153[1, 1, 1, 1, τ]` and infinite families for 26(a), 26(b), 26(c) -/

/-- Block-size vector `![1, 1, 1, 1, m] : Fin 5 → ℕ`. -/
public def size24153Last (m : ℕ) : Fin 5 → ℕ := ![1, 1, 1, 1, m]

public lemma sum_size24153Last (m : ℕ) : ∑ r : Fin 5, size24153Last m r = m + 4 := by
  simp [size24153Last, Fin.sum_univ_five]
  omega

/-- Block family `[1, 1, 1, 1, τ]` on `size24153Last m`. -/
public def blocks24153Last {m : ℕ} (τ : Perm (Fin m)) :
    ∀ r : Fin 5, Perm (Fin (size24153Last m r))
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => τ

/-- The substitution permutation `24153[1, 1, 1, 1, τ] ∈ S_{m + 4}`. -/
public def inflate24153Last {m : ℕ} (τ : Perm (Fin m)) : Perm (Fin (m + 4)) :=
  castPerm (sum_size24153Last m) (inflatePerm perm24153 (blocks24153Last τ))

private lemma posBlockEquiv_24153_val (m : ℕ) (r : Fin 5) (j : Fin (size24153Last m r)) :
    (posBlockEquiv (size24153Last m) ⟨r, j⟩).val = r.val + j.val := by
  change (finSigmaFinEquiv (n := size24153Last m) ⟨r, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  match r with
  | ⟨0, _⟩ => simp [size24153Last]
  | ⟨1, _⟩ => simp [size24153Last]
  | ⟨2, _⟩ => simp [size24153Last, Fin.sum_univ_two]
  | ⟨3, _⟩ => simp [size24153Last, Fin.sum_univ_three]
  | ⟨4, _⟩ => simp [size24153Last, Fin.sum_univ_four]

private lemma valBlockEquiv_24153_val (m : ℕ) (v : Fin 5)
    (j : Fin (size24153Last m (perm24153.symm v))) :
    (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val =
      (match v with
       | ⟨0, _⟩ => 0
       | ⟨1, _⟩ => 1
       | ⟨2, _⟩ => 2
       | ⟨3, _⟩ => m + 2
       | ⟨4, _⟩ => m + 3) + j.val := by
  change (finSigmaFinEquiv (n := fun u ↦ size24153Last m (perm24153.symm u)) ⟨v, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  match v with
  | ⟨0, _⟩ => simp [perm24153, mkPerm, size24153Last]
  | ⟨1, _⟩ => simp [perm24153, mkPerm, size24153Last]
  | ⟨2, _⟩ => simp [perm24153, mkPerm, size24153Last, Fin.sum_univ_two]
  | ⟨3, _⟩ => simp [perm24153, mkPerm, size24153Last, Fin.sum_univ_three]; omega
  | ⟨4, _⟩ => simp [perm24153, mkPerm, size24153Last, Fin.sum_univ_four]; omega

/-- The weight permutation `inflateIdPerm perm24153 (size24153Last m)` equals `omega24153 m`. -/
private lemma castPerm_inflateIdPerm_24153 (m : ℕ) :
    castPerm (sum_size24153Last m) (inflateIdPerm perm24153 (size24153Last m)) = omega24153 m := by
  apply Equiv.symm_bijective.injective
  ext x
  obtain ⟨⟨v, j⟩, hx⟩ := (valBlockEquiv perm24153 (size24153Last m)).surjective
    (finCongr (sum_size24153Last m).symm x)
  have hx' : x = finCongr (sum_size24153Last m) (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩) := by
    rw [hx]; simp
  rw [hx']
  have hlhs : ((castPerm (sum_size24153Last m) (inflateIdPerm perm24153 (size24153Last m))).symm
      (finCongr (sum_size24153Last m) (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩))).val =
      (posBlockEquiv (size24153Last m) ⟨perm24153.symm v, j⟩).val := by
    simp only [castPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      inflateIdPerm, inflatePerm_symm_valBlockEquiv]
    rfl
  rw [hlhs, posBlockEquiv_24153_val, omega24153_symm_val]
  change _ =
    if (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val = 0 then 2
    else if (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val = 1 then 0
    else if (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val = m + 2 then 1
    else if (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val = m + 3 then 3
    else (valBlockEquiv perm24153 (size24153Last m) ⟨v, j⟩).val + 2
  rw [valBlockEquiv_24153_val]
  clear hlhs hx' hx x
  match v with
  | ⟨0, _⟩ =>
    have hj : j.val < 1 := j.isLt
    have hp : (perm24153.symm ⟨0, by decide⟩).val = 2 := by decide
    dsimp only; rw [hp]; split_ifs <;> omega
  | ⟨1, _⟩ =>
    have hj : j.val < 1 := j.isLt
    have hp : (perm24153.symm ⟨1, by decide⟩).val = 0 := by decide
    dsimp only; rw [hp]; split_ifs <;> omega
  | ⟨2, _⟩ =>
    have hj : j.val < m := j.isLt
    have hp : (perm24153.symm ⟨2, by decide⟩).val = 4 := by decide
    dsimp only; rw [hp]; split_ifs <;> omega
  | ⟨3, _⟩ =>
    have hj : j.val < 1 := j.isLt
    have hp : (perm24153.symm ⟨3, by decide⟩).val = 1 := by decide
    dsimp only; rw [hp]; split_ifs <;> omega
  | ⟨4, _⟩ =>
    have hj : j.val < 1 := j.isLt
    have hp : (perm24153.symm ⟨4, by decide⟩).val = 3 := by decide
    dsimp only; rw [hp]; split_ifs <;> omega

/-- **Exact factorization theorem for the infinite non-separable family `24153[1,1,1,1,τ]`**:
$$F(\Lambda_{24153[1,1,1,1,\tau]}, q) = [m + 1]_q \cdot [m + 3]_q \cdot F(\Lambda_\tau, q).$$ -/
public theorem rankGenLower_inflate24153Last {m : ℕ} (τ : Perm (Fin m)) :
    rankGenLower (inflate24153Last τ) = qInt (m + 1) * qInt (m + 3) * rankGenLower τ := by
  rw [inflate24153Last, rankGenLower_castPerm, rankGenLower_inflatePerm]
  have hw : rankGenLower (inflateIdPerm perm24153 (size24153Last m)) =
      qInt (m + 1) * qInt (m + 3) := by
    rw [← rankGenLower_castPerm (sum_size24153Last m), castPerm_inflateIdPerm_24153,
      rankGenLower_omega24153]
  have hone : ∀ {k : ℕ}, k = 1 → rankGenLower (1 : Perm (Fin k)) = 1 := by
    rintro k rfl
    have huniv : lowerInterval (1 : Perm (Fin 1)) = {1} := by
      ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
    simp [rankGenLower, huniv]
  rw [hw, Fin.prod_univ_five]
  simp only [blocks24153Last, hone (rfl : size24153Last m 0 = 1),
    hone (rfl : size24153Last m 1 = 1), hone (rfl : size24153Last m 2 = 1),
    hone (rfl : size24153Last m 3 = 1), one_mul]
  rfl

/-- For every `m ≥ 1` and every `τ : Perm (Fin m)`, `inflate24153Last τ` contains `2413`
and is therefore **non-separable**. -/
public theorem not_isSeparable_inflate24153Last {m : ℕ} (hm : 1 ≤ m) (τ : Perm (Fin m)) :
    ¬ IsSeparable (inflate24153Last τ) := by
  intro hsep
  have hm0 : 0 < m := by omega
  have happ : ∀ (r : Fin 5) (j : Fin (size24153Last m r)),
      (inflate24153Last τ (finCongr (sum_size24153Last m) (posBlockEquiv (size24153Last m) ⟨r, j⟩))).val =
        (valBlockEquiv perm24153 (size24153Last m)
          ⟨perm24153 r, (blocks24153Last τ r j).cast (by rw [Equiv.symm_apply_apply])⟩).val := by
    intro r j
    simp [inflate24153Last, castPerm, inflatePerm]
  have h0 : (inflate24153Last τ ⟨0, by omega⟩).val = 1 := by
    have hp : (⟨0, by omega⟩ : Fin (m + 4)) =
        finCongr (sum_size24153Last m) (posBlockEquiv (size24153Last m) ⟨0, ⟨0, by simp [size24153Last]⟩⟩) := by
      ext; change 0 = (posBlockEquiv (size24153Last m) ⟨0, ⟨0, _⟩⟩).val
      rw [posBlockEquiv_24153_val]; rfl
    rw [hp, happ, valBlockEquiv_24153_val]
    rfl
  have h1 : (inflate24153Last τ ⟨1, by omega⟩).val = m + 2 := by
    have hp : (⟨1, by omega⟩ : Fin (m + 4)) =
        finCongr (sum_size24153Last m) (posBlockEquiv (size24153Last m) ⟨1, ⟨0, by simp [size24153Last]⟩⟩) := by
      ext; change 1 = (posBlockEquiv (size24153Last m) ⟨1, ⟨0, _⟩⟩).val
      rw [posBlockEquiv_24153_val]; rfl
    rw [hp, happ, valBlockEquiv_24153_val]
    rfl
  have h2 : (inflate24153Last τ ⟨2, by omega⟩).val = 0 := by
    have hp : (⟨2, by omega⟩ : Fin (m + 4)) =
        finCongr (sum_size24153Last m) (posBlockEquiv (size24153Last m) ⟨2, ⟨0, by simp [size24153Last]⟩⟩) := by
      ext; change 2 = (posBlockEquiv (size24153Last m) ⟨2, ⟨0, _⟩⟩).val
      rw [posBlockEquiv_24153_val]; rfl
    rw [hp, happ, valBlockEquiv_24153_val]
    rfl
  have h4 : 2 ≤ (inflate24153Last τ ⟨4, by omega⟩).val ∧
      (inflate24153Last τ ⟨4, by omega⟩).val < m + 2 := by
    have hp : (⟨4, by omega⟩ : Fin (m + 4)) =
        finCongr (sum_size24153Last m) (posBlockEquiv (size24153Last m) ⟨4, ⟨0, hm0⟩⟩) := by
      ext; change 4 = (posBlockEquiv (size24153Last m) ⟨4, ⟨0, hm0⟩⟩).val
      rw [posBlockEquiv_24153_val]; rfl
    rw [hp, happ, valBlockEquiv_24153_val]
    have hlt : (blocks24153Last τ 4 ⟨0, hm0⟩).val < m := (blocks24153Last τ 4 ⟨0, hm0⟩).isLt
    change 2 ≤ 2 + (blocks24153Last τ 4 ⟨0, hm0⟩).val ∧
      2 + (blocks24153Last τ 4 ⟨0, hm0⟩).val < m + 2
    omega
  exact hsep.1 (containsPattern_2413_of_indices
    (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (i₂ := ⟨2, by omega⟩) (i₃ := ⟨4, by omega⟩)
    (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by rw [h2, h0]; omega))
    (Fin.lt_def.mpr (by rw [h0]; omega))
    (Fin.lt_def.mpr (by rw [h1]; omega)))

/-- Every `qInt k` (`k ≥ 1`) is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public lemma isCyclotomicProduct_qInt {k : ℕ} (hk : 1 ≤ k) : IsCyclotomicProduct (qInt k) := by
  refine ⟨(k.divisors.erase 1).val, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ k.divisors.erase 1 := hd
    have hne : d ≠ 1 := (Finset.mem_erase.mp hmem).1
    have hpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hmem).2
    omega
  · rw [qInt, ← Polynomial.prod_cyclotomic_eq_geom_sum hk ℤ]
    rfl

public lemma isCyclotomicProduct_mul {p q : Polynomial ℤ}
    (hp : IsCyclotomicProduct p) (hq : IsCyclotomicProduct q) :
    IsCyclotomicProduct (p * q) := by
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  refine ⟨s + t, ?_, ?_⟩
  · intro d hd
    rcases Multiset.mem_add.mp hd with h | h
    · exact hs d h
    · exact ht d h
  · rw [Multiset.map_add, Multiset.prod_add]

public lemma palindromicPoly_qInt (k : ℕ) : PalindromicPoly (qInt k) := by
  cases k with
  | zero =>
    simp only [qInt, Finset.range_zero, Finset.sum_empty]
    intro i hi; simp
  | succ k =>
    exact (symmetricUnimodal_X_pow_sum k).1

/-- **Infinite non-separable family for Problem 26(a)**:
if `τ` is rank-symmetric, then `24153[1,1,1,1,τ]` is rank-symmetric (and non-separable for `m ≥ 1`). -/
public theorem isRankSymmetric_inflate24153Last {m : ℕ} {τ : Perm (Fin m)}
    (hτ : IsRankSymmetric τ) : IsRankSymmetric (inflate24153Last τ) := by
  rw [IsRankSymmetric, rankGenLower_inflate24153Last]
  exact palindromicPoly_mul
    (palindromicPoly_mul (palindromicPoly_qInt (m + 1)) (palindromicPoly_qInt (m + 3))) hτ

/-- **Infinite non-separable family for Problem 26(b)**:
if `F(Λ_τ, q) ∣ [m]!_q`, then `F(Λ_{24153[1,1,1,1,τ]}, q) ∣ [m + 4]!_q` (non-separable for `m ≥ 1`). -/
public theorem dividesQFact_inflate24153Last {m : ℕ} {τ : Perm (Fin m)}
    (hτ : DividesQFact τ) : DividesQFact (inflate24153Last τ) := by
  rcases hτ with ⟨q, hq⟩
  refine ⟨q * qInt (m + 2) * qInt (m + 4), ?_⟩
  rw [rankGenLower_inflate24153Last]
  have hf : qFact (m + 4) =
      qFact m * qInt (m + 1) * qInt (m + 2) * qInt (m + 3) * qInt (m + 4) := by
    simp only [qFact]
  rw [hf, hq]
  ring

/-- **Infinite non-separable family for Problem 26(c)**:
if `F(Λ_τ, q)` is a product of cyclotomic polynomials, then so is `F(Λ_{24153[1,1,1,1,τ]}, q)`. -/
public theorem isCyclotomicProduct_inflate24153Last {m : ℕ} {τ : Perm (Fin m)}
    (hτ : IsCyclotomicProduct (rankGenLower τ)) :
    IsCyclotomicProduct (rankGenLower (inflate24153Last τ)) := by
  rw [rankGenLower_inflate24153Last]
  exact isCyclotomicProduct_mul
    (isCyclotomicProduct_mul (isCyclotomicProduct_qInt (by omega))
      (isCyclotomicProduct_qInt (by omega))) hτ

end WeakBruhat
