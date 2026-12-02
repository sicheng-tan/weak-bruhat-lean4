/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import WeakBruhat.Inversion

/-!
# Right weak Bruhat order on `S_n`

`u ≤ᵂ π` iff `Inv(u) ⊆ Inv(π)` (value-recorded inversions).

Key structural theorems proved in this file:
* `weakLE_antisymm`, `one_weakLE`, `weakLE_reversePerm` — `≤ᵂ` is a bounded partial order.
* `length_mono` — `u ≤ᵂ π → ℓ(u) ≤ ℓ(π)`.
* **Canonical anti-isomorphism** `u ↦ π⁻¹ * u`:
  maps `lowerInterval π` bijectively onto `lowerInterval π⁻¹`, reversing order and sending
  `ℓ(u)` to `ℓ(π) - ℓ(u)`.
* **Conjugation automorphism** `u ↦ w₀ * u * w₀`:
  maps `lowerInterval π` bijectively onto `lowerInterval (w₀ * π * w₀)`, preserving order
  and length.
* **Upper/lower duality** `u ↦ u * w₀`:
  maps `upperInterval π` bijectively onto `lowerInterval (π * w₀)` with
  `ℓ(u) - ℓ(π) = ℓ(π * w₀) - ℓ(u * w₀)`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv

variable {n : ℕ}

/-- Right weak order as a `Prop` on permutations: `u ≤ᵂ π ↔ Inv(u) ⊆ Inv(π)`. -/
public def WeakLE (u π : Perm (Fin n)) : Prop :=
  invSet u ⊆ invSet π

infixl:50 " ≤ᵂ " => WeakLE

public lemma weakLE_refl (π : Perm (Fin n)) : π ≤ᵂ π :=
  Finset.Subset.rfl

public lemma weakLE_trans {u v w : Perm (Fin n)} (huv : u ≤ᵂ v) (hvw : v ≤ᵂ w) :
    u ≤ᵂ w :=
  subset_trans huv hvw

public lemma weakLE_antisymm {u v : Perm (Fin n)} (huv : u ≤ᵂ v) (hvu : v ≤ᵂ u) :
    u = v :=
  invSet_inj (Finset.Subset.antisymm huv hvu)

public lemma one_weakLE (π : Perm (Fin n)) : (1 : Perm (Fin n)) ≤ᵂ π := by
  simp [WeakLE, invSet_one]

public lemma weakLE_reversePerm (π : Perm (Fin n)) : π ≤ᵂ reversePerm := by
  intro p hp
  rw [invSet_reversePerm, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (mem_invSet.mp hp).1⟩

/-- Adjacent transposition `sᵢ = (i, i+1)` on positions. -/
public def adjacentTransposition (i : Fin n) (hi : (i.val + 1 : ℕ) < n) : Perm (Fin n) :=
  Equiv.swap i ⟨i.val + 1, hi⟩

/-- Covering relation: `π ⋖ π sᵢ` when length increases by 1. -/
public def WeakCover (π ρ : Perm (Fin n)) : Prop :=
  π ≤ᵂ ρ ∧ length ρ = length π + 1 ∧
    ∃ i : Fin n, ∃ hi : (i.val + 1 : ℕ) < n, ρ = π * adjacentTransposition i hi

/-- Lower weak interval `Λ_π = [id, π]`. -/
public noncomputable def lowerInterval (π : Perm (Fin n)) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun u ↦ u ≤ᵂ π

/-- Upper weak interval `V_π = [π, w₀]`. -/
public noncomputable def upperInterval (π : Perm (Fin n)) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun u ↦ π ≤ᵂ u ∧ u ≤ᵂ reversePerm

public lemma mem_lowerInterval {u π : Perm (Fin n)} :
    u ∈ lowerInterval π ↔ u ≤ᵂ π := by
  simp [lowerInterval]

public lemma mem_upperInterval {u π : Perm (Fin n)} :
    u ∈ upperInterval π ↔ π ≤ᵂ u := by
  simp [upperInterval, weakLE_reversePerm]

/-- Length is monotone in the weak order. -/
public lemma length_mono {u π : Perm (Fin n)} (h : u ≤ᵂ π) : length u ≤ length π :=
  Finset.card_le_card h

/-! ## Canonical anti-isomorphism `[id, π]_R^op ≅ [id, π⁻¹]_R` -/

/-- For `u ≤ᵂ π`, the inversions of `π⁻¹ * u` correspond bijectively to `Inv(π) \ Inv(u)`
via `(a, b) ↦ (π b, π a)`. -/
public lemma mem_invSet_inv_mul_iff {u π : Perm (Fin n)} (h : u ≤ᵂ π) {a b : Fin n} :
    (a, b) ∈ invSet (π⁻¹ * u) ↔ (π b, π a) ∈ invSet π \ invSet u := by
  rw [mem_invSet_mk, Finset.mem_sdiff, mem_invSet_mk, mem_invSet_mk]
  have hsymm : ∀ x, (π⁻¹ * u).symm x = u.symm (π x) := fun x ↦ by
    simp [perm_mul_symm_apply, perm_inv_symm_apply]
  rw [hsymm, hsymm]
  constructor
  · rintro ⟨hab, hu⟩
    have hba : π b < π a := by
      rcases lt_trichotomy (π b) (π a) with hlt | heq | hgt
      · exact hlt
      · exact absurd (π.injective heq) (ne_of_gt hab)
      · have hmem : (π a, π b) ∈ invSet u := mem_invSet_mk.mpr ⟨hgt, hu⟩
        have hmemπ : (π a, π b) ∈ invSet π := h hmem
        have hlt' : b < a := by simpa using (mem_invSet_mk.mp hmemπ).2
        exact absurd hlt' (not_lt.mpr (le_of_lt hab))
    refine ⟨⟨hba, by simpa using hab⟩, ?_⟩
    intro hu'
    exact lt_asymm hu hu'.2
  · rintro ⟨⟨hba, hπ⟩, hnotu⟩
    have hab : a < b := by simpa using hπ
    refine ⟨hab, lt_of_le_of_ne ?_ (u.symm.injective.ne (π.injective.ne (ne_of_lt hab))).symm⟩
    exact not_lt.mp fun hlt ↦ hnotu ⟨hba, hlt⟩

/-- If `u ≤ᵂ π`, then `π⁻¹ * u ≤ᵂ π⁻¹`. -/
public lemma inv_mul_weakLE_inv {u π : Perm (Fin n)} (h : u ≤ᵂ π) :
    π⁻¹ * u ≤ᵂ π⁻¹ := by
  intro ⟨a, b⟩ hab
  have hdiff := (mem_invSet_inv_mul_iff h).mp hab
  rw [mem_invSet_mk]
  have hπ := mem_invSet_mk.mp (Finset.mem_sdiff.mp hdiff).1
  exact ⟨by simpa using hπ.2, by simpa [perm_inv_symm_apply] using hπ.1⟩

/-- The map `u ↦ π⁻¹ * u` reverses weak order inside `lowerInterval π`. -/
public lemma inv_mul_antitone {u₁ u₂ π : Perm (Fin n)}
    (h₁₂ : u₁ ≤ᵂ u₂) (h₂ : u₂ ≤ᵂ π) :
    π⁻¹ * u₂ ≤ᵂ π⁻¹ * u₁ := by
  intro ⟨a, b⟩ hab
  have h₁ : u₁ ≤ᵂ π := weakLE_trans h₁₂ h₂
  rw [mem_invSet_inv_mul_iff h₁]
  have hdiff := (mem_invSet_inv_mul_iff h₂).mp hab
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hdiff).1,
    fun hu₁ ↦ (Finset.mem_sdiff.mp hdiff).2 (h₁₂ hu₁)⟩

/-- Length complementarity along the anti-isomorphism: `ℓ(π⁻¹ * u) = ℓ(π) - ℓ(u)`. -/
public lemma length_inv_mul_of_weakLE {u π : Perm (Fin n)} (h : u ≤ᵂ π) :
    length (π⁻¹ * u) = length π - length u := by
  have hcard : length (π⁻¹ * u) = (invSet π \ invSet u).card := by
    unfold length
    refine Finset.card_bij (fun p _ ↦ (π p.2, π p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      exact (mem_invSet_inv_mul_iff h).mp hab
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (π.injective heq.2) (π.injective heq.1)
    · intro ⟨x, y⟩ hxy
      refine ⟨(π.symm y, π.symm x), ?_, by simp⟩
      rw [mem_invSet_inv_mul_iff h]
      simpa using hxy
  rw [hcard, Finset.card_sdiff_of_subset h, length, length]

/-! ## Conjugation automorphism `u ↦ w₀ * u * w₀` -/

/-- Conjugation by `w₀` preserves weak order. -/
public lemma conj_reversePerm_weakLE_iff {u π : Perm (Fin n)} :
    reversePerm * u * reversePerm ≤ᵂ reversePerm * π * reversePerm ↔ u ≤ᵂ π := by
  constructor
  · intro h ⟨x, y⟩ hxy
    have h1 : (Fin.rev y, Fin.rev x) ∈ invSet (reversePerm * u * reversePerm) := by
      rw [mem_invSet_conj_reversePerm]; simpa using hxy
    have h2 := h h1
    rw [mem_invSet_conj_reversePerm] at h2
    simpa using h2
  · intro h ⟨a, b⟩ hab
    rw [mem_invSet_conj_reversePerm] at hab ⊢
    exact h hab

/-! ## Upper/lower duality `u ↦ u * w₀` -/

/-- Right multiplication by `w₀` reverses weak order: `π ≤ᵂ u ↔ u * w₀ ≤ᵂ π * w₀`. -/
public lemma mul_reversePerm_weakLE_iff {u π : Perm (Fin n)} :
    u * reversePerm ≤ᵂ π * reversePerm ↔ π ≤ᵂ u := by
  constructor
  · intro h ⟨a, b⟩ hab
    by_contra hnot
    have h1 : (a, b) ∈ invSet (u * reversePerm) :=
      mem_invSet_mul_reversePerm.mpr ⟨(mem_invSet_mk.mp hab).1, hnot⟩
    exact (mem_invSet_mul_reversePerm.mp (h h1)).2 hab
  · intro h ⟨a, b⟩ hab
    rcases mem_invSet_mul_reversePerm.mp hab with ⟨hlt, hnotu⟩
    exact mem_invSet_mul_reversePerm.mpr ⟨hlt, fun hπ ↦ hnotu (h hπ)⟩

/-- Length shift along upper/lower duality:
`ℓ(u) - ℓ(π) = ℓ(π * w₀) - ℓ(u * w₀)` for `π ≤ᵂ u`. -/
public lemma length_sub_eq_length_mul_reversePerm_sub {u π : Perm (Fin n)} (h : π ≤ᵂ u) :
    length u - length π = length (π * reversePerm) - length (u * reversePerm) := by
  rw [length_mul_reversePerm, length_mul_reversePerm]
  have h1 : length π ≤ length u := length_mono h
  have h2 : length u ≤ Nat.choose n 2 := length_le_choose_two u
  omega

end WeakBruhat
