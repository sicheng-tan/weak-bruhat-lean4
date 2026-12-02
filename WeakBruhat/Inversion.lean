/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Inversion sets and length on `S_n`

Value-recorded inversions:
`Inv(π) = {(a, b) | a < b and π⁻¹(b) < π⁻¹(a)}`, `ℓ(π) = |Inv(π)|`.

This module also defines the longest element `reversePerm` (`w₀ : i ↦ n - 1 - i`)
and establishes basic structural properties of `invSet` and `length`, including
extensionality (`invSet u = invSet v → u = v`), invariance under inversion and
conjugation by `w₀`, and the complement formula `invSet (π * w₀)`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv

variable {n : ℕ}

/-- Value-recorded inversion set of a permutation `π : Perm (Fin n)`:
pairs `(a, b)` with `a < b` such that `b` appears before `a` in the one-line notation of `π`. -/
public noncomputable def invSet (π : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦
    decide (p.1.val < p.2.val ∧ (π.symm p.1).val > (π.symm p.2).val)

/-- Coxeter / inversion length `ℓ(π)`. -/
public noncomputable def length (π : Perm (Fin n)) : ℕ := (invSet π).card

/-- Longest element `w₀` in `S_n`, sending `i ↦ n - 1 - i`. -/
public def reversePerm : Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

@[simp] public lemma reversePerm_apply (i : Fin n) :
    (reversePerm : Perm (Fin n)) i = Fin.rev i := rfl

@[simp] public lemma reversePerm_symm :
    (reversePerm : Perm (Fin n)).symm = reversePerm := rfl

@[simp] public lemma reversePerm_inv :
    (reversePerm : Perm (Fin n))⁻¹ = reversePerm := rfl

@[simp] public lemma reversePerm_mul_self :
    (reversePerm : Perm (Fin n)) * reversePerm = 1 := by
  ext i
  simp [Perm.mul_apply]

@[simp] public lemma perm_mul_symm_apply (σ τ : Perm (Fin n)) (x : Fin n) :
    (σ * τ).symm x = τ.symm (σ.symm x) := rfl

@[simp] public lemma perm_inv_symm_apply (π : Perm (Fin n)) (x : Fin n) :
    (π⁻¹).symm x = π x := rfl

public lemma mem_invSet {π : Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invSet π ↔ p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 := by
  simp [invSet, gt_iff_lt]

public lemma mem_invSet_mk {π : Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ invSet π ↔ a < b ∧ π.symm b < π.symm a :=
  mem_invSet

/-- Identity has empty inversion set. -/
public lemma invSet_one : invSet (1 : Perm (Fin n)) = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_invSet_mk, Finset.notMem_empty, iff_false, not_and]
  intro hab
  change ¬ b < a
  exact not_lt.mpr (le_of_lt hab)

@[simp] public lemma length_one : length (1 : Perm (Fin n)) = 0 := by
  simp [length, invSet_one]

/-- Inversion set of `w₀` is the set of all strictly increasing pairs `(a, b)`. -/
public lemma invSet_reversePerm :
    invSet (reversePerm : Perm (Fin n)) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
  ext ⟨a, b⟩
  simp only [mem_invSet_mk, reversePerm_symm, reversePerm_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, and_iff_left_iff_imp]
  exact Fin.rev_lt_rev.mpr

/-- Number of strictly increasing pairs in `Fin n` equals `n.choose 2`. -/
private lemma card_lt_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let emb1 : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun _ _ h ↦ by
        ext <;> simp_all [Fin.castSucc_inj]⟩
    let emb2 : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun i ↦ (i.castSucc, Fin.last m), fun _ _ h ↦ by
        simpa [Fin.castSucc_inj] using congrArg Prod.fst h⟩
    have hsplit :
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2) =
          ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).map emb1) ∪
          (Finset.univ.map emb2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hab
        induction b using Fin.lastCases with
        | last =>
          refine Or.inr ⟨a.castPred (ne_of_lt hab),
            Prod.ext (Fin.castSucc_castPred a (ne_of_lt hab)) rfl⟩
        | cast b' =>
          have ha : a ≠ Fin.last m := ne_of_lt (lt_trans hab b'.castSucc_lt_last)
          refine Or.inl ⟨(a.castPred ha, b'), ?_, Prod.ext (Fin.castSucc_castPred a ha) rfl⟩
          rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
          exact hab
      · rintro (⟨⟨a', b'⟩, hab', h⟩ | ⟨a', h⟩)
        · have ha : a'.castSucc = a := congrArg Prod.fst h
          have hb : b'.castSucc = b := congrArg Prod.snd h
          rw [← ha, ← hb]
          exact Fin.castSucc_lt_castSucc_iff.mpr hab'
        · have ha : a'.castSucc = a := congrArg Prod.fst h
          have hb : Fin.last m = b := congrArg Prod.snd h
          rw [← ha, ← hb]
          exact a'.castSucc_lt_last
    have hdisj : Disjoint
        ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).map emb1)
        (Finset.univ.map emb2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨⟨_, b'⟩, -, rfl⟩
      rcases hp2 with ⟨_, h⟩
      exact Fin.castSucc_ne_last b' (congrArg Prod.snd h).symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ih,
      Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Length of the longest element `w₀` is `n.choose 2`. -/
public lemma length_reversePerm :
    length (reversePerm : Perm (Fin n)) = Nat.choose n 2 := by
  rw [length, invSet_reversePerm, card_lt_pairs]

/-- A permutation is uniquely determined by its inversion set. -/
public lemma invSet_inj {u v : Perm (Fin n)} (h : invSet u = invSet v) : u = v := by
  have hsymm : u.symm = v.symm := by
    ext a
    have hcard (π : Perm (Fin n)) :
        (Finset.univ.filter fun b : Fin n ↦ π.symm b < π.symm a).card = (π.symm a).val := by
      rw [← Finset.card_range (π.symm a).val]
      refine Finset.card_bij (fun b _ ↦ (π.symm b).val) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_range.mpr hb
      · intro b₁ _ b₂ _ heq
        exact π.symm.injective (Fin.ext heq)
      · intro k hk
        rw [Finset.mem_range] at hk
        let j : Fin n := ⟨k, lt_trans hk (π.symm a).isLt⟩
        refine ⟨π j, ?_, by simp [j]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hk
    have hset :
        (Finset.univ.filter fun b : Fin n ↦ u.symm b < u.symm a) =
          (Finset.univ.filter fun b : Fin n ↦ v.symm b < v.symm a) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hmem : (a, b) ∈ invSet u ↔ (a, b) ∈ invSet v := by rw [h]
        simp only [mem_invSet_mk, hab, true_and] at hmem
        exact hmem
      · simp
      · have hmem : (b, a) ∈ invSet u ↔ (b, a) ∈ invSet v := by rw [h]
        simp only [mem_invSet_mk, hba, true_and] at hmem
        have hne : b ≠ a := ne_of_lt hba
        have hu : u.symm b < u.symm a ↔ ¬ u.symm a < u.symm b :=
          ⟨fun h1 h2 ↦ lt_asymm h1 h2,
            fun h1 ↦ lt_of_le_of_ne (not_lt.mp h1) (u.symm.injective.ne hne)⟩
        have hv : v.symm b < v.symm a ↔ ¬ v.symm a < v.symm b :=
          ⟨fun h1 h2 ↦ lt_asymm h1 h2,
            fun h1 ↦ lt_of_le_of_ne (not_lt.mp h1) (v.symm.injective.ne hne)⟩
        rw [hu, hv, hmem]
    have hval := congrArg Finset.card hset
    rw [hcard u, hcard v] at hval
    exact hval
  exact Equiv.symm_bijective.injective hsymm

/-- Inversion length is invariant under taking the group inverse: `ℓ(π⁻¹) = ℓ(π)`. -/
public lemma length_inv (π : Perm (Fin n)) : length π⁻¹ = length π := by
  unfold length
  refine Finset.card_bij (fun p _ ↦ (π p.2, π p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rw [mem_invSet_mk] at hp ⊢
    simpa using ⟨hp.2, hp.1⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (π.injective heq.2) (π.injective heq.1)
  · intro ⟨x, y⟩ hxy
    rw [mem_invSet_mk] at hxy
    refine ⟨(π.symm y, π.symm x), ?_, by simp⟩
    rw [mem_invSet_mk]
    simpa using ⟨hxy.2, hxy.1⟩

/-- Conjugating by `w₀` reverses pairs in the inversion set. -/
public lemma mem_invSet_conj_reversePerm {π : Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ invSet (reversePerm * π * reversePerm) ↔
      (Fin.rev b, Fin.rev a) ∈ invSet π := by
  simp only [mem_invSet_mk, perm_mul_symm_apply, reversePerm_symm, reversePerm_apply]
  rw [Fin.rev_lt_rev, Fin.rev_lt_rev]

/-- Conjugation by `w₀` preserves length. -/
public lemma length_conj_reversePerm (π : Perm (Fin n)) :
    length (reversePerm * π * reversePerm) = length π := by
  unfold length
  refine Finset.card_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    exact mem_invSet_conj_reversePerm.mp hp
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Fin.rev_injective heq.2) (Fin.rev_injective heq.1)
  · intro ⟨x, y⟩ hxy
    refine ⟨(Fin.rev y, Fin.rev x), ?_, by simp⟩
    rw [mem_invSet_conj_reversePerm]
    simpa using hxy

/-- Right multiplication by `w₀` complements the inversion set inside all increasing pairs. -/
public lemma mem_invSet_mul_reversePerm {π : Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ invSet (π * reversePerm) ↔ a < b ∧ (a, b) ∉ invSet π := by
  simp only [mem_invSet_mk, perm_mul_symm_apply, reversePerm_symm, reversePerm_apply,
    Fin.rev_lt_rev]
  constructor
  · rintro ⟨hab, hlt⟩
    exact ⟨hab, fun h ↦ lt_asymm hlt h.2⟩
  · rintro ⟨hab, hnot⟩
    refine ⟨hab, lt_of_le_of_ne ?_ (π.symm.injective.ne (ne_of_lt hab))⟩
    exact not_lt.mp fun h ↦ hnot ⟨hab, h⟩

/-- Right multiplication by `w₀` reverses length: `ℓ(π * w₀) = n.choose 2 - ℓ(π)`. -/
public lemma length_mul_reversePerm (π : Perm (Fin n)) :
    length (π * reversePerm) = Nat.choose n 2 - length π := by
  have hsub : invSet π ⊆ invSet (reversePerm : Perm (Fin n)) := by
    intro p hp
    rw [invSet_reversePerm, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_invSet.mp hp).1⟩
  have hdiff : invSet (π * reversePerm) = invSet (reversePerm : Perm (Fin n)) \ invSet π := by
    ext ⟨a, b⟩
    rw [mem_invSet_mul_reversePerm, Finset.mem_sdiff, invSet_reversePerm, Finset.mem_filter]
    simp
  rw [length, hdiff, Finset.card_sdiff_of_subset hsub, ← length, length_reversePerm, ← length]

/-- Every permutation satisfies `ℓ(π) ≤ n.choose 2`. -/
public lemma length_le_choose_two (π : Perm (Fin n)) : length π ≤ Nat.choose n 2 := by
  rw [← length_reversePerm]
  apply Finset.card_le_card
  intro p hp
  rw [invSet_reversePerm, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (mem_invSet.mp hp).1⟩

end WeakBruhat
