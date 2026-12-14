/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.UnsignedDeletion

/-!
# Varying the position of the minimum in the upper word

All positions of the new minimum can share one recurrence. Deleting
a different letter merges its two neighboring gaps. Deleting the
minimum itself is admissible only when it is the last letter.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion

open Equiv SignedInsertion RankColumns

variable {n : ℕ} {a b : Fin n → ℕ}

def put (a : Fin n → ℕ) (k : Fin (n+1)) : Fin (n+1) → ℕ :=
  Fin.insertNth (α := fun _ ↦ ℕ) k 0 (fun i ↦ a i + 1)

@[simp] lemma put_same (a : Fin n → ℕ) (k : Fin (n+1)) : put a k k = 0 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k 0 _

@[simp] lemma put_away (a : Fin n → ℕ) (k : Fin (n+1)) (j : Fin n) :
    put a k (k.succAbove j) = a j + 1 :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k 0 _ j

theorem put_injective (ha : Function.Injective a) (k : Fin (n+1)) :
    Function.Injective (put a k) := by
  intro i j h
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨p, hi⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨q, hj⟩ <;> subst i <;> subst j
  · rfl
  · simp at h
  · simp at h
  · rw [put_away, put_away, Nat.add_right_cancel_iff] at h
    exact congrArg _ (ha h)

lemma put_rel (hab : ∀ i j, a i < a j ↔ b i < b j) (k : Fin (n+1)) :
    ∀ i j, put a k i < put a k j ↔ put b k i < put b k j := by
  intro i j
  rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨p, hi⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove k j with hj | ⟨q, hj⟩ <;> subst i <;> subst j <;> simp [hab]

/-- Every possible upper permutation occurs among the proposed rows. -/
theorem exists_put (p : Perm (Fin (n+1))) :
    ∃ (a : Fin n → ℕ) (k : Fin (n+1)), Function.Injective a ∧
      (fun i ↦ (p i).val) = put a k := by
  let k := p.symm 0
  let a := fun j ↦ (p (k.succAbove j)).val - 1
  have hp (j : Fin n) : (p (k.succAbove j)).val ≠ 0 := by
    intro h
    have he : p (k.succAbove j) = 0 := Fin.ext h
    apply Fin.succAbove_ne k j
    exact p.injective (he.trans (p.apply_symm_apply 0).symm)
  refine ⟨a, k, ?_, ?_⟩
  · intro i j he
    apply Fin.succAbove_right_injective (p := k)
    apply p.injective
    apply Fin.ext
    have := hp i
    have := hp j
    unfold a at he
    omega
  · funext i
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · simp [k]
    · rw [put_away]
      have := hp j
      unfold a
      omega

lemma record_self (a : Fin n → ℕ) (k : Fin (n+1)) :
    Record (put a k) k ↔ k = Fin.last n := by
  constructor
  · intro h
    apply le_antisymm (Fin.le_last k)
    by_contra! hlt
    have := h _ hlt
    simp at this
  · rintro rfl j hj
    exact absurd hj (not_lt.mpr (Fin.le_last _))

lemma record_away (a : Fin n → ℕ) (k : Fin (n+1)) (j : Fin n) :
    Record (put a k) (k.succAbove j) ↔ Record a j := by
  constructor
  · intro h i hi
    simpa using h _ (Fin.succAbove_lt_succAbove_iff.mpr hi)
  · intro h i hi
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨l, rfl⟩
    · simp
    · simpa using h l (Fin.succAbove_lt_succAbove_iff.mp hi)

lemma erase_away (a : Fin (n+1) → ℕ) (k : Fin (n+2)) (j : Fin (n+1)) :
    put a k ∘ (k.succAbove j).succAbove = put (a ∘ j.succAbove) (j.predAbove k) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove (j.predAbove k) i with rfl | ⟨l, rfl⟩
  · rw [Function.comp_apply, Fin.succAbove_succAbove_predAbove, put_same, put_same]
  · rw [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove, put_away, put_away]
    rfl

noncomputable def across (a : Fin (n+1) → ℕ) (k : Fin (n+2)) (j : Fin (n+1)) : ℕ :=
  if Record a j then value (put (a ∘ j.succAbove) (j.predAbove k)) <<<
    (bits * (n+1-(k.succAbove j).val)) else 0

noncomputable def row (a : Fin (n+1) → ℕ) (k : Fin (n+2)) := ∑ j, across a k j

lemma value_put (a : Fin (n+1) → ℕ) (k : Fin (n+2)) :
    value (put a k) = (if k = Fin.last (n+1) then value a else 0) + row a k := by
  rw [value_succ, Fin.sum_univ_succAbove _ k]
  congr 1
  · have he : value (put a k ∘ k.succAbove) = value a := by
      apply value_eq
      intro i j
      simp
    rw [addTerm, he]
    by_cases h : k = Fin.last (n+1)
    · subst k
      simp [record_self]
    · simp [record_self, h]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [addTerm, across, record_away, erase_away]

lemma first (a : Fin n → ℕ) : value (put a 0) = value a := by
  induction n with
  | zero =>
    rw [value_succ, Fin.sum_univ_one, addTerm]
    have hh : Record (put a 0) 0 := (record_self _ _).mpr rfl
    rw [ite_eq_left hh, show put a 0 ∘ Fin.succAbove 0 = a from funext (fun i ↦ Fin.elim0 i)]
    simp
  | succ n ih =>
    have h0 : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    rw [value_put, ite_eq_right h0, zero_add, row, value_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [across, addTerm, ih]

lemma row_zero (a : Fin (n+1) → ℕ) : row a 0 = value a := by
  have h0 : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
  have h := value_put a 0
  rwa [ite_eq_right h0, zero_add, first, eq_comm] at h

end WeakBruhat.MinimumInsertion
