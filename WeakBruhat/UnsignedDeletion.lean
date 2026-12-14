/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedBatchCheck

/-!
# An unsigned deletion recurrence

A nonnegative upper word precludes negative entries in the lower word.
Thus the signed deletion recurrence specializes to the usual recurrence
at right-to-left maxima. Upper entries need not be consecutive.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion

open Equiv Polynomial FlagMajor SignedInsertion RankColumns

variable {n : ℕ} {a b : Fin n → ℕ}

def castWord (a : Fin n → ℕ) (i : Fin n) : ℤ := a i

def Record (a : Fin n → ℕ) (k : Fin n) : Prop := ∀ j, k < j → a j < a k

instance (a : Fin n → ℕ) (k : Fin n) : Decidable (Record a k) := by
  unfold Record
  infer_instance

lemma cast_distinct (ha : Function.Injective a) : Distinct (castWord a) := by
  intro i j h
  apply ha
  simpa only [castWord, Int.natAbs_natCast] using h

lemma cast_shape (h : ∀ i j, a i < a j ↔ b i < b j) : SameShape (castWord a) (castWord b) := by
  constructor
  · intro i
    dsimp only [castWord]
    omega
  · intro i j
    simpa only [castWord, Int.natAbs_natCast] using h i j

theorem canonical (ha : Function.Injective a) :
    ∃ p : Perm (Fin n), ∀ i j, a i < a j ↔ (p i).val < (p j).val := by
  obtain ⟨u, hu⟩ := (cast_distinct ha).standardize
  have habs (i : Fin n) : (u.entry i).natAbs = (u.absPerm i).val + 1 := by
    unfold PermB.entry
    split <;> omega
  refine ⟨u.absPerm, fun i j ↦ ?_⟩
  simpa only [castWord, Int.natAbs_natCast, habs, Nat.add_lt_add_iff_right] using hu.2 i j

lemma cast_perm (p : Perm (Fin n)) :
    bounded (castWord (fun i ↦ (p i).val)) = rankGenLower p⁻¹ := by
  have h : SameShape (castWord (fun i ↦ (p i).val)) (PermB.ofPerm p).entry := by
    constructor
    · intro i
      rw [PermB.entry_ofPerm]
      dsimp only [castWord]
      omega
    · intro i j
      rw [PermB.entry_ofPerm, PermB.entry_ofPerm]
      dsimp only [castWord]
      omega
  rw [h.bounded_eq, ← rankGenLowerB_ofPerm, ← bounded_rankGenLowerB, PermB.inv_ofPerm, inv_inv]

noncomputable def value (a : Fin n → ℕ) : ℕ :=
  ((bounded (castWord a)).eval (2^bits)).toNat

theorem value_eq (h : ∀ i j, a i < a j ↔ b i < b j) : value a = value b := by
  rw [value, value, (cast_shape h).bounded_eq]

lemma value_cast (a : Fin n → ℕ) : (value a : ℤ) = (bounded (castWord a)).eval (2^bits) := by
  classical
  apply Int.toNat_of_nonneg
  rw [bounded, eval_finsetSum]
  apply Finset.sum_nonneg
  intro u _
  split
  · rw [eval_pow, eval_X]
    positivity
  · rw [eval_zero]

theorem value_perm (p : Perm (Fin n)) :
    (value (fun i ↦ (p i).val) : ℤ) = (rankGenLower p⁻¹).eval (2^bits) := by
  rw [value_cast, cast_perm]

theorem value_witness (ha : Function.Injective a) :
    ∃ p : Perm (Fin n), (value a : ℤ) = (rankGenLower p).eval (2^bits) := by
  obtain ⟨p, hp⟩ := canonical ha
  exact ⟨p⁻¹, (congrArg Nat.cast (value_eq hp)).trans (value_perm p)⟩

noncomputable def addTerm (a : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℕ :=
  if Record a k then value (a ∘ k.succAbove) <<< (bits * (n-k.val)) else 0

lemma active_pos (a : Fin (n+1) → ℕ) (k : Fin (n+1)) :
    Active (castWord a) k false ↔ Record a k := by
  simp [Active, castWord, Record]

lemma not_active_neg (a : Fin (n+1) → ℕ) (k : Fin (n+1)) :
    ¬ Active (castWord a) k true := by
  intro h
  have hf := h.2.2 k rfl
  unfold castWord at hf
  omega

/-- Insert the positive maximum at a right-to-left maximum of the bound. -/
theorem value_succ (a : Fin (n+1) → ℕ) : value a = ∑ i, addTerm a i := by
  classical
  apply Int.ofNat_inj.mp
  rw [value_cast, bounded_succ, eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  by_cases h : Record a k
  · simp only [not_active_neg, active_pos, h, addTerm, Bool.false_eq_true,
      ↓reduceIte, zero_add, eval_mul, eval_pow, eval_X, shift_cast, value_cast]
    rfl
  · simp [not_active_neg, active_pos, h, addTerm]

end WeakBruhat.MinimumInsertion
