/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Inserting the largest absolute value in a signed word

The contribution to the length from inserting the positive letter at
zero-based position `k` is `n-k`. Inserting the negative letter contributes
`n+1+k`. The other roots keep their relative order.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open Equiv

variable {n : ℕ}

def absolute (k : Fin (n + 1)) (v : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := Fin.insertNth (α := fun _ ↦ Fin (n + 1)) k (Fin.last n) fun i ↦ (v i).castSucc
  invFun := Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) k fun i ↦ k.succAbove (v.symm i)
  left_inv := by
    intro x
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) x <;> simp
  right_inv := by
    intro x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp

/-- Insert a new largest absolute entry with the specified sign. -/
def insert (k : Fin (n + 1)) (s : Bool) (u : PermB n) : PermB (n + 1) where
  absPerm := absolute k u.absPerm
  isNeg := Fin.insertNth (α := fun _ ↦ Bool) k s u.isNeg

@[simp] theorem abs_at (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    (insert k s u).absPerm k = Fin.last n := by
  change (Fin.insertNth (α := fun _ ↦ Fin (n + 1)) k (Fin.last n)
    (fun i ↦ (u.absPerm i).castSucc)) k = _
  rw [Fin.insertNth_apply_same]

@[simp] theorem abs_away (k : Fin (n + 1)) (s : Bool) (u : PermB n) (i : Fin n) :
    (insert k s u).absPerm (k.succAbove i) = (u.absPerm i).castSucc := by
  change (Fin.insertNth (α := fun _ ↦ Fin (n + 1)) k (Fin.last n)
    (fun j ↦ (u.absPerm j).castSucc)) (k.succAbove i) = _
  rw [Fin.insertNth_apply_succAbove]

@[simp] theorem neg_at (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    (insert k s u).isNeg k = s :=
  Fin.insertNth_apply_same (α := fun _ ↦ Bool) k s _

@[simp] theorem neg_away (k : Fin (n + 1)) (s : Bool) (u : PermB n) (i : Fin n) :
    (insert k s u).isNeg (k.succAbove i) = u.isNeg i :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) k s _ i

@[simp] theorem entry_at (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    (insert k s u).entry k = if s then -((n : ℤ) + 1) else n + 1 := by
  simp [PermB.entry]

@[simp] theorem entry_away (k : Fin (n + 1)) (s : Bool) (u : PermB n) (i : Fin n) :
    (insert k s u).entry (k.succAbove i) = u.entry i := by
  simp [PermB.entry]

theorem entry_bounds (u : PermB n) (i : Fin n) :
    -(n : ℤ) ≤ u.entry i ∧ u.entry i ≤ n := by
  unfold PermB.entry
  split <;> omega

lemma insert_injective (n : ℕ) :
    Function.Injective (fun p : Fin (n + 1) × Bool × PermB n ↦ insert p.1 p.2.1 p.2.2) := by
  rintro ⟨i,s,u⟩ ⟨j,t,v⟩ (h : insert i s u = insert j t v)
  have hij : i = j := by
    apply (insert i s u).absPerm.injective
    rw [abs_at, h, abs_at]
  subst j
  have hst : s = t := by rw [← neg_at i s u, h, neg_at]
  subst t
  have huv : u = v := by
    apply PermB.ext
    · apply Equiv.ext
      intro a
      apply Fin.castSucc_injective n
      rw [← abs_away i s u, h, abs_away]
    · funext a
      rw [← neg_away i s u, h, neg_away]
  rw [huv]

/-- All choices of the slot, sign, and shorter word parameterize the group exactly. -/
noncomputable def equiv (n : ℕ) : Fin (n + 1) × Bool × PermB n ≃ PermB (n + 1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨insert_injective n, by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, PermB.card_permB,
        Nat.factorial_succ, pow_succ]
      ring⟩)

@[simp] theorem equiv_apply (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    equiv n (k, s, u) = insert k s u := rfl

private def pair (u : PermB n) (i j : Fin n) : ℕ :=
  (if i < j ∧ u.entry j < u.entry i then 1 else 0) +
  (if i < j ∧ u.entry i + u.entry j < 0 then 1 else 0)

private lemma length_eq (u : PermB n) :
    lengthB u⁻¹ = (∑ i, if u.isNeg i then 1 else 0) + ∑ i, ∑ j, pair u i j := by
  simp only [lengthB, shortInvSetB, sumInvSetB, diffInvSetB, inv_inv, PermB.entry_lt_zero_iff,
    Finset.card_filter, Fintype.sum_prod_type, pair, Finset.sum_add_distrib, Nat.add_assoc]

private lemma pair_away (k : Fin (n + 1)) (s : Bool) (u : PermB n) (i j : Fin n) :
    pair (insert k s u) (k.succAbove i) (k.succAbove j) = pair u i j := by
  simp [pair, Fin.succAbove_lt_succAbove_iff]

private lemma old_row (k : Fin (n + 1)) (s : Bool) (u : PermB n) (i : Fin n) :
    ∑ j, pair (insert k s u) (k.succAbove i) j =
      pair (insert k s u) (k.succAbove i) k + ∑ j, pair u i j := by
  rw [Fin.sum_univ_succAbove _ k]
  simp only [pair_away]

private lemma new_row (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    ∑ j, pair (insert k s u) k j = n - k.val := by
  have hj (j : Fin (n + 1)) : pair (insert k s u) k j = if k < j then 1 else 0 := by
    rcases eq_or_ne j k with rfl | h
    · simp [pair]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
    have := entry_bounds u i
    simp only [pair, entry_at, entry_away]
    split_ifs <;> omega
  simp only [hj]
  rw [← Finset.card_filter]
  have hset : Finset.univ.filter (fun j ↦ k < j) = Finset.Ioi k := by ext; simp
  rw [hset, Fin.card_Ioi, Nat.add_sub_cancel]

private lemma new_column (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    ∑ i, pair (insert k s u) (k.succAbove i) k = if s then 2 * k.val else 0 := by
  have hi (j : Fin (n + 1)) :
      pair (insert k s u) j k = if s then 2 * (if j < k then 1 else 0) else 0 := by
    rcases eq_or_ne j k with rfl | h
    · simp [pair]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
    have := entry_bounds u i
    simp only [pair, entry_at, entry_away]
    split_ifs <;> omega
  have h : (∑ i, pair (insert k s u) i k) = if s then 2 * k.val else 0 := by
    simp only [hi, Finset.sum_ite_irrel, ← Finset.mul_sum, Finset.sum_const_zero]
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter (fun i ↦ i < k) = Finset.Iio k := by ext; simp
    rw [hset, Fin.card_Iio]
  rw [Fin.sum_univ_succAbove _ k, show pair (insert k s u) k k = 0 by simp [pair], zero_add] at h
  exact h

/-- Exact length change under insertion, independent of the smaller word. -/
public theorem length_insert (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    lengthB (insert k s u)⁻¹ = lengthB u⁻¹ + if s then n + 1 + k.val else n - k.val := by
  rw [length_eq, length_eq, Fin.sum_univ_succAbove (fun i ↦ if (insert k s u).isNeg i then 1 else 0) k,
    Fin.sum_univ_succAbove (fun i ↦ ∑ j, pair (insert k s u) i j) k]
  simp only [neg_at, neg_away, new_row, old_row, Finset.sum_add_distrib, new_column]
  split <;> omega

end WeakBruhat.SignedInsertion
