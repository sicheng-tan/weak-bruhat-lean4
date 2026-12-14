/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumInsertion

/-!
# A batch of upper words differing only in the position of their minimum

If a record at position `j` is removed, the two adjacent gaps merge.
Duplicating field `j` supplies both possibilities with different length
shifts. Only the last field has a contribution from the minimum itself.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion

open Equiv Polynomial FlagMajor SignedInsertion BitFields RankColumns

variable {n : ℕ} {tab : ℕ → ℕ}

def Small (n : ℕ) := ∀ p : Perm (Fin n), (rankGenLower p).natDegree ≤ 63 ∧
  ∀ k, (rankGenLower p).coeff k < (2:ℤ)^22

lemma small_of_le_nine (hn : n ≤ 9) : Small n := by
  intro p
  constructor
  · rw [natDegree_rankGenLower]
    exact (length_le_choose_two p).trans
      (le_trans (Nat.choose_le_choose _ hn) (by decide : Nat.choose 9 2 ≤ 63))
  · intro k
    rw [coeff_rankGenLower]
    have h := Finset.card_le_univ ((lowerInterval p).filter (fun u ↦ length u = k))
    rw [Fintype.card_perm, Fintype.card_fin] at h
    exact_mod_cast lt_of_le_of_lt (h.trans (Nat.factorial_le hn))
      (by decide : Nat.factorial 9 < 2^22)

lemma Small.bound (hs : Small n) (p : Perm (Fin n)) (k : ℕ) :
    (rankGenLower p).coeff k < (radix : ℤ) :=
  lt_trans ((hs p).2 k) (by decide)

lemma value_lt (hs : Small n) {a : Fin n → ℕ} (ha : Function.Injective a) :
    value a < 2^lane := by
  obtain ⟨p, he⟩ := value_witness ha
  have hd := degree_digits (rankGenLower_ne_zero p)
    (coeff_digit (nonnegPoly_rankGenLower p) (hs.bound p) he)
  have hl := (hs p).1
  apply lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  unfold lane bits at *
  omega

def cap (m x : ℕ) := x &&& low (lane*m)

def skip (j x : ℕ) := (x >>> (lane*j)) <<< (lane*(j+1))

lemma slot_cap (m x k : ℕ) :
    slot lane (cap m x) k = if k < m then slot lane x k else 0 := by
  rw [cap, slot_and]
  split
  · rw [slot_low ‹k < m›, and_low]
  · have hh : slot lane (low (lane*m)) k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      have ht := Nat.mul_le_mul_left lane (not_lt.mp ‹¬k < m›)
      simp [bit_slot, bit_low, show ¬lane*k+b < lane*m by omega]
    rw [hh, Nat.and_zero]

lemma slot_skip (j x k : ℕ) :
    slot lane (skip j x) k = if j < k then slot lane x (k-1) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < lane
  · by_cases hj : j < k
    · have h : lane*k + b ≥ lane*(j+1) := by unfold lane bits at *; omega
      have e : lane*j + (lane*k + b - lane*(j+1)) = lane*(k-1)+b := by
        unfold lane bits at *
        omega
      simp only [skip, bit_slot, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hj, h,
        e, ↓reduceIte, decide_true, Bool.true_and]
    · have h : ¬lane*k + b ≥ lane*(j+1) := by unfold lane bits at *; omega
      simp [skip, bit_slot, Nat.testBit_shiftLeft, hj, h]
  · split <;> simp [bit_slot, hb]

variable {a : Fin (n+1) → ℕ}

lemma row_lt (hs : Small (n+2)) (ha : Function.Injective a) (k : Fin (n+2)) :
    row a k < 2^lane := by
  have h := value_lt hs (put_injective ha k)
  rw [value_put] at h
  exact lt_of_le_of_lt (Nat.le_add_left _ _) h

lemma slot_final (x : ℕ) (hx : x < 2^lane) (k : Fin (n+1)) :
    slot lane (x <<< (lane*n)) k.val = if k = Fin.last n then x else 0 := by
  split
  · subst k
    rw [Fin.val_last, slot, Nat.shiftLeft_shiftRight, low_eq,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  · apply Nat.eq_of_testBit_eq
    intro b
    have hn := Fin.val_last n
    by_cases hb : b < lane
    · have h : ¬lane*k.val+b ≥ lane*n := by unfold lane bits at *; omega
      simp [bit_slot, Nat.testBit_shiftLeft, h]
    · simp [bit_slot, hb]

end WeakBruhat.MinimumInsertion
