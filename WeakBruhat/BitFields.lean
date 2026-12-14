/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.RankWords

/-!
# Arithmetic on consecutive fields of a natural number

To process many independent rank polynomials at once, put each in a
fixed-width binary field. This file proves the projection laws including
the no-carry condition on addition. Only the fields through the requested
index matter, so no hypothesis is needed about unused high bits.
-/

@[expose] public section

namespace WeakBruhat.BitFields

def low (w : ℕ) : ℕ := (1 <<< w) - 1

def slot (w x i : ℕ) : ℕ := (x >>> (w * i)) &&& low w

variable {w x y i j m : ℕ}

lemma low_eq (w : ℕ) : low w = 2 ^ w - 1 := by simp [low, Nat.shiftLeft_eq]

theorem slot_eq (w x i : ℕ) : slot w x i = x / (2 ^ w) ^ i % 2 ^ w := by
  rw [slot, low_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem slot_lt (w x i : ℕ) : slot w x i < 2 ^ w := by
  rw [slot_eq]
  exact Nat.mod_lt _ (by positivity)

@[simp] theorem slot_zero (w i : ℕ) : slot w 0 i = 0 := by simp [slot_eq]

theorem bit_slot (w x i b : ℕ) :
    (slot w x i).testBit b = (decide (b < w) && x.testBit (w * i + b)) := by
  rw [slot, low_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem slot_ext (h : ∀ b < w, x.testBit (w * i + b) = y.testBit (w * i + b)) :
    slot w x i = slot w y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · simp only [bit_slot, h b hb]
  · simp [bit_slot, hb]

theorem slot_slot (hj : j < m) :
    slot w (slot (w * m) x i) j = slot w x (m * i + j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · have hl : w * j + b < w * m := by
      calc
        _ < w * (j + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hj
    simp only [bit_slot, hl, hb, decide_true, Bool.true_and, mul_add, mul_assoc, add_assoc]
  · simp [bit_slot, hb]

theorem slot_and (w x y i : ℕ) :
    slot w (x &&& y) i = slot w x i &&& slot w y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w <;> simp [bit_slot, hb]

theorem slot_xor (w x y i : ℕ) :
    slot w (x ^^^ y) i = slot w x i ^^^ slot w y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w <;> simp [bit_slot, hb]

theorem slot_add (h : ∀ j ≤ i, slot w x j + slot w y j < 2 ^ w) :
    slot w (x + y) i = slot w x i + slot w y i := by
  simp only [slot_eq] at h ⊢
  have div (k : ℕ) (hk : k ≤ i) :
      (x + y) / (2 ^ w) ^ k = x / (2 ^ w) ^ k + y / (2 ^ w) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by positivity),
        ite_eq_right (not_le.mpr (h k (by omega))), Nat.add_zero, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul]
  rw [div i le_rfl, Nat.add_mod, Nat.mod_eq_of_lt (h i le_rfl)]

theorem slot_mul (a : ℕ) (h : ∀ j ≤ i, a * slot w x j < 2 ^ w) :
    slot w (a * x) i = a * slot w x i := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_mul] at h ⊢
    have he (j : ℕ) (hj : j ≤ i) : slot w (a * x) j = a * slot w x j :=
      ih fun k hk ↦ lt_of_le_of_lt (Nat.le_add_right _ _) (h k (hk.trans hj))
    rw [slot_add, he i le_rfl]
    intro j hj
    rw [he j hj]
    exact h j hj

theorem slot_shift (s : ℕ) (h : ∀ j ≤ i, (slot w x j <<< s) < 2 ^ w) :
    slot w (x <<< s) i = slot w x i <<< s := by
  simp only [Nat.shiftLeft_eq, mul_comm _ (2 ^ s)] at h ⊢
  exact slot_mul _ h

theorem slot_sum (xs : List ℕ) (h : ∀ j ≤ i, (xs.map (fun x ↦ slot w x j)).sum < 2 ^ w) :
    slot w xs.sum i = (xs.map (fun x ↦ slot w x i)).sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons] at h ⊢
    have he (j : ℕ) (hj : j ≤ i) :
        slot w xs.sum j = (xs.map (fun y ↦ slot w y j)).sum :=
      ih fun k hk ↦ lt_of_le_of_lt (Nat.le_add_left _ _) (h k (hk.trans hj))
    rw [slot_add, he i le_rfl]
    intro j hj
    rw [he j hj]
    exact h j hj

end WeakBruhat.BitFields
