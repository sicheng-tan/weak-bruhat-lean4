/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedBatch

/-!
# Comparing adjacent ranks in packed data

Coefficients occupy 23 bits, with the high bit free. For two coefficients
`a,b < 2^22`, the high bit of `a + (2^22 - 1 - b)` is set exactly when
`b < a`. The no-carry lemma checks this comparison independently at every
position. A descent followed by an ascent at distance less than 64 sets
a bit in the intersection below. A separate check handles any table
that fails this sufficient test.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open BitFields

variable {n x y i j b : ℕ}

def Narrow (n x : ℕ) := ∀ i < 2^(n+7), slot bits x i < 2^22

def gtMask (n x y : ℕ) :=
  rep bits (2^22) (n+7) &&& (x + (rep bits (low 22) (n+7) ^^^ y))

def noDips (n x : ℕ) : Bool :=
  let prev := x <<< bits
  let falls := gtMask n prev x
  let rises := gtMask n x prev
  (rep bits falls 6 &&& rises) == 0

lemma xor_low {u : ℕ} (h : u < 2^22) : low 22 ^^^ u = 2^22 - (u+1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, bit_low, Nat.testBit_two_pow_sub_succ h]
  by_cases hk : k < 22
  · cases u.testBit k <;> simp [hk]
  · simp [hk, bit_out h (not_lt.mp hk)]

lemma bit_of_slot (x i : ℕ) :
    x.testBit (bits * i + 22) = (slot bits x i).testBit 22 := by
  rw [bit_slot, decide_eq_true (by decide : 22 < bits), Bool.true_and]

lemma gtMask_spec (hx : Narrow n x) (hy : Narrow n y) (hi : i < 2^(n+7)) :
    (gtMask n x y).testBit (bits * i + 22) = true ↔ slot bits y i < slot bits x i := by
  have hl : low 22 < 2^bits := lt_trans (low_lt _) (by decide)
  have he (k : ℕ) (hk : k < 2^(n+7)) :
      slot bits (rep bits (low 22) (n+7) ^^^ y) k = 2^22 - (slot bits y k + 1) := by
    rw [slot_xor, slot_rep hl hk, xor_low (hy k hk)]
  rw [gtMask, Nat.testBit_and, bit_rep (by decide : 2^22 < 2^bits) hi (by decide : 22 < bits),
    Nat.testBit_two_pow_self, Bool.true_and, bit_of_slot, slot_add, he i hi,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  · have := hx i hi
    have := hy i hi
    omega
  · intro j hj
    have hj' := lt_of_le_of_lt hj hi
    rw [he j hj']
    have := hx j hj'
    unfold bits at *
    omega

lemma shifted_succ (x i : ℕ) : slot bits (x <<< bits) (i+1) = slot bits x i := by
  rw [slot, mul_add, mul_one, add_comm, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
  rfl

lemma shifted_zero (x : ℕ) : slot bits (x <<< bits) 0 = 0 := by
  rw [slot_eq, pow_zero, Nat.div_one, Nat.shiftLeft_eq, Nat.mul_mod_left]

lemma Narrow.shift (h : Narrow n x) : Narrow n (x <<< bits) := by
  intro i hi
  cases i with
  | zero => rw [shifted_zero]; decide
  | succ i => rw [shifted_succ]; exact h i (by omega)

lemma spread_bit (x m : ℕ) (h : x.testBit (bits * i + 22) = true) (hij : i ≤ j)
    (hd : j - i < 2^m) : (rep bits x m).testBit (bits * j + 22) = true := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hd
    have he : i = j := by omega
    rw [rep, ← he, h]
  | succ m ih =>
    rw [rep, dup, Nat.testBit_or, Bool.or_eq_true]
    by_cases hs : j - i < 2^m
    · exact Or.inl (ih hij hs)
    right
    rw [pow_succ] at hd
    have hl : 2^m ≤ j := by omega
    have he : bits * j + 22 - bits * 2^m = bits * (j - 2^m) + 22 := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left bits hl
      omega
    rw [Nat.testBit_shiftLeft, he, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨le_trans (Nat.mul_le_mul_left bits hl) (Nat.le_add_right _ _),
      ih (by omega) (by omega)⟩

lemma noDips_spec (hx : Narrow n x) (h : noDips n x = true)
    (hi : i+1 < 2^(n+7)) (hj : j+1 < 2^(n+7)) (hij : i ≤ j) (hd : j-i < 64)
    (hdown : slot bits x (i+1) < slot bits x i)
    (hup : slot bits x j < slot bits x (j+1)) : False := by
  have hf := (gtMask_spec hx.shift hx hi).mpr (by rwa [shifted_succ])
  have hr := (gtMask_spec hx hx.shift hj).mpr (by rwa [shifted_succ])
  have hg := spread_bit _ 6 hf (j := j+1) (by omega) (by omega)
  simp only [noDips, beq_iff_eq] at h
  have he := congrArg (fun v : ℕ ↦ v.testBit (bits * (j+1) + 22)) h
  simp [hg, hr] at he

end WeakBruhat.SignedInsertion
