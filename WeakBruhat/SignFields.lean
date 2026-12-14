/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.BitFields

/-!
# Inserting a binary index in a packed table

The fields are indexed by sign vectors, least significant bit first.
Inserting a position at index `i` duplicates each block of `2^i` fields.
Masks select the fields with a specified sign at that position.
-/

@[expose] public section

namespace WeakBruhat.BitFields

variable {w x b i j k m n s : ℕ}

lemma low_lt (w : ℕ) : low w < 2 ^ w := by
  rw [low_eq]
  exact Nat.sub_lt (by positivity) Nat.one_pos

lemma bit_low (w b : ℕ) : (low w).testBit b = decide (b < w) := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]

lemma slot_low (h : i < m) : slot w (low (w * m)) i = low w := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · have ht : w * i + b < w * m := by
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left w h)
      rw [Nat.succ_eq_add_one, mul_add, mul_one]
      omega
    simp [bit_slot, bit_low, hb, ht]
  · simp [bit_slot, bit_low, hb]

def dup (w x : ℕ) := x ||| (x <<< w)

def rep (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => dup (w * 2^n) (rep w x n)

def blow (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, v => dup w (v &&& low w) ||| ((blow w m (v >>> w)) <<< (2*w))

lemma bit_out (hx : x < 2 ^ w) (hb : w ≤ b) : x.testBit b = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hb))

lemma dup_lt (hx : x < 2 ^ w) : dup w x < 2 ^ (2 * w) := by
  rw [dup, two_mul]
  apply Nat.or_lt_two_pow (n := w + w) <;> rw [pow_add]
  · exact lt_of_lt_of_le hx (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right hx (by positivity)

lemma bit_dup_lo (x : ℕ) (hb : b < w) : (dup w x).testBit b = x.testBit b := by
  simp [dup, Nat.testBit_shiftLeft, not_le.mpr hb]

lemma bit_dup_hi (hx : x < 2 ^ w) (hb : w ≤ b) :
    (dup w x).testBit b = x.testBit (b - w) := by
  simp only [dup, Nat.testBit_or, bit_out hx hb, Nat.testBit_shiftLeft, hb, decide_true,
    Bool.true_and, Bool.false_or]

lemma rep_lt (hx : x < 2 ^ w) (n : ℕ) : rep w x n < 2 ^ (w * 2^n) := by
  induction n with
  | zero => simpa [rep] using hx
  | succ n ih =>
    rw [rep, pow_succ, ← mul_assoc, mul_comm _ 2]
    exact dup_lt ih

lemma bit_rep (hx : x < 2 ^ w) (hi : i < 2 ^ n) (hb : b < w) :
    (rep w x n).testBit (w * i + b) = x.testBit b := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simp [rep, this]
  | succ n ih =>
    rw [rep]
    by_cases hi' : i < 2 ^ n
    · have ht : w * i + b < w * 2 ^ n := by
        apply lt_of_lt_of_le _ (Nat.mul_le_mul_left w hi')
        rw [Nat.succ_eq_add_one, mul_add, mul_one]
        omega
      rw [bit_dup_lo _ ht]
      exact ih hi'
    · have ht := Nat.mul_le_mul_left w (not_lt.mp hi')
      rw [bit_dup_hi (rep_lt hx n) (by omega),
        show w * i + b - w * 2 ^ n = w * (i - 2 ^ n) + b by rw [Nat.mul_sub]; omega]
      rw [pow_succ] at hi
      exact ih (by omega)

theorem slot_rep (hx : x < 2 ^ w) (hi : i < 2 ^ n) : slot w (rep w x n) i = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · simp only [bit_slot, hb, decide_true, Bool.true_and, bit_rep hx hi hb]
  · simp [bit_slot, hb, bit_out hx (not_lt.mp hb)]

theorem slot_blow (hi : i < 2 * m) : slot w (blow w m x) i = slot w x (i / 2) := by
  induction m generalizing i x with
  | zero => omega
  | succ m ih =>
    rw [blow]
    have hl : x &&& low w < 2 ^ w := by
      rw [low_eq, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    by_cases ht : i < 2
    · apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < w
      · have hh : w*i + b < 2*w := by
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> omega
        simp only [bit_slot, hb, decide_true, Bool.true_and, Nat.testBit_or,
          Nat.testBit_shiftLeft, not_le.mpr hh, decide_false, Bool.false_and, Bool.or_false]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp [dup, bit_low, hb, not_le.mpr hb]
        · rw [bit_dup_hi hl (by simp)]
          simp [bit_low, hb]
      · simp [bit_slot, hb]
    · have hwidth : 2 * w ≤ w * i := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (not_lt.mp ht)
      have h := ih (x := x >>> w) (i := i-2) (by omega)
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < w
      · have hr := congrArg (fun a : ℕ ↦ a.testBit b) h
        simp only [bit_slot, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight] at hr
        have h1 : w * i + b - 2*w = w * (i-2) + b := by rw [Nat.mul_sub]; omega
        have h2 : w * (i/2) + b = w + (w * ((i-2)/2) + b) := by
          rw [show i/2 = (i-2)/2+1 by omega, mul_add, mul_one]
          omega
        simp only [bit_slot, hb, decide_true, Bool.true_and, Nat.testBit_or,
          bit_out (dup_lt hl) (by omega : 2*w ≤ w*i+b), Bool.false_or, Nat.testBit_shiftLeft,
          show w * i + b ≥ 2 * w by omega, h1, h2]
        exact hr
      · simp [bit_slot, hb]

/-- Delete sign bit `k`, moving all more significant bits down by one. -/
def remove (k s : ℕ) : ℕ := 2^k * (s / 2^(k+1)) + s % 2^k

theorem slot_insert (hi : i < (2^k) * (2*m)) :
    slot w (blow (w*2^k) m x) i = slot w x (remove k i) := by
  have h1 : i % 2^k < 2^k := Nat.mod_lt _ (by positivity)
  have h2 : i / 2^k < 2*m := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])
  have h := congrArg (fun u ↦ slot w u (i % 2^k)) (slot_blow (w := w*2^k) (x := x) h2)
  simp only [slot_slot h1, Nat.div_add_mod, Nat.div_div_eq_div_mul, ← pow_succ] at h
  exact h

lemma split_power (hk : k < n) :
    2^n = 2^k * (2 * 2^(n-1-k)) := by
  rw [← pow_succ', ← pow_add]
  congr 1
  omega

lemma remove_lt (hk : k < n + 1) (hs : s < 2 ^ (n+1)) : remove k s < 2^n := by
  have h : s / 2^(k+1) < 2^(n-k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show n-k+(k+1) = n+1 by omega]
    exact hs
  have h' := Nat.mul_le_mul_left (2^k) h
  rw [Nat.succ_eq_add_one, mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ n)] at h'
  have h'' := Nat.mod_lt s (by positivity : 0 < 2^k)
  unfold remove
  omega

/-- A mask keeping every field whose bit at position `k` is zero. -/
def posBits (w n k : ℕ) := rep ((w*2^k)*2) (low (w*2^k)) (n-1-k)

def negBits (w n k : ℕ) := low (w*2^n) ^^^ posBits w n k

lemma slot_split (w x i : ℕ) (hm : 0 < m) :
    slot w x i = slot w (slot (w*m) x (i/m)) (i%m) := by
  rw [slot_slot (Nat.mod_lt _ hm), Nat.div_add_mod]

theorem slot_posBits (w : ℕ) (hk : k < n) (hs : s < 2^n) :
    slot w (posBits w n k) s = if s.testBit k then 0 else low w := by
  have h : s / 2^k / 2 < 2^(n-1-k) := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.div_lt_iff_lt_mul (by positivity),
      mul_comm _ (2^k), mul_comm _ 2, ← split_power hk]
    exact hs
  have hsize : low (w*2^k) < 2^((w*2^k)*2) :=
    lt_of_lt_of_le (low_lt _) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [posBits, slot_split w _ s (by positivity : 0 < 2^k),
    slot_split (w*2^k) _ (s/2^k) (by decide : 0 < 2), slot_rep hsize h,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s/2^k) with h0 | h1
  · rw [h0, slot_eq (w*2^k), pow_zero, Nat.div_one, Nat.mod_eq_of_lt (low_lt _),
      slot_low (Nat.mod_lt _ (by positivity : 0 < 2^k))]
    rfl
  · rw [h1, slot_eq (w*2^k), pow_one, Nat.div_eq_of_lt (low_lt _), Nat.zero_mod, slot_zero]
    rfl

theorem slot_negBits (w : ℕ) (hk : k < n) (hs : s < 2^n) :
    slot w (negBits w n k) s = if s.testBit k then low w else 0 := by
  rw [negBits, slot_xor, slot_low hs, slot_posBits w hk hs]
  split <;> simp

theorem bit_remove (s k j : ℕ) :
    (remove k s).testBit j = if j < k then s.testBit j else s.testBit (j+1) := by
  rw [remove, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity : 0 < 2^k))]
  split
  · simp [*]
  · rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show k + 1 + (j-k) = j+1 by omega]

lemma bit_remove_fin (s : ℕ) (k : Fin (n+1)) (j : Fin n) :
    (remove k.val s).testBit j.val = s.testBit (k.succAbove j).val := by
  rw [bit_remove]
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr ‹_›)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_of_not_gt ‹_›))]
    rfl

theorem exists_code (f : Fin n → Bool) :
    ∃ s : ℕ, s < 2^n ∧ ∀ i, s.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s, hs, h⟩ := ih (fun i ↦ f i.succ)
    have ht : (f 0).toNat < 2^1 := by cases f 0 <;> decide
    refine ⟨2^1*s + (f 0).toNat, by rw [pow_succ]; omega, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Nat.testBit_two_pow_mul_add _ ht]
      cases f 0 <;> simp
    · rw [Nat.testBit_two_pow_mul_add _ ht, Fin.val_succ, ite_eq_right (by omega),
        Nat.add_sub_cancel, h]

end WeakBruhat.BitFields
