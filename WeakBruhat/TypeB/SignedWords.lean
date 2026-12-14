/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SignFields
public import WeakBruhat.TypeB.SignedEvaluation

/-!
# Signed upper words and the two parts of the table index

We start with the zero-based absolute word used by `RankColumns.words`
and a natural number whose bits specify the negative positions.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open BitFields RankColumns Equiv

variable {n s : ℕ} {a : Fin n → ℕ}

def upper (a : Fin n → ℕ) (s : ℕ) (i : Fin n) : ℤ :=
  if s.testBit i.val then -((a i : ℤ) + 1) else (a i : ℤ) + 1

@[simp] lemma upper_neg (a : Fin n → ℕ) (s : ℕ) (i : Fin n) :
    upper a s i < 0 ↔ s.testBit i.val = true := by
  unfold upper
  split <;> simp_all <;> omega

@[simp] lemma upper_abs (a : Fin n → ℕ) (s : ℕ) (i : Fin n) :
    (upper a s i).natAbs = a i + 1 := by
  unfold upper
  split <;> omega

lemma distinct_upper (ha : Function.Injective a) (s : ℕ) : Distinct (upper a s) := by
  intro i j h
  simp only [upper_abs, Nat.add_right_cancel_iff] at h
  exact ha h

lemma upper_erase (a : Fin (n+1) → ℕ) (s : ℕ) (k : Fin (n+1)) :
    upper a s ∘ k.succAbove = upper (a ∘ k.succAbove) (BitFields.remove k.val s) := by
  funext j
  simp only [Function.comp_apply, upper, bit_remove_fin]

lemma signCode_ofFn {z : Fin n → ℤ} (hs : s < 2^n)
    (h : ∀ i, z i < 0 ↔ s.testBit i.val = true) : signCode (List.ofFn z) = s := by
  induction n generalizing s with
  | zero => simp at hs; simp [hs, signCode]
  | succ n ih =>
    have hs' : s / 2 < 2^n := by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hs
    have ht := ih (z := fun i ↦ z i.succ) hs' (fun i ↦ by rw [h, Nat.testBit_div_two]; rfl)
    rw [List.ofFn_succ, signCode, ht]
    have hb : (decide (z 0 < 0)).toNat = s % 2 := by
      simp only [h, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one s with e | e <;> simp [e]
    rw [hb, Nat.div_add_mod]

lemma key_upper (a : Fin n → ℕ) (hs : s < 2^n) :
    key (List.ofFn (upper a s)) = index (List.ofFn a) * 2^n + s := by
  have ht : index (List.ofFn (Int.natAbs ∘ upper a s)) = index (List.ofFn a) := by
    apply index_of_rel
    intro i j
    simp
  rw [key, List.map_ofFn, ht, List.length_ofFn, signCode_ofFn hs (upper_neg a s)]

/-- One field accommodates a full rank polynomial and room for
comparisons between its adjacent coefficients. -/
def lane : ℕ := bits * 128

def read (n : ℕ) (tab : ℕ → ℕ) (k : ℕ) :=
  slot lane (tab (k / 2^n)) (k % 2^n)

lemma read_upper (a : Fin n → ℕ) (hs : s < 2^n) (tab : ℕ → ℕ) :
    read n tab (key (List.ofFn (upper a s))) = slot lane (tab (index (List.ofFn a))) s := by
  rw [read, key_upper a hs, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hs, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

lemma read_erase (a : Fin (n+1) → ℕ) (hs : s < 2^(n+1)) (tab : ℕ → ℕ) (k : Fin (n+1)) :
    read n tab (key ((List.ofFn (upper a s)).eraseIdx k.val)) =
      slot lane (tab (index ((List.ofFn a).eraseIdx k.val))) (BitFields.remove k.val s) := by
  rw [erase_ofFn, upper_erase, read_upper _ (remove_lt k.isLt hs), erase_ofFn]

lemma exists_upper (w : PermB n) :
    ∃ s < 2^n, w.entry = upper (fun i ↦ (w.absPerm i).val) s := by
  obtain ⟨s, hs, he⟩ := exists_code w.isNeg
  exact ⟨s, hs, by funext i; simp [upper, PermB.entry, he]⟩

end WeakBruhat.SignedInsertion
