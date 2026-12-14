/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedDigits
public import WeakBruhat.TypeB.SignedMasks

/-!
# Simultaneous deletion for every choice of signs

For one absolute word a field indexed by `s` stores the evaluation for
that sign vector. Deleting a position removes one bit of the index.
We duplicate the corresponding blocks, mask the admissible insertions,
and shift. Projection recovers the scalar recurrence. Its bound proves
that no shift or sum can carry into a neighboring field.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open BitFields RankColumns Polynomial Equiv

variable {n s : ℕ} {tab : ℕ → ℕ} {a : Fin (n+1) → ℕ}

/-- Uniform bound used by the certified computation. -/
lemma size_bound {n : ℕ} (hn : n ≤ 7) : n.factorial * 2^n < 2^22 :=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.factorial_le (show n ≤ 7 from hn))
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn)) (by decide)

lemma below_radix {n : ℕ} (hn : n ≤ 7) : n.factorial * 2^n < radix :=
  lt_trans (size_bound hn) (by decide)

theorem Represents.step_witness {prev : ℕ → ℕ} (ht : Represents n prev)
    {z : Fin (n+1) → ℤ} (hz : Distinct z) :
    ∃ w : PermB (n+1), (step prev (List.ofFn z) : ℤ) = (rankGenLowerB w).eval (2^bits) := by
  obtain ⟨u, hu⟩ := hz.standardize
  refine ⟨u⁻¹, ?_⟩
  rw [ht.step_eq hz, hu.bounded_eq, ← bounded_rankGenLowerB, inv_inv]

lemma step_lt {prev : ℕ → ℕ} (ht : Represents n prev) (hn : n+1 ≤ 7)
    {z : Fin (n+1) → ℤ} (hz : Distinct z) : step prev (List.ofFn z) < 2^lane := by
  obtain ⟨w, he⟩ := ht.step_witness hz
  have hd := degree_digits (rankGenLowerB_ne_zero w)
    (coeff_digit (nonnegPoly_rankGenLowerB w) (bound_B (below_radix hn) w) he)
  rw [natDegree_rankGenLowerB] at hd
  have hl := (lengthB_le_sq w).trans (Nat.pow_le_pow_left hn 2)
  apply lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  unfold lane bits at *
  omega

def expanded (n : ℕ) (tab : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :=
  blow (lane * 2^i) (2^(n-1-i)) (tab (index (xs.eraseIdx i)))

def blockTerm (n : ℕ) (tab : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :=
  let v := expanded n tab xs i
  (allowNeg n xs i v <<< (bits * (n+i))) +
    (allowPos n xs i v <<< (bits * (n-1-i)))

def batch (n : ℕ) (tab : ℕ → ℕ) (xs : List ℕ) :=
  ((List.range n).map (blockTerm n tab xs)).sum

lemma slot_expanded (a : Fin (n+1) → ℕ) (hs : s < 2^(n+1)) (tab : ℕ → ℕ) (k : Fin (n+1)) :
    slot lane (expanded (n+1) tab (List.ofFn a) k.val) s =
      read n tab (key ((List.ofFn (upper a s)).eraseIdx k.val)) := by
  rw [read_erase a hs, expanded, slot_insert]
  rwa [← split_power k.isLt]

lemma slot_shift_add {A B p q i : ℕ}
    (h : ∀ j ≤ i, (slot lane A j <<< p) + (slot lane B j <<< q) < 2^lane) :
    slot lane ((A <<< p) + (B <<< q)) i =
      (slot lane A i <<< p) + (slot lane B i <<< q) := by
  have hp (j : ℕ) (hj : j ≤ i) : slot lane (A <<< p) j = slot lane A j <<< p :=
    slot_shift p (fun k hk ↦ lt_of_le_of_lt (Nat.le_add_right _ _) (h k (hk.trans hj)))
  have hq (j : ℕ) (hj : j ≤ i) : slot lane (B <<< q) j = slot lane B j <<< q :=
    slot_shift q (fun k hk ↦ lt_of_le_of_lt (Nat.le_add_left _ _) (h k (hk.trans hj)))
  rw [slot_add, hp i le_rfl, hq i le_rfl]
  intro j hj
  rw [hp j hj, hq j hj]
  exact h j hj

lemma contribution_le_step (prev : ℕ → ℕ) (z : Fin n → ℤ) (k : Fin n) :
    contribution prev (List.ofFn z) k.val ≤ step prev (List.ofFn z) := by
  apply List.single_le_sum (fun _ _ ↦ Nat.zero_le _)
  exact List.mem_map_of_mem (List.mem_range.mpr (by simp))

lemma slot_blockTerm (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    (ha : Function.Injective a) (hs : s < 2^(n+1)) (k : Fin (n+1)) :
    slot lane (blockTerm (n+1) tab (List.ofFn a) k.val) s =
      contribution (read n tab) (List.ofFn (upper a s)) k.val := by
  let v := expanded (n+1) tab (List.ofFn a) k.val
  have he (j : ℕ) (hj : j < 2^(n+1)) :
      (slot lane (allowNeg (n+1) (List.ofFn a) k.val v) j <<< (bits * (n+1+k.val))) +
        (slot lane (allowPos (n+1) (List.ofFn a) k.val v) j <<< (bits * (n+1-1-k.val))) =
        contribution (read n tab) (List.ofFn (upper a j)) k.val := by
    unfold v
    rw [slot_allowNeg ha hj, slot_allowPos ha hj, slot_expanded a hj]
    simp only [contribution, List.length_ofFn]
    split <;> split <;> simp
  rw [blockTerm, slot_shift_add, he s hs]
  intro j hj
  have hj' := lt_of_le_of_lt hj hs
  rw [he j hj']
  exact lt_of_le_of_lt (contribution_le_step _ _ _) (step_lt ht hn (distinct_upper ha j))

theorem slot_batch (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    (ha : Function.Injective a) (hs : s < 2^(n+1)) :
    slot lane (batch (n+1) tab (List.ofFn a)) s = step (read n tab) (List.ofFn (upper a s)) := by
  have he (j : ℕ) (hj : j < 2^(n+1)) :
      (((List.range (n+1)).map (blockTerm (n+1) tab (List.ofFn a))).map
        (fun v ↦ slot lane v j)).sum = step (read n tab) (List.ofFn (upper a j)) := by
    rw [List.map_map, step, List.length_ofFn]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact slot_blockTerm ht hn ha hj ⟨i, List.mem_range.mp hi⟩
  rw [batch, slot_sum, he s hs]
  intro j hj
  rw [he j (lt_of_le_of_lt hj hs)]
  exact step_lt ht hn (distinct_upper ha j)

/-- The empty absolute word has one sign vector and polynomial 1. -/
theorem initial : Represents 0 (read 0 (fun _ ↦ 1)) := by
  intro z _
  simp only [read, pow_zero, Nat.mod_one, slot_eq, Nat.div_one,
    Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide : lane ≠ 0)), bounded_zero, Polynomial.eval_one,
    Nat.cast_one]

def tableOK (n : ℕ) (prev cur : ℕ → ℕ) (xs : List ℕ) : Bool :=
  batch n prev xs == cur (index xs)

/-- It suffices to check one packed equality per unsigned permutation. -/
theorem advance {cur : ℕ → ℕ} (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    (h : (words (n+1)).all (tableOK (n+1) tab cur) = true) :
    Represents (n+1) (read (n+1) cur) := by
  intro z hz
  obtain ⟨u, hu⟩ := hz.standardize
  obtain ⟨s, hs, he⟩ := exists_upper u
  have ha : Function.Injective (fun i ↦ (u.absPerm i).val) :=
    fun _ _ e ↦ u.absPerm.injective (Fin.ext e)
  have hr := List.all_eq_true.mp h _ (word_mem u.absPerm)
  simp only [tableOK, beq_iff_eq, word] at hr
  rw [hu.key_eq, hu.bounded_eq, he, read_upper _ hs, ← hr, slot_batch ht hn ha hs,
    ht.step_eq (distinct_upper ha _)]

end WeakBruhat.SignedInsertion
