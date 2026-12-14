/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.GapRecurrence
public import WeakBruhat.MinimumCheck

/-!
# Certifying the table and checking all interval shapes

Checking the factorial range suffices: the inversion code of every
permutation lies in it, and each word of the next size is obtained by
putting its minimum into one of the gaps of a shorter word.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion.Code

open Equiv Polynomial FlagMajor BitFields SignedInsertion

variable {n : ℕ} {tab : ℕ → ℕ}

/-- Each field is the evaluation for insertion in the corresponding gap. -/
def Valid (n : ℕ) (tab : ℕ → ℕ) : Prop :=
  ∀ (a : Fin n → ℕ), Function.Injective a → ∀ k : Fin (n+1),
    slot lane (tab (key a)) k.val = value (put a k)

theorem initial : Valid 0 (fun _ ↦ 1) := by
  intro a _ k
  have he : k = 0 := by omega
  rw [he, first, slot_eq]
  simp [value, bounded_zero, Nat.mod_eq_of_lt
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide : lane ≠ 0))]

variable {a : Fin (n+1) → ℕ}

lemma slot_part (ht : Valid n tab) (hs : Small (n+2)) (ha : Function.Injective a)
    (k : Fin (n+2)) (j : Fin (n+1)) :
    slot lane (part tab a j.val) k.val = across a k j := by
  by_cases hj : Record a j
  · let x := tab (key (a ∘ j.succAbove))
    have he (i : Fin (n+2)) :
        (slot lane (cap (j.val+1) x) i.val <<< (bits * (n+1-1-j.val))) +
          (slot lane (skip j.val x) i.val <<< (bits * (n+1-j.val))) = across a i j := by
      have h := ht _ (ha.comp (Fin.succAbove_right_injective (p := j))) (j.predAbove i)
      rw [slot_cap, slot_skip, across, ite_eq_left hj]
      unfold x
      have hjc := Fin.val_castSucc j
      rcases le_or_gt i j.castSucc with hi | hi
      · rw [ite_eq_left (show i.val < j.val+1 by omega), ite_eq_right (show ¬j.val < i.val by omega),
          Nat.zero_shiftLeft, add_zero, Fin.succAbove_of_le_castSucc _ _ hi, Fin.val_succ,
          show n+1-(j.val+1) = n+1-1-j.val by omega, ← h, Fin.predAbove_of_le_castSucc _ _ hi,
          Fin.coe_castPred]
      · rw [ite_eq_right (show ¬i.val < j.val+1 by omega), ite_eq_left (show j.val < i.val by omega),
          Nat.zero_shiftLeft, zero_add, Fin.succAbove_of_castSucc_lt _ _ hi, Fin.val_castSucc,
          ← h, Fin.predAbove_of_castSucc_lt _ _ hi, Fin.val_pred]
    rw [part_fin, ite_eq_left hj, term, slot_shift_add, he k]
    intro i hi
    let l : Fin (n+2) := ⟨i, lt_of_le_of_lt hi k.isLt⟩
    rw [he l]
    exact lt_of_le_of_lt (Finset.single_le_sum (f := across a l) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)) (row_lt hs ha l)
  · rw [part_fin, ite_eq_right hj, across, ite_eq_right hj]
    simp [slot_eq]

lemma slot_total (ht : Valid n tab) (hs : Small (n+2)) (ha : Function.Injective a)
    (k : Fin (n+2)) :
    slot lane (total tab a (n+1)) k.val = row a k := by
  have he (i : Fin (n+2)) :
      (((List.range (n+1)).map (part tab a)).map
        (fun x ↦ slot lane x i.val)).sum = row a i := by
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ ↦ slot_part ht hs ha i j)
  rw [total, slot_sum, he k]
  intro i hi
  let l : Fin (n+2) := ⟨i, lt_of_le_of_lt hi k.isLt⟩
  rw [he l]
  exact row_lt hs ha l

theorem slot_group (ht : Valid n tab) (hs : Small (n+2)) (ha : Function.Injective a)
    (k : Fin (n+2)) :
    slot lane (group (n+1) tab (key a)) k.val = value (put a k) := by
  let r := total tab a (n+1)
  have he (i : Fin (n+2)) : slot lane r i.val +
      slot lane (slot lane r 0 <<< (lane*(n+1))) i.val = value (put a i) := by
    rw [slot_final _ (slot_lt _ _ _), add_comm, value_put, slot_total ht hs ha i]
    have h0 : slot lane r 0 = value a := (slot_total ht hs ha 0).trans (row_zero a)
    rw [h0]
  rw [group, scan_full tab ha, slot_add, he k]
  intro i hi
  let l : Fin (n+2) := ⟨i, lt_of_le_of_lt hi k.isLt⟩
  rw [he l]
  exact value_lt hs (put_injective ha l)

def agrees (n : ℕ) (prev cur : ℕ → ℕ) (k : ℕ) : Bool :=
  group n prev k == cur k

def test (n : ℕ) (tab : ℕ → ℕ) (k : ℕ) : Bool :=
  noDips 4 (cap (n+1) (group n tab k))

theorem advance {cur : ℕ → ℕ} (ht : Valid n tab) (hs : Small (n+2))
    (h : ∀ k < (n+1).factorial, agrees (n+1) tab cur k = true) : Valid (n+1) cur := by
  intro a ha k
  have hh := h _ (key_lt a)
  rw [agrees, beq_iff_eq] at hh
  rw [← hh, slot_group ht hs ha]

theorem test_sound (ht : Valid n tab) (hs : Small (n+2)) (hn : n+2 ≤ 16)
    (h : ∀ k < (n+1).factorial, test (n+1) tab k = true) :
    AllLowerIntervalUnimodalConjecture (n+2) := by
  intro w
  obtain ⟨a, k, ha, he⟩ := exists_put w⁻¹
  let x := group (n+1) tab (key a)
  have htest : noDips 4 (cap (n+2) x) = true := h _ (key_lt a)
  apply noDips_unimodal hs _ htest (lt_of_lt_of_le k.isLt hn)
  · have hv := value_perm w⁻¹
    rw [he, inv_inv] at hv
    rw [slot_cap, ite_eq_left k.isLt, slot_group ht hs ha]
    exact hv
  · apply narrow_cap hs
    intro s hsz
    let i : Fin (n+2) := ⟨s, hsz⟩
    rw [slot_group ht hs ha i]
    exact value_witness (put_injective ha i)

/-- Check a contiguous range without traversing any earlier blocks. -/
def checkBlock (p : ℕ → Bool) (k m : ℕ) : Bool :=
  (List.range' k m).all p

theorem split {p : ℕ → Bool} {k m : ℕ} (b : ℕ) (hb : b ≤ m)
    (hl : checkBlock p k b = true) (hr : checkBlock p (k+b) (m-b) = true) :
    checkBlock p k m = true := by
  simp only [checkBlock, List.all_eq_true, List.mem_range'_1] at hl hr ⊢
  intro i hi
  by_cases h : i < k+b
  · exact hl i (by omega)
  · exact hr i (by omega)

theorem covered {p : ℕ → Bool} {m : ℕ} (h : checkBlock p 0 m = true) :
    ∀ i < m, p i = true := by
  simpa [checkBlock, List.all_eq_true] using h

end WeakBruhat.MinimumInsertion.Code
