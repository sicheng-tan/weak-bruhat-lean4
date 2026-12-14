/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumTables
public import WeakBruhat.Intervals
public import WeakBruhat.MahonianBound

/-!
# Every weak interval on nine letters is unimodal

One block covers a contiguous range of inversion codes. Each code
stands for all possible positions of the minimum of the upper word.
A successful check also supplies the table used for the next size.
-/

namespace WeakBruhat

open Equiv FlagMajor RankColumns

namespace MinimumInsertion.Code

open SignedInsertion (noDips)

@[expose] public def validate (n : ℕ) (prev cur : ℕ → ℕ) (k : ℕ) :=
  let v := group n prev k
  v == cur k && noDips 4 (cap (n+1) v)

public theorem validate_sound {n : ℕ} {prev cur : ℕ → ℕ}
    (ht : Valid n prev) (hs : Small (n+2)) (hn : n+2 ≤ 16)
    (h : checkBlock (validate (n+1) prev cur) 0 (n+1).factorial = true) :
    Valid (n+1) cur ∧ AllLowerIntervalUnimodalConjecture (n+2) := by
  have hh := covered h
  simp only [validate, Bool.and_eq_true] at hh
  exact ⟨advance ht hs fun k hk ↦ (hh k hk).1,
    test_sound ht hs hn fun k hk ↦ (hh k hk).2⟩

set_option maxHeartbeats 96000000
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] public noncomputable def table8 : Grid := gap_table% 8

private theorem checked8 :
    checkBlock (validate 8 (getRow 7 table7) (getRow 8 table8)) 0 (Nat.factorial 8) = true := by
  iterate 125
    refine Code.split 320 (by decide) ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

public theorem verified8 :
    Valid 8 (getRow 8 table8) ∧ AllLowerIntervalUnimodalConjecture 9 :=
  validate_sound verified7 (small_of_le_nine (by decide)) (by decide) checked8

end MinimumInsertion.Code

public theorem allLowerIntervalUnimodalConjecture_nine :
    AllLowerIntervalUnimodalConjecture 9 :=
  MinimumInsertion.Code.verified8.2

public theorem allLowerIntervalUnimodalConjecture_le_nine (n : ℕ) (hn : n ≤ 9) :
    AllLowerIntervalUnimodalConjecture n :=
  allLowerIntervalUnimodalConjecture_nine.of_le hn

public theorem rankSymmetricUnimodalConjecture_le_nine (n : ℕ) (hn : n ≤ 9) :
    RankSymmetricUnimodalConjecture n :=
  fun w hs ↦ ⟨hs, allLowerIntervalUnimodalConjecture_le_nine n hn w⟩

public theorem unimodalPoly_interval_of_le_nine {n : ℕ} (hn : n ≤ 9)
    {u v : Perm (Fin n)} (h : u ≤ᵂ v) : UnimodalPoly (rankGenInterval u v) := by
  rw [rankGenInterval_eq_lower h]
  exact allLowerIntervalUnimodalConjecture_le_nine n hn _

end WeakBruhat
