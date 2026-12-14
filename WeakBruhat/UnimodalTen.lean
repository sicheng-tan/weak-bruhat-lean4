/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.UnimodalNine
public import WeakBruhat.NineTable

/-!
# Every weak interval on ten letters is unimodal

The nine adjacent blocks partition the 9! indices. Each index encodes
ten rows, one for each possible position of the least letter.
-/

namespace WeakBruhat

open Equiv FlagMajor

namespace MinimumInsertion.Code

set_option maxHeartbeats 96000000
set_option maxRecDepth 65536
set_option Elab.async false

private noncomputable def test9 := validate 9 (getRow 8 table8) (getRow 9 table9)

macro "check_eight_factorial" : tactic => `(tactic| (
  iterate 125
    refine Code.split 320 (by decide) ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel))

private theorem block0 : checkBlock test9 0 40320 = true := by
  check_eight_factorial

private theorem block1 : checkBlock test9 40320 40320 = true := by
  check_eight_factorial

private theorem block2 : checkBlock test9 80640 40320 = true := by
  check_eight_factorial

private theorem block3 : checkBlock test9 120960 40320 = true := by
  check_eight_factorial

private theorem block4 : checkBlock test9 161280 40320 = true := by
  check_eight_factorial

private theorem block5 : checkBlock test9 201600 40320 = true := by
  check_eight_factorial

private theorem block6 : checkBlock test9 241920 40320 = true := by
  check_eight_factorial

private theorem block7 : checkBlock test9 282240 40320 = true := by
  check_eight_factorial

private theorem block8 : checkBlock test9 322560 40320 = true := by
  check_eight_factorial

private theorem checked9 : checkBlock test9 0 (Nat.factorial 9) = true := by
  refine Code.split 40320 (by decide) block0 ?_
  refine Code.split 40320 (by decide) block1 ?_
  refine Code.split 40320 (by decide) block2 ?_
  refine Code.split 40320 (by decide) block3 ?_
  refine Code.split 40320 (by decide) block4 ?_
  refine Code.split 40320 (by decide) block5 ?_
  refine Code.split 40320 (by decide) block6 ?_
  refine Code.split 40320 (by decide) block7 ?_
  exact block8

public theorem verified9 :
    Valid 9 (getRow 9 table9) ∧ AllLowerIntervalUnimodalConjecture 10 :=
  validate_sound verified8.1 small_ten (by decide) checked9

end MinimumInsertion.Code
public theorem allLowerIntervalUnimodalConjecture_ten :
    AllLowerIntervalUnimodalConjecture 10 :=
  MinimumInsertion.Code.verified9.2

public theorem allLowerIntervalUnimodalConjecture_le_ten (n : ℕ) (hn : n ≤ 10) :
    AllLowerIntervalUnimodalConjecture n :=
  allLowerIntervalUnimodalConjecture_ten.of_le hn

public theorem rankSymmetricUnimodalConjecture_le_ten (n : ℕ) (hn : n ≤ 10) :
    RankSymmetricUnimodalConjecture n :=
  fun w hs ↦ ⟨hs, allLowerIntervalUnimodalConjecture_le_ten n hn w⟩

public theorem unimodalPoly_interval_of_le_ten {n : ℕ} (hn : n ≤ 10)
    {u v : Perm (Fin n)} (h : u ≤ᵂ v) : UnimodalPoly (rankGenInterval u v) := by
  rw [rankGenInterval_eq_lower h]
  exact allLowerIntervalUnimodalConjecture_le_ten n hn _

end WeakBruhat
