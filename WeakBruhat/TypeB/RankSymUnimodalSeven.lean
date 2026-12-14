/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedBatchCheck
public import WeakBruhat.TypeB.SignedTables
public import WeakBruhat.TypeB.RankSymmetricRefutation
public import WeakBruhat.TypeB.UnimodalThreshold

/-!
# The exact threshold for symmetric unimodality in Type B

The rank-seven certificate covers 5040 absolute permutations, with
128 choices of signs in each. Padding by fixed points gives all smaller
ranks. The self-dual interval with a central dip gives the converse.
-/

namespace WeakBruhat

open Equiv Polynomial FlagMajor

namespace SignedInsertion

open RankColumns

set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem checkSeven : (words 7).all (verify 7 (atIndex table6)) = true := by
  iterate 104
    refine split_all 48 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

public theorem verified7 : RankSymmetricUnimodalConjectureB 7 :=
  verify_sound verified6 (by decide) checkSeven

end SignedInsertion

public theorem rankSymmetricUnimodalConjectureB_seven : RankSymmetricUnimodalConjectureB 7 :=
  SignedInsertion.verified7

public theorem RankSymmetricUnimodalConjectureB.of_le {n m : ℕ}
    (h : RankSymmetricUnimodalConjectureB n) (hm : m ≤ n) :
    RankSymmetricUnimodalConjectureB m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro w hs
  have he : rankGenLowerB (directSumB w (1 : Perm (Fin r))) = rankGenLowerB w := by
    rw [rankGenLowerB_directSumB, rankGenLower_one_eq, mul_one]
  have hu := h (directSumB w (1 : Perm (Fin r))) (by rwa [IsRankSymmetricB, he])
  rwa [IsRankSymmetricUnimodalB, he] at hu

public theorem rankSymmetricUnimodalConjectureB_le_seven (n : ℕ) (hn : n ≤ 7) :
    RankSymmetricUnimodalConjectureB n :=
  rankSymmetricUnimodalConjectureB_seven.of_le hn

/-- Symmetry implies unimodality for all principal weak intervals in
Type B exactly in ranks zero through seven. -/
public theorem rankSymmetricUnimodalConjectureB_iff_le_seven (n : ℕ) :
    RankSymmetricUnimodalConjectureB n ↔ n ≤ 7 := by
  refine ⟨fun h ↦ ?_, rankSymmetricUnimodalConjectureB_le_seven n⟩
  by_contra! hgt
  exact not_rankSymmetricUnimodalConjectureB_of_ge_eight hgt h

/-- The same sharp threshold holds for arbitrary nonempty intervals. -/
public theorem rankSymmetricUnimodal_allIntervalsB_iff_le_seven (n : ℕ) :
    (∀ u v : PermB n, u ≤ᴮ v → PalindromicPoly (rankGenIntervalB u v) →
      SymmetricUnimodalPoly (rankGenIntervalB u v)) ↔ n ≤ 7 := by
  rw [rankSymmetricUnimodal_allIntervalsB_iff, rankSymmetricUnimodalConjectureB_iff_le_seven]

public theorem exists_rankSymmetric_not_unimodalB_iff_ge_eight (n : ℕ) :
    (∃ w : PermB n, IsRankSymmetricB w ∧ ¬ UnimodalPoly (rankGenLowerB w)) ↔ 8 ≤ n := by
  refine ⟨?_, exists_rankSymmetric_not_unimodalB_of_ge_eight⟩
  rintro ⟨w, hs, hu⟩
  by_contra! hlt
  exact hu (rankSymmetricUnimodalConjectureB_le_seven n (by omega) w hs).2

end WeakBruhat
