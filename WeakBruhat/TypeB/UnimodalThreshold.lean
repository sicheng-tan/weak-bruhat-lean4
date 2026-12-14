/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.UnimodalFive
public import WeakBruhat.TypeB.UnimodalSix

/-!
# The exact Type B threshold for unconditional unimodality

The rank-six witness is asymmetric. The corresponding threshold for
symmetric intervals is proved separately in RankSymUnimodalSeven.
-/

@[expose] public section

namespace WeakBruhat

open FlagMajor Equiv

/-- All principal lower intervals are unimodal exactly in ranks zero through five. -/
public theorem allLowerIntervalUnimodalConjectureB_iff_le_five (n : ℕ) :
    AllLowerIntervalUnimodalConjectureB n ↔ n ≤ 5 := by
  refine ⟨fun h ↦ ?_, allLowerIntervalUnimodalConjectureB_le_five n⟩
  by_contra! hn
  exact not_allLowerIntervalUnimodalConjectureB_of_ge_six hn h

/-- Nonunimodal and nonsymmetric intervals persist at every rank from six. -/
public theorem exists_nonsymmetric_nonunimodalB_iff_ge_six (n : ℕ) :
    (∃ w : PermB n, ¬ IsRankSymmetricB w ∧ ¬ UnimodalPoly (rankGenLowerB w)) ↔ 6 ≤ n := by
  constructor
  · rintro ⟨w, _, h⟩
    by_contra! hn
    exact h (allLowerIntervalUnimodalConjectureB_le_five n (by omega) w)
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨directSumB permB6 (1 : Perm (Fin m)), ?_⟩
    rw [IsRankSymmetricB, rankGenLowerB_directSumB, rankGenLower_one_eq, mul_one]
    exact ⟨not_isRankSymmetricB_permB6, not_unimodalPoly_rankGenLowerB_permB6⟩

/-- In Type B the same sharp threshold holds for arbitrary nonempty intervals. -/
public theorem allIntervalsUnimodalB_iff_le_five (n : ℕ) :
    (∀ u v : PermB n, u ≤ᴮ v → UnimodalPoly (rankGenIntervalB u v)) ↔ n ≤ 5 := by
  rw [← allLowerIntervalUnimodalConjectureB_iff_le_five]
  constructor
  · intro h w
    simpa [rankGenIntervalB_eq_lower (one_weakLEB w)] using h 1 w (one_weakLEB w)
  · intro h u v huv
    rw [rankGenIntervalB_eq_lower huv]
    exact h _

/-- Imposing asymmetry instead gives the same threshold as the unrestricted case. -/
public theorem nonsymmetricIntervalsUnimodalB_iff_le_five (n : ℕ) :
    (∀ u v : PermB n, u ≤ᴮ v → ¬ PalindromicPoly (rankGenIntervalB u v) →
      UnimodalPoly (rankGenIntervalB u v)) ↔ n ≤ 5 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨w, hs, hu⟩ := (exists_nonsymmetric_nonunimodalB_iff_ge_six n).mpr hgt
    have hw := h 1 w (one_weakLEB w)
    rw [rankGenIntervalB_eq_lower (one_weakLEB w), inv_one, one_mul] at hw
    exact hu (hw hs)
  · exact fun hn u v huv _ ↦ (allIntervalsUnimodalB_iff_le_five n).mpr hn u v huv

end WeakBruhat
