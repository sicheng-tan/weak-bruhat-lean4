/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Intervals
import WeakBruhat.Eleven.Part7
import WeakBruhat.Eleven.Part8
import WeakBruhat.Eleven.Part9

/-!
# The sharp size threshold for unimodality without a symmetry hypothesis

At size 11 a test covers every slot in every row, with no assumption
about symmetry. At size 12 there is a valley. Appending fixed points
leaves the rank polynomial unchanged in all larger sizes.
-/

namespace WeakBruhat

open Equiv FlagMajor

namespace MinimumInsertion.Code

private theorem checked10 : checkBlock test10 0 (Nat.factorial 10) = true := by
  refine Code.split 362880 (by decide) segment0 ?_
  refine Code.split 362880 (by decide) segment1 ?_
  refine Code.split 362880 (by decide) segment2 ?_
  refine Code.split 362880 (by decide) segment3 ?_
  refine Code.split 362880 (by decide) segment4 ?_
  refine Code.split 362880 (by decide) segment5 ?_
  refine Code.split 362880 (by decide) segment6 ?_
  refine Code.split 362880 (by decide) segment7 ?_
  refine Code.split 362880 (by decide) segment8 ?_
  exact segment9

public theorem verifiedEleven : AllLowerIntervalUnimodalConjecture 11 :=
  test_sound verified9.1 small_eleven (by decide) (covered checked10)

end MinimumInsertion.Code

public theorem allLowerIntervalUnimodalConjecture_eleven :
    AllLowerIntervalUnimodalConjecture 11 :=
  MinimumInsertion.Code.verifiedEleven

public theorem allLowerIntervalUnimodalConjecture_le_eleven (n : ℕ) (hn : n ≤ 11) :
    AllLowerIntervalUnimodalConjecture n :=
  allLowerIntervalUnimodalConjecture_eleven.of_le hn

public theorem allLowerIntervalUnimodalConjecture_iff_le_eleven (n : ℕ) :
    AllLowerIntervalUnimodalConjecture n ↔ n ≤ 11 := by
  refine ⟨fun h ↦ ?_, allLowerIntervalUnimodalConjecture_le_eleven n⟩
  by_contra! hgt
  exact not_allLowerIntervalUnimodalConjecture_of_ge_twelve hgt h

public theorem allIntervalsUnimodal_iff_le_eleven (n : ℕ) :
    (∀ u v : Perm (Fin n), u ≤ᵂ v → UnimodalPoly (rankGenInterval u v)) ↔ n ≤ 11 := by
  rw [← allLowerIntervalUnimodalConjecture_iff_le_eleven]
  constructor
  · intro h w
    simpa [rankGenInterval_eq_lower (one_weakLE w)] using h 1 w (one_weakLE w)
  · intro h u v huv
    rw [rankGenInterval_eq_lower huv]
    exact h _

public theorem rankSymmetricUnimodalConjecture_le_eleven (n : ℕ) (hn : n ≤ 11) :
    RankSymmetricUnimodalConjecture n :=
  fun w hs ↦ ⟨hs, allLowerIntervalUnimodalConjecture_le_eleven n hn w⟩

public theorem rankSymmetricUnimodal_allIntervals_le_eleven (n : ℕ) (hn : n ≤ 11) :
    ∀ u v : Perm (Fin n), u ≤ᵂ v → PalindromicPoly (rankGenInterval u v) →
      SymmetricUnimodalPoly (rankGenInterval u v) :=
  (rankSymmetricUnimodal_allIntervals_iff n).mpr (rankSymmetricUnimodalConjecture_le_eleven n hn)

/-- The counterexample on twelve letters and every fixed-point extension
are asymmetric. In particular they leave the symmetry implication open. -/
public theorem exists_nonsymmetric_nonunimodal_iff_ge_twelve (n : ℕ) :
    (∃ w : Perm (Fin n), ¬ IsRankSymmetric w ∧ ¬ UnimodalPoly (rankGenLower w)) ↔ 12 ≤ n := by
  constructor
  · rintro ⟨w, _, h⟩
    by_contra! hn
    exact h (allLowerIntervalUnimodalConjecture_le_eleven n (by omega) w)
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨directSumPerm perm12 (1 : Perm (Fin m)), ?_⟩
    rw [IsRankSymmetric, rankGenLower_directSumPerm, rankGenLower_one_eq, mul_one]
    exact ⟨not_isRankSymmetric_perm12, not_unimodalPoly_rankGenLower_perm12⟩

/-- Restricting to intervals without rank symmetry gives the same threshold. -/
public theorem nonsymmetricIntervalsUnimodal_iff_le_eleven (n : ℕ) :
    (∀ u v : Perm (Fin n), u ≤ᵂ v → ¬ PalindromicPoly (rankGenInterval u v) →
      UnimodalPoly (rankGenInterval u v)) ↔ n ≤ 11 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨w, hs, hu⟩ := (exists_nonsymmetric_nonunimodal_iff_ge_twelve n).mpr hgt
    have hw := h 1 w (one_weakLE w)
    rw [rankGenInterval_eq_lower (one_weakLE w), inv_one, one_mul] at hw
    exact hu (hw hs)
  · exact fun hn u v huv _ ↦ (allIntervalsUnimodal_iff_le_eleven n).mpr hn u v huv

end WeakBruhat
