/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.FilteredRanks

/-!
# A symmetric, nonunimodal lower interval in Type B

The signed involution (1,5,6,8,2,3,-7,4) has length 22. Its principal
lower interval has 250 elements. The three central ranks have sizes
19, 18, 19. The involution itself gives a separate proof of symmetry.
Appending fixed points gives counterexamples in all ranks at least eight.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor RankColumns

/-- An involution with three transpositions and a single negative fixed point. -/
public def permB8Valley : PermB 8 where
  absPerm := {
    toFun := ![0, 4, 5, 7, 1, 2, 6, 3]
    invFun := ![0, 4, 5, 7, 1, 2, 6, 3]
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl
  }
  isNeg i := decide (i = 6)

public theorem permB8Valley_inv : permB8Valley⁻¹ = permB8Valley := by
  apply PermB.ext
  · ext i
    rfl
  · funext i
    fin_cases i <;> rfl

public theorem isRankSymmetricB_permB8Valley : IsRankSymmetricB permB8Valley :=
  isRankSymmetricB_of_inv_eq permB8Valley_inv

private def wordB8 : CodeB :=
  ([0, 4, 5, 7, 1, 2, 6, 3], [false, false, false, false, false, false, true, false])

private lemma encode_permB8 : encodeB permB8Valley = wordB8 := by
  rw [encodeB, permB8Valley_inv]
  decide +kernel

public def ranksB8Valley : List ℕ :=
  [1, 2, 4, 6, 9, 11, 14, 15, 17, 18, 19, 18, 19, 18, 17, 15, 14, 11, 9, 6, 4, 2, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma count_permB8 :
    (List.range 23).map (fun k ↦ (prunedLengthsB 8 wordB8).countP (fun i ↦ i == k)) =
      ranksB8Valley := by
  decide +kernel

public theorem rank_sequence_permB8Valley :
    (List.range 23).map (fun k ↦ (rankGenLowerB permB8Valley).coeff k) =
      ranksB8Valley.map Nat.cast := by
  rw [← count_permB8, List.map_map]
  apply List.map_congr_left
  intro k _
  simp [Function.comp, prunedLengthsB_coeff, encode_permB8]

public theorem natDegree_permB8Valley : (rankGenLowerB permB8Valley).natDegree = 22 := by
  rw [natDegree_rankGenLowerB, ← lenB_encode, encode_permB8]
  decide +kernel

public theorem card_lowerIntervalB_permB8Valley : (lowerIntervalB permB8Valley).card = 250 := by
  have ht : ((List.range 23).map (fun k ↦ (rankGenLowerB permB8Valley).coeff k)).sum = 250 := by
    rw [rank_sequence_permB8Valley]
    decide +kernel
  have hr : (List.range 23).toFinset = Finset.range 23 := by ext i; simp
  rw [← List.sum_toFinset _ List.nodup_range, hr] at ht
  have he : (rankGenLowerB permB8Valley).eval 1 = 250 := by
    conv_lhs => rw [(rankGenLowerB permB8Valley).as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum, natDegree_permB8Valley]
    simpa only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] using ht
  rw [eval_one_rankGenLowerB] at he
  exact_mod_cast he

set_option maxRecDepth 8192 in
public theorem coeff_permB8Valley (k : ℕ) (hk : k < 23) :
    (rankGenLowerB permB8Valley).coeff k = ((ranksB8Valley[k]?.getD 0 : ℕ) : ℤ) := by
  have h := congrArg (fun l : List ℤ ↦ l[k]?.getD 0) rank_sequence_permB8Valley
  have hlen : k < ranksB8Valley.length := by simpa [ranksB8Valley] using hk
  simpa [hk, hlen] using h

public theorem valley_permB8Valley :
    (rankGenLowerB permB8Valley).coeff 10 = 19 ∧
    (rankGenLowerB permB8Valley).coeff 11 = 18 ∧
    (rankGenLowerB permB8Valley).coeff 12 = 19 := by
  rw [coeff_permB8Valley 10 (by decide), coeff_permB8Valley 11 (by decide),
    coeff_permB8Valley 12 (by decide)]
  decide +kernel

public theorem not_unimodalPoly_rankGenLowerB_permB8Valley :
    ¬ UnimodalPoly (rankGenLowerB permB8Valley) := by
  rintro ⟨m, _, rise, fall⟩
  obtain ⟨h₁₀, h₁₁, h₁₂⟩ := valley_permB8Valley
  by_cases h : 11 ≤ m
  · have := rise (by decide : 10 ≤ 11) h
    omega
  · have := fall (by omega : m ≤ 11) (by decide : 11 ≤ 12)
      (by rw [natDegree_permB8Valley]; decide)
    omega

/-- A signed involution refutes the rank-symmetric unimodality implication. -/
public theorem not_rankSymmetricUnimodalConjectureB_eight :
    ¬ RankSymmetricUnimodalConjectureB 8 :=
  fun h ↦ not_unimodalPoly_rankGenLowerB_permB8Valley
    (h permB8Valley isRankSymmetricB_permB8Valley).2

public theorem exists_rankSymmetric_not_unimodalB_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    ∃ w : PermB n, IsRankSymmetricB w ∧ ¬ UnimodalPoly (rankGenLowerB w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨directSumB permB8Valley (1 : Perm (Fin m)), ?_⟩
  rw [IsRankSymmetricB, rankGenLowerB_directSumB, rankGenLower_one_eq, mul_one]
  exact ⟨isRankSymmetricB_permB8Valley, not_unimodalPoly_rankGenLowerB_permB8Valley⟩

public theorem not_rankSymmetricUnimodalConjectureB_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    ¬ RankSymmetricUnimodalConjectureB n := by
  obtain ⟨w, hs, hu⟩ := exists_rankSymmetric_not_unimodalB_of_ge_eight hn
  exact fun h ↦ hu (h w hs).2

end WeakBruhat
