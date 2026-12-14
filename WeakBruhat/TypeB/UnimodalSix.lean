/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.RankTable
public import WeakBruhat.TypeB.UnimodalRefutation

/-!
# A nonunimodal principal weak interval in Type B rank six

The inverse word is (3,4,6,1,-5,2). Its only negative position is the
fifth. Every element below it can only have a negative entry there,
and its absolute permutation must preserve all the comparisons between
positive entries of the upper word. These two independent restrictions
make it possible to compute the full list of ranks without constructing
the group of order 46080 in the kernel.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

namespace RankColumns

variable {n : ℕ}

def signAllows (n : ℕ) (z : CodeB) (s : List Bool) : Bool :=
  (List.finRange n).all fun i ↦ !(s[i.val]?.getD false) || z.2[i.val]?.getD false

def absAllows (n : ℕ) (z : CodeB) (x : List ℕ) : Bool :=
  (pairs n).all fun p ↦ z.2[p.1.val]?.getD false || z.2[p.2.val]?.getD false ||
    !(hitA x p) || hitA z.1 p

private lemma short_hit (x : CodeB) (i : Fin n) :
    hitB x (Sum.inl i) = x.2[i.val]?.getD false := by
  cases h : x.2[i.val]?.getD false <;> simp [hitB, entryB, h] <;> omega

lemma allowed {x z : CodeB} (h : below (rootsB n) hitB x z = true) :
    (absAllows n z x.1 && signAllows n z x.2) = true := by
  have hs : ∀ i : Fin n, x.2[i.val]?.getD false = true → z.2[i.val]?.getD false = true := by
    intro i
    rw [← short_hit, ← short_hit]
    exact below_iff.mp h _ (by simp [rootsB])
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    have hd : hitB x (Sum.inr (Sum.inl p)) = true →
        hitB z (Sum.inr (Sum.inl p)) = true :=
      below_iff.mp h _ (by simp [rootsB, mem_pairs.mp hp])
    by_cases h₁ : z.2[p.1.val]?.getD false = true
    · simp [h₁]
    by_cases h₂ : z.2[p.2.val]?.getD false = true
    · simp [h₂]
    have h₃ := mt (hs p.1) h₁
    have h₄ := mt (hs p.2) h₂
    simp [hitB, entryB, h₁, h₂, h₃, h₄] at hd
    simp [h₁, h₂, hitA]
    omega
  · apply List.all_eq_true.mpr
    intro i _
    by_cases hx : x.2[i.val]?.getD false = true
    · simp [hs i hx]
    · simp [hx]

lemma filter_product {α β : Type} (xs : List α) (ys : List β) (p : α → Bool)
    (q : β → Bool) :
    (xs.filter p).product (ys.filter q) =
      (xs.product ys).filter (fun z ↦ p z.1 && q z.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have pc (xs : List α) (ys : List β) :
        (x :: xs).product ys = ys.map (fun y ↦ (x,y)) ++ xs.product ys := rfl
    cases h : p x <;>
      simp [pc, List.filter_map, h, Function.comp_def, ih]

/-- Candidates are computed independently for the signs and the unsigned word. -/
def candidatesB (n : ℕ) (z : CodeB) : List CodeB :=
  ((words n).filter (absAllows n z)).product ((signs n).filter (signAllows n z))

/-- An explicit list of the lengths of all lower elements, with multiplicity. -/
def lowerLengthsB (n : ℕ) (z : CodeB) : List ℕ :=
  ((candidatesB n z).filter (fun x ↦ below (rootsB n) hitB x z)).map (lenB n)

public theorem lowerLengthsB_coeff (w : PermB n) (k : ℕ) :
    (rankGenLowerB w).coeff k =
      ((lowerLengthsB n (encodeB w)).countP (fun i ↦ i == k) : ℤ) := by
  have size : (wordsB n).length = Fintype.card (PermB n) := by
    refine (List.length_product (words n) (signs n)).trans ?_
    rw [words_length, signs_length, PermB.card_permB]
  have hf : (candidatesB n (encodeB w)).filter (fun x ↦ below (rootsB n) hitB x (encodeB w)) =
      (wordsB n).filter (fun x ↦ below (rootsB n) hitB x (encodeB w)) := by
    rw [candidatesB, filter_product, List.filter_filter, wordsB]
    congr 1
    funext x
    cases h : below (rootsB n) hitB x (encodeB w) with
    | false => simp
    | true => simpa only [Bool.true_and] using allowed h
  rw [lowerLengthsB, hf, List.countP_map, List.countP_filter,
    countP_eq_card encodeB encodeB_injective encodeB_mem size, coeff_rankGenLowerB]
  congr 2
  ext u
  simp [below_B_iff, lenB_encode, mem_lowerIntervalB, and_comm]

end RankColumns

/-- Its inverse has signed one-line notation (3,4,6,1,-5,2). -/
public def permB6Inv : PermB 6 where
  absPerm := {
    toFun := ![2, 3, 5, 0, 4, 1]
    invFun := ![3, 5, 0, 1, 4, 2]
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl
  }
  isNeg i := decide (i = 4)

/-- The signed permutation (4,6,1,2,-5,3) of length 15. -/
public def permB6 : PermB 6 := permB6Inv⁻¹

open RankColumns

private def wordB6 : CodeB := ([2, 3, 5, 0, 4, 1], [false, false, false, false, true, false])

private lemma encode_permB6 : encodeB permB6 = wordB6 := by
  rw [encodeB, permB6, inv_inv]
  decide +kernel

/-- The full rank sequence, indexed from zero. -/
public def ranksB6 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9, 8, 9, 8, 7, 5, 4, 2, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma count_permB6 :
    (List.range 16).map (fun k ↦ (lowerLengthsB 6 wordB6).countP (fun i ↦ i == k)) = ranksB6 := by
  decide +kernel

public theorem rank_sequence_permB6 :
    (List.range 16).map (fun k ↦ (rankGenLowerB permB6).coeff k) = ranksB6.map Nat.cast := by
  rw [← count_permB6, List.map_map]
  apply List.map_congr_left
  intro k _
  simp [Function.comp, lowerLengthsB_coeff, encode_permB6]

public theorem natDegree_permB6 : (rankGenLowerB permB6).natDegree = 15 := by
  rw [natDegree_rankGenLowerB, ← lenB_encode, encode_permB6]
  decide +kernel

/-- The six-letter witness has just 85 elements below it. -/
public theorem card_lowerIntervalB_permB6 : (lowerIntervalB permB6).card = 85 := by
  have ht : ((List.range 16).map (fun k ↦ (rankGenLowerB permB6).coeff k)).sum = 85 := by
    rw [rank_sequence_permB6]
    decide +kernel
  have hr : (List.range 16).toFinset = Finset.range 16 := by ext i; simp
  rw [← List.sum_toFinset _ List.nodup_range, hr] at ht
  have he : (rankGenLowerB permB6).eval 1 = 85 := by
    conv_lhs => rw [(rankGenLowerB permB6).as_sum_range_C_mul_X_pow]
    rw [eval_finsetSum, natDegree_permB6]
    simpa only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] using ht
  rw [eval_one_rankGenLowerB] at he
  exact_mod_cast he

public theorem coeff_permB6 (k : ℕ) (hk : k < 16) :
    (rankGenLowerB permB6).coeff k = ((ranksB6[k]?.getD 0 : ℕ) : ℤ) := by
  have h := congrArg (fun l : List ℤ ↦ l[k]?.getD 0) rank_sequence_permB6
  have hlen : k < ranksB6.length := hk
  simpa [hk, hlen] using h

public theorem valley_permB6 :
    (rankGenLowerB permB6).coeff 7 = 9 ∧
    (rankGenLowerB permB6).coeff 8 = 8 ∧
    (rankGenLowerB permB6).coeff 9 = 9 := by
  rw [coeff_permB6 7 (by decide), coeff_permB6 8 (by decide), coeff_permB6 9 (by decide)]
  decide +kernel

public theorem not_unimodalPoly_rankGenLowerB_permB6 :
    ¬ UnimodalPoly (rankGenLowerB permB6) := by
  rintro ⟨m, _, rise, fall⟩
  obtain ⟨h₇, h₈, h₉⟩ := valley_permB6
  by_cases h : 8 ≤ m
  · have := rise (by decide : 7 ≤ 8) h
    omega
  · have := fall (by omega : m ≤ 8) (by decide : 8 ≤ 9) (by rw [natDegree_permB6]; decide)
    omega

public theorem not_isRankSymmetricB_permB6 : ¬ IsRankSymmetricB permB6 := by
  intro h
  have he := h 7 (by rw [natDegree_permB6]; decide)
  rw [natDegree_permB6, show 15 - 7 = 8 by decide] at he
  obtain ⟨h₇, h₈, _⟩ := valley_permB6
  omega

public theorem not_allLowerIntervalUnimodalConjectureB_6 :
    ¬ AllLowerIntervalUnimodalConjectureB 6 :=
  fun h ↦ not_unimodalPoly_rankGenLowerB_permB6 (h permB6)

/-- Appending fixed points preserves the counterexample in every larger rank. -/
public theorem not_allLowerIntervalUnimodalConjectureB_of_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ¬ AllLowerIntervalUnimodalConjectureB n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro h
  have hw := h (directSumB permB6 (1 : Perm (Fin m)))
  rw [rankGenLowerB_directSumB, rankGenLower_one_eq, mul_one] at hw
  exact not_unimodalPoly_rankGenLowerB_permB6 hw

end WeakBruhat
