/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.UnimodalSix
public import WeakBruhat.PrefixWords

/-!
# Rank lists from prefix constraints in Type B

Keep the comparisons between pairs of positive entries where the upper
word is increasing. This is a necessary condition on the absolute values
of every lower word. It can be checked before the word is complete.
-/

@[expose] public section

namespace WeakBruhat.RankColumns

open Equiv Polynomial

variable {n : ℕ}

def edgesB (n : ℕ) (z : CodeB) :=
  (pairs n).filter fun p ↦ !(z.2[p.1.val]?.getD false || z.2[p.2.val]?.getD false ||
    hitA z.1 p)

def prefixB (n : ℕ) (z : CodeB) (pre : List ℕ) : Bool :=
  (edgesB n z).all fun p ↦ decide (pre.length ≤ p.2.val) || !(hitA pre p)

lemma prefixB_append (n : ℕ) (z : CodeB) (pre rest : List ℕ) :
    prefixB n z (pre ++ rest) = true → prefixB n z pre = true := by
  intro h
  apply List.all_eq_true.mpr
  intro p hp
  have hh := List.all_eq_true.mp h p hp
  have hlt : p.1.val < p.2.val := mem_pairs.mp (List.mem_filter.mp hp).1
  by_cases he : pre.length ≤ p.2.val
  · simp [he]
  have h1 : p.1.val < pre.length := by omega
  have h2 : p.2.val < pre.length := by omega
  have h3 : ¬ pre.length + rest.length ≤ p.2.val := by omega
  simpa [hitA, h3, he, List.getElem?_append_left h1, List.getElem?_append_left h2] using hh

lemma prefixB_of_below {x z : CodeB} (h : below (rootsB n) hitB x z = true) :
    (prefixB n z x.1 && signAllows n z x.2) = true := by
  have hh := allowed h
  rw [Bool.and_eq_true] at hh ⊢
  obtain ⟨ha, hs⟩ := hh
  refine ⟨List.all_eq_true.mpr ?_, hs⟩
  intro p hp
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
  have hd := List.all_eq_true.mp ha p hm
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at ht
  simp [ht.1.1, ht.1.2, ht.2] at hd
  simp [hd]

/-- Pruned candidate list. No comparison against an unassigned position
is made, so extending a prefix can never fix a failed comparison. -/
def prunedB (n : ℕ) (z : CodeB) : List CodeB :=
  (extend (prefixB n z) n [] (List.range n)).product
    ((signs n).filter (signAllows n z))

def prunedLengthsB (n : ℕ) (z : CodeB) : List ℕ :=
  ((prunedB n z).filter (fun x ↦ below (rootsB n) hitB x z)).map (lenB n)

public theorem prunedLengthsB_coeff (w : PermB n) (k : ℕ) :
    (rankGenLowerB w).coeff k =
      ((prunedLengthsB n (encodeB w)).countP (fun i ↦ i == k) : ℤ) := by
  let ws := (allWords n).product (signs n)
  have size : ws.length = Fintype.card (PermB n) := by
    refine (List.length_product (allWords n) (signs n)).trans ?_
    rw [allWords_length, signs_length, PermB.card_permB]
  have mem : ∀ u : PermB n, encodeB u ∈ ws := by
    intro u
    exact List.mem_product.mpr ⟨mem_allWords (word_mem _), mem_signs _⟩
  have hf : (prunedB n (encodeB w)).filter (fun x ↦ below (rootsB n) hitB x (encodeB w)) =
      ws.filter (fun x ↦ below (rootsB n) hitB x (encodeB w)) := by
    rw [prunedB, extend_filter (prefixB_append n (encodeB w)), filter_product, List.filter_filter]
    congr 1
    funext x
    cases h : below (rootsB n) hitB x (encodeB w) with
    | false => simp
    | true => simpa only [Bool.true_and] using prefixB_of_below h
  rw [prunedLengthsB, hf, List.countP_map, List.countP_filter,
    countP_eq_card encodeB encodeB_injective mem size, coeff_rankGenLowerB]
  congr 2
  ext u
  simp [below_B_iff, lenB_encode, mem_lowerIntervalB, and_comm]

end WeakBruhat.RankColumns
