/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.RankWords
public import WeakBruhat.Intervals

/-!
# A certified table of Type B weak intervals

The three groups of columns correspond to the short, difference and sum
roots. A row records the absolute permutation and the signs of the inverse.
-/

@[expose] public section

namespace WeakBruhat.RankColumns

open Equiv Polynomial FlagMajor

variable {n : ℕ}

def signs : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (signs m).map (false :: ·) ++ (signs m).map (true :: ·)

lemma mem_signs (f : Fin n → Bool) : List.ofFn f ∈ signs n := by
  induction n with
  | zero => simp [signs]
  | succ n ih =>
    rw [List.ofFn_succ, signs, List.mem_append]
    cases f 0
    · exact Or.inl (List.mem_map_of_mem (ih _))
    · exact Or.inr (List.mem_map_of_mem (ih _))

lemma signs_length (n : ℕ) : (signs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signs, ih, pow_succ, mul_two]

abbrev CodeB := List ℕ × List Bool

def wordsB (n : ℕ) := (words n).product (signs n)

def encodeB (w : PermB n) : CodeB :=
  (word w⁻¹.absPerm, List.ofFn w⁻¹.isNeg)

lemma encodeB_mem (w : PermB n) : encodeB w ∈ wordsB n :=
  List.mem_product.mpr ⟨word_mem _, mem_signs _⟩

lemma encodeB_injective : Function.Injective (encodeB (n := n)) := by
  intro u w h
  have h' : u⁻¹ = w⁻¹ := by
    refine PermB.ext (word_injective (congrArg Prod.fst h)) ?_
    have hn : List.ofFn u⁻¹.isNeg = List.ofFn w⁻¹.isNeg := congrArg Prod.snd h
    funext i
    simpa [i.isLt] using congrArg (fun v : List Bool ↦ v[i.val]?.getD false) hn
  exact inv_injective h'

def entryB (x : CodeB) (i : Fin n) : ℤ :=
  let a : ℤ := (x.1[i.val]?.getD 0 : ℤ) + 1
  if x.2[i.val]?.getD false then -a else a

@[simp] lemma entryB_encode (w : PermB n) (i : Fin n) :
    entryB (encodeB w) i = w⁻¹.entry i := by
  simp [entryB, encodeB, word_val, i.isLt, PermB.entry]

abbrev RootB (n : ℕ) := Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n))

def rootsB (n : ℕ) : List (RootB n) :=
  (List.finRange n).map Sum.inl ++ (pairs n).map (fun p ↦ Sum.inr (Sum.inl p)) ++
    (pairs n).map (fun p ↦ Sum.inr (Sum.inr p))

def hitB (x : CodeB) : RootB n → Bool
  | .inl i => decide (entryB x i < 0)
  | .inr (.inl p) => decide (entryB x p.2 < entryB x p.1)
  | .inr (.inr p) => decide (entryB x p.1 + entryB x p.2 < 0)

def lenB (n : ℕ) (x : CodeB) : ℕ := (rootsB n).countP (hitB x)

lemma lenB_encode (w : PermB n) : lenB n (encodeB w) = lengthB w := by
  simp only [lenB, rootsB, List.countP_append, List.countP_map, lengthB]
  simp only [List.countP_eq_length_filter]
  congr 1
  · congr 1
    · rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1
      ext i
      simp [Function.comp_def, hitB]
    · rw [← List.toFinset_card_of_nodup ((pairs_nodup n).filter _)]
      congr 1
      ext p
      simp [Function.comp_def, hitB]
  · rw [← List.toFinset_card_of_nodup ((pairs_nodup n).filter _)]
    congr 1
    ext p
    simp [Function.comp_def, hitB]

lemma below_B_iff {u w : PermB n} :
    below (rootsB n) hitB (encodeB u) (encodeB w) = true ↔ u ≤ᴮ w := by
  rw [below_iff, weakLEB_iff_rootInvSetB]
  simp only [rootsB, List.forall_mem_append, List.forall_mem_map, List.mem_finRange, mem_pairs,
    hitB, entryB_encode, decide_eq_true_eq, forall_const, Finset.subset_iff,
    mem_shortInvSetB, mem_diffInvSetB, mem_sumInvSetB, and_imp]
  constructor
  · rintro ⟨⟨hs, hd⟩, hp⟩
    exact ⟨hs, fun p h₁ h₂ ↦ ⟨h₁, hd p h₁ h₂⟩, fun p h₁ h₂ ↦ ⟨h₁, hp p h₁ h₂⟩⟩
  · rintro ⟨hs, hd, hp⟩
    exact ⟨⟨hs, fun p h₁ h₂ ↦ (@hd p h₁ h₂).2⟩, fun p h₁ h₂ ↦ (@hp p h₁ h₂).2⟩

end WeakBruhat.RankColumns
