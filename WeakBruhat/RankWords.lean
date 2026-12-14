/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.PolyUnimodal
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation
public import WeakBruhat.Conjecture
public import Mathlib.Data.List.FinRange

/-!
# Enumerating words and checking blocks

The rank certificates use both ordinary and signed words. Membership and
injectivity give completeness of the list used to count the explicit
counterexamples. The recursive checks only require coverage.
-/

@[expose] public section

namespace WeakBruhat.RankColumns

open Equiv

variable {α ρ : Type}

/-- Split the computation to avoid keeping thousands of long prefixes
in the kernel's reduction cache. The last block can have any length. -/
def batches : ℕ → List α → List (List α)
  | 0, xs => [xs]
  | _ + 1, [] => []
  | n + 1, x :: xs => (x :: xs.take 63) :: batches n (xs.drop 63)

theorem split_all {xs : List α} {p : α → Bool} (k : ℕ)
    (h : (xs.take k).all p = true) (t : (xs.drop k).all p = true) : xs.all p = true := by
  have ht : (xs.take k ++ xs.drop k).all p = true := by rw [List.all_append, h, t]; rfl
  rwa [List.take_append_drop] at ht

def below (roots : List ρ) (inv : α → ρ → Bool) (y x : α) : Bool :=
  roots.all fun r ↦ !inv y r || inv x r

/-- The Boolean order test is inclusion on the indicated list of roots. -/
theorem below_iff {roots : List ρ} {inv : α → ρ → Bool} {y x : α} :
    below roots inv y x = true ↔ ∀ r ∈ roots, inv y r = true → inv x r = true := by
  rw [below, List.all_eq_true]
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_
  cases inv y r <;> simp

theorem countP_eq_card {G : Type} [Fintype G] {xs : List α} (enc : G → α)
    (inj : Function.Injective enc) (mem : ∀ g, enc g ∈ xs)
    (size : xs.length = Fintype.card G) (p : α → Bool) :
    xs.countP p = (Finset.univ.filter fun g ↦ p (enc g) = true).card := by
  classical
  have hcard : (Finset.univ.image enc).card = xs.length := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, size]
  have heq : Finset.univ.image enc = xs.toFinset := by
    apply Finset.eq_of_subset_of_card_le _ (hcard.symm ▸ xs.toFinset_card_le)
    exact Finset.image_subset_iff.mpr fun g _ ↦ List.mem_toFinset.mpr (mem g)
  rw [heq] at hcard
  have hn : xs.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (xs : Multiset α))).mp hcard
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter, ← heq, Finset.filter_image, Finset.card_image_of_injective _ inj]

variable {n : ℕ}

/-- The words of all permutations, with values numbered from zero. -/
def words (n : ℕ) := (List.range n).permutations'

def word (v : Perm (Fin n)) := List.ofFn (fun i ↦ (v i).val)

theorem word_mem (v : Perm (Fin n)) : word v ∈ words n := by
  apply List.mem_permutations'.mpr
  rw [List.perm_ext_iff_of_nodup _ List.nodup_range]
  · intro a
    rw [word, List.mem_ofFn, List.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (v i).isLt,
      fun ha ↦ ⟨v.symm ⟨a, ha⟩, by simp⟩⟩
  · exact List.nodup_ofFn.mpr (fun _ _ h ↦ v.injective (Fin.ext h))

theorem words_length (n : ℕ) : (words n).length = n.factorial := by
  unfold words
  rw [← (List.permutations_perm_permutations' _).length_eq,
    List.length_permutations, List.length_range]

theorem word_val (v : Perm (Fin n)) (i : Fin n) :
    (word v)[i.val]?.getD 0 = (v i).val := by
  simp [word, i.isLt]

theorem word_injective : Function.Injective (word (n := n)) := by
  intro x y h
  ext i
  rw [← word_val, ← word_val, h]

/-- Positions indexing positive roots of Type A. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter fun p ↦ decide (p.1 < p.2)

@[simp] lemma mem_pairs {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp [pairs]

lemma pairs_nodup (n : ℕ) : (pairs n).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

def hitA (x : List ℕ) (p : Fin n × Fin n) : Bool :=
  decide (x[p.2.val]?.getD 0 < x[p.1.val]?.getD 0)

end WeakBruhat.RankColumns
