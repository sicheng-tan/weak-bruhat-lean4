/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedRecurrence

/-!
# Relabeling signed bounds

Only the signs and the relative order of absolute values matter. We use a
mixed-radix index for memoization. The proof needs invariance of the index
under standardization, but does not rely on a claim about its range or
absence of collisions. Each table entry used is verified independently.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open Equiv Polynomial

variable {n : ℕ} {z y : Fin n → ℤ}

def Distinct (z : Fin n → ℤ) : Prop :=
  Function.Injective fun i ↦ (z i).natAbs

def SameShape (z y : Fin n → ℤ) : Prop :=
  (∀ i, z i < 0 ↔ y i < 0) ∧
  (∀ i j, (z i).natAbs < (z j).natAbs ↔ (y i).natAbs < (y j).natAbs)

lemma SameShape.fits (h : SameShape z y) (x : Fin n → ℤ) :
    Fits x z ↔ Fits x y := by
  have he (i j : Fin n) : (z i < z j ↔ y i < y j) ∧
      (z i + z j < 0 ↔ y i + y j < 0) := by
    have := h.1 i
    have hj := h.1 j
    have hij := h.2 i j
    have hji := h.2 j i
    omega
  simp only [Fits, (he _ _).1, (he _ _).2]

theorem SameShape.bounded_eq (h : SameShape z y) : bounded z = bounded y := by
  classical
  simp only [bounded, h.fits]

def before (z : Fin n → ℤ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (z j).natAbs < (z i).natAbs

lemma before_lt (z : Fin n → ℤ) (i : Fin n) : (before z i).card < n := by
  have ht : before z i ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    have hi := h (Finset.mem_univ i)
    simp [before] at hi
  simpa using Finset.card_lt_card ht

lemma before_strict {i j : Fin n} (h : (z i).natAbs < (z j).natAbs) :
    (before z i).card < (before z j).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
  · intro hs
    have hi := hs (show i ∈ before z j from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [before] at hi

theorem Distinct.standardize (hz : Distinct z) : ∃ u : PermB n, SameShape z u.entry := by
  let r : Fin n → Fin n := fun i ↦ ⟨(before z i).card, before_lt z i⟩
  have hc (i j : Fin n) : (z i).natAbs < (z j).natAbs ↔ (r i).val < (r j).val := by
    refine ⟨fun h ↦ before_strict h, fun h ↦ ?_⟩
    rcases lt_trichotomy (z i).natAbs (z j).natAbs with hlt | he | hgt
    · exact hlt
    · exact absurd h (by rw [hz he]; exact lt_irrefl _)
    · exact absurd h (not_lt.mpr (le_of_lt (before_strict hgt)))
  have hi : Function.Injective r := by
    intro i j he
    apply hz
    exact le_antisymm (not_lt.mp fun h ↦ (hc j i |>.mp h).ne (congrArg Fin.val he.symm))
      (not_lt.mp fun h ↦ (hc i j |>.mp h).ne (congrArg Fin.val he))
  let u : PermB n := ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi),
    fun i ↦ decide (z i < 0)⟩
  refine ⟨u, ?_, ?_⟩
  · intro i
    simp [PermB.entry, u]
    split <;> omega
  · have hu (i : Fin n) : (u.entry i).natAbs = (r i).val + 1 := by
      simp [PermB.entry, u]
      split <;> omega
    intro i j
    simpa only [hu, Nat.add_lt_add_iff_right] using hc i j

lemma Distinct.erase {z : Fin (n + 1) → ℤ} (hz : Distinct z) (k : Fin (n + 1)) :
    Distinct (z ∘ k.succAbove) :=
  fun _ _ h ↦ Fin.succAbove_right_injective (hz h)

/-- Index by relative order of the absolute values, first digit least significant. -/
def index : List ℕ → ℕ
  | [] => 0
  | a :: as => (as.length + 1) * index as + as.countP (fun b ↦ decide (b < a))

def signCode : List ℤ → ℕ
  | [] => 0
  | a :: as => 2 * signCode as + (decide (a < 0)).toNat

/-- All choices of signs for the same absolute permutation are consecutive. -/
def key (xs : List ℤ) : ℕ := index (xs.map Int.natAbs) * 2^xs.length + signCode xs

theorem index_of_rel {a b : Fin n → ℕ}
    (h : ∀ i j, a i < a j ↔ b i < b j) : index (List.ofFn a) = index (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (a := fun i ↦ a i.succ) (b := fun i ↦ b i.succ) (fun i j ↦ h _ _)
    rw [List.ofFn_succ, List.ofFn_succ (f := b), index, index, ht]
    simp only [List.ofFn_eq_map, List.length_map, List.countP_map, Function.comp_def, h]

theorem SameShape.key_eq (h : SameShape z y) : key (List.ofFn z) = key (List.ofFn y) := by
  have hs : signCode (List.ofFn z) = signCode (List.ofFn y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht : SameShape (fun i : Fin n ↦ z i.succ) (fun i ↦ y i.succ) :=
        ⟨fun i ↦ h.1 _, fun i j ↦ h.2 _ _⟩
      rw [List.ofFn_succ, List.ofFn_succ (f := y), signCode, signCode, ih ht]
      simp only [h.1]
  have he : index (List.ofFn (Int.natAbs ∘ z)) = index (List.ofFn (Int.natAbs ∘ y)) :=
    index_of_rel h.2
  simp only [key, hs, List.length_ofFn, List.map_ofFn, he]

end WeakBruhat.SignedInsertion
