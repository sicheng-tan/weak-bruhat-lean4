/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedInsertion

/-!
# Deleting one position from the upper word

We work with arbitrary integer upper bounds, so that deletion needs no
relabeling. The ordinary rank polynomial is recovered by using the entries
of the inverse permutation as the bound. The largest absolute value of
a lower element can be positive only at a right-to-left maximum of the
bound. For the negative sign there is a second, independent condition.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open Equiv Polynomial

variable {n : ℕ}

/-- Sum comparisons include the diagonal, encoding the short roots. -/
def Fits (x z : Fin n → ℤ) : Prop :=
  (∀ i j, i < j → x j < x i → z j < z i) ∧
  (∀ i j, x i + x j < 0 → z i + z j < 0)

public theorem fits_iff_weakLEB (u w : PermB n) :
    Fits u⁻¹.entry w⁻¹.entry ↔ u ≤ᴮ w := by
  rw [weakLEB_iff_rootInvSetB]
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨fun i hi ↦ ?_, fun ⟨i,j⟩ hij ↦ ?_, fun ⟨i,j⟩ hij ↦ ?_⟩
    · rw [mem_shortInvSetB] at hi ⊢
      have := hs i i (by omega)
      omega
    · rw [mem_diffInvSetB_mk] at hij ⊢
      exact ⟨hij.1, hd i j hij.1 hij.2⟩
    · rw [mem_sumInvSetB_mk] at hij ⊢
      exact ⟨hij.1, hs i j hij.2⟩
  · rintro ⟨hn, hd, hs⟩
    constructor
    · intro i j hij hh
      exact (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr ⟨hij, hh⟩))).2
    · intro i j hh
      rcases lt_trichotomy i j with h | rfl | h
      · exact (mem_sumInvSetB_mk.mp (hs (mem_sumInvSetB_mk.mpr ⟨h, hh⟩))).2
      · have := mem_shortInvSetB.mp (hn (mem_shortInvSetB.mpr (show u⁻¹.entry i < 0 by omega)))
        omega
      · rw [add_comm]
        exact (mem_sumInvSetB_mk.mp (hs (mem_sumInvSetB_mk.mpr ⟨h, by rwa [add_comm]⟩))).2

/-- Eligibility of position `k` to receive the signed largest entry. -/
def Active (z : Fin (n + 1) → ℤ) (k : Fin (n + 1)) (s : Bool) : Prop :=
  (∀ j, k < j → s = false → z j < z k) ∧
  (∀ j, j < k → s = true → z k < z j) ∧
  (∀ j, s = true → z k + z j < 0)

public theorem fits_insert (z : Fin (n + 1) → ℤ) (k : Fin (n + 1)) (s : Bool) (u : PermB n) :
    Fits (insert k s u).entry z ↔ Active z k s ∧ Fits u.entry (z ∘ k.succAbove) := by
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j h hsg
      apply hd _ _ h
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h.ne'
      have := entry_bounds u i
      simp [hsg]
      omega
    · intro j h hsg
      apply hd _ _ h
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h.ne
      have := entry_bounds u i
      simp [hsg]
      omega
    · intro j hsg
      apply hs
      rcases eq_or_ne j k with rfl | h
      · simp [hsg]
        omega
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      have := entry_bounds u i
      simp [hsg]
      omega
    · intro i j hij hh
      exact hd _ _ (Fin.succAbove_lt_succAbove_iff.mpr hij) (by simpa)
    · intro i j hh
      exact hs _ _ (by simpa)
  · rintro ⟨⟨hp, hn, ha⟩, hd, hs⟩
    constructor
    · intro i j hij hh
      rcases eq_or_ne i k with rfl | h
      · apply hp _ hij
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij.ne'
        have := entry_bounds u a
        cases s <;> simp_all only [entry_at, entry_away, Bool.false_eq_true, ↓reduceIte]; omega
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h
      rcases eq_or_ne j k with rfl | h'
      · apply hn _ hij
        have := entry_bounds u a
        cases s <;> simp_all only [entry_at, entry_away, Bool.false_eq_true, ↓reduceIte]; omega
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h'
      exact hd _ _ (Fin.succAbove_lt_succAbove_iff.mp hij) (by simpa using hh)
    · intro i j hh
      have when_first (a : Fin (n + 1)) (ht : (insert k s u).entry k + (insert k s u).entry a < 0) :
          z k + z a < 0 := by
        apply ha a
        by_contra! hsg
        rcases eq_or_ne a k with rfl | h
        · simp [hsg] at ht
          omega
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h
        have := entry_bounds u b
        simp [hsg] at ht
        omega
      by_cases hi : i = k
      · subst i; exact when_first j hh
      by_cases hj : j = k
      · subst j
        rw [add_comm]
        exact when_first i (by rwa [add_comm])
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hs a b (by simpa using hh)

/-- Rank polynomial below a bound word, which may have gaps in its absolute values. -/
noncomputable def bounded (z : Fin n → ℤ) : Polynomial ℤ := by
  classical
  exact ∑ u : PermB n, if Fits u.entry z then X ^ lengthB u⁻¹ else 0

public theorem bounded_rankGenLowerB (w : PermB n) :
    bounded w⁻¹.entry = rankGenLowerB w := by
  classical
  unfold rankGenLowerB lowerIntervalB
  rw [Finset.sum_filter]
  unfold bounded
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun u ↦ ?_
  simp [fits_iff_weakLEB]

public theorem bounded_zero (z : Fin 0 → ℤ) : bounded z = 1 := by
  classical
  have h : ∀ u : PermB 0, Fits u.entry z := fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hl (u : PermB 0) : lengthB u⁻¹ = 0 := Nat.eq_zero_of_le_zero (lengthB_le_sq _)
  simp [bounded, h, hl, PermB.card_permB]

/-- The signed deletion formula. Each possible position contributes one
or two shifted copies of the same smaller rank polynomial. -/
public theorem bounded_succ (z : Fin (n + 1) → ℤ) [∀ k s, Decidable (Active z k s)] :
    bounded z = ∑ k : Fin (n + 1), ∑ s : Bool,
      if Active z k s then X ^ (if s then n + 1 + k.val else n - k.val) *
        bounded (z ∘ k.succAbove) else 0 := by
  classical
  have hp : bounded z =
      ∑ a : Fin (n + 1) × Bool × PermB n,
        if Fits (equiv n a).entry z then X ^ lengthB (equiv n a)⁻¹ else 0 :=
    (Fintype.sum_equiv (equiv n) _ _ (fun _ ↦ rfl)).symm
  rw [hp]
  simp only [Fintype.sum_prod_type, equiv_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : Active z k s
  · rw [ite_eq_left h, bounded, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [fits_insert, h, true_and, length_insert, pow_add]
    split <;> simp [mul_comm]
  · simp [fits_insert, h]

end WeakBruhat.SignedInsertion
