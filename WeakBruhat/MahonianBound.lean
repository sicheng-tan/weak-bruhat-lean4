/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumBatches

/-!
# Bounding every row by the ranks of the full symmetric group

A lower interval is a subset of the longest element's interval. Checking
the coefficients of a single q-factorial therefore suffices to bound
every digit. The larger evaluation base in this check is justified by
the order of the whole group before any sharper bound is used.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion

open Equiv Polynomial FlagMajor

variable {n : ℕ}

private theorem rankGenUpper_reversePerm (b : ℕ) :
    rankGenUpper (reversePerm : Perm (Fin b)) = 1 := by
  have hu : upperInterval (reversePerm : Perm (Fin b)) = {reversePerm} := by
    ext u
    simp only [mem_upperInterval, Finset.mem_singleton]
    exact ⟨fun h => weakLE_antisymm (weakLE_reversePerm u) h, fun h => h ▸ weakLE_refl _⟩
  rw [rankGenUpper, hu, Finset.sum_singleton]
  simp

private theorem isSeparable_reversePerm (b : ℕ) :
    WeakBruhat.IsSeparable (reversePerm : Perm (Fin b)) := by
  have hno : ∀ {τ : Perm (Fin 4)}, τ = pattern2413 ∨ τ = pattern3142 →
      ¬ContainsPattern (reversePerm : Perm (Fin b)) τ := by
    intro τ hτ ⟨φ, hφ⟩
    have hm : ∀ {x y : Fin 4}, x < y → φ x < φ y := fun hxy => φ.strictMono hxy
    have hrev : ∀ x y : Fin b, (reversePerm x < reversePerm y) ↔ y < x := by
      intro x y
      simp only [Fin.lt_def, reversePerm_apply, Fin.val_rev]
      omega
    rcases hτ with rfl | rfl
    · have h01 : (reversePerm (φ 0) < reversePerm (φ 1)) ↔ (pattern2413 0 < pattern2413 1) :=
        hφ 0 1
      have hp01 : pattern2413 0 < pattern2413 1 := by decide
      have hφ01 : φ 0 < φ 1 := hm (by decide : (0 : Fin 4) < 1)
      rw [hrev] at h01
      have h10 : φ 1 < φ 0 := h01.mpr hp01
      exact lt_asymm hφ01 h10
    · have h02 : (reversePerm (φ 0) < reversePerm (φ 2)) ↔ (pattern3142 0 < pattern3142 2) :=
        hφ 0 2
      have hp02 : pattern3142 0 < pattern3142 2 := by decide
      have hφ02 : φ 0 < φ 2 := hm (by decide : (0 : Fin 4) < 2)
      rw [hrev] at h02
      have h20 : φ 2 < φ 0 := h02.mpr hp02
      exact lt_asymm hφ02 h20
  exact ⟨hno (Or.inl rfl), hno (Or.inr rfl)⟩

private theorem rankGenLower_reversePerm (b : ℕ) :
    rankGenLower (reversePerm : Perm (Fin b)) = qFact b := by
  have h := rankGen_mul_eq_qFact_of_separable (isSeparable_reversePerm b)
  rwa [rankGenUpper_reversePerm, mul_one] at h

lemma le_longest (p : Perm (Fin n)) (k : ℕ) :
    (rankGenLower p).coeff k ≤ (rankGenLower (reversePerm : Perm (Fin n))).coeff k := by
  rw [coeff_rankGenLower, coeff_rankGenLower]
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro u hu
  exact Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr (weakLE_reversePerm u),
    (Finset.mem_filter.mp hu).2⟩

def geometric (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => geometric r m + r^m

def qFactorial (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => qFactorial r m * geometric r (m+1)

lemma geometric_eq (r m : ℕ) : (geometric r m : ℤ) = (qInt m).eval (r : ℤ) := by
  induction m with
  | zero => simp [geometric, qInt]
  | succ m ih =>
    have h : qInt (m+1) = qInt m + X ^ m := Finset.sum_range_succ _ _
    rw [geometric, Nat.cast_add, Nat.cast_pow, ih, h, eval_add, eval_pow, eval_X]

lemma qFactorial_eq (r m : ℕ) : (qFactorial r m : ℤ) = (qFact m).eval (r : ℤ) := by
  induction m with
  | zero => simp [qFactorial, qFact]
  | succ m ih =>
    rw [qFactorial, Nat.cast_mul, ih, geometric_eq, qFact, eval_mul]

def coeffTest (n m : ℕ) : Bool :=
  let r := n.factorial + 1
  let v := qFactorial r n
  (List.range (n.choose 2 + 1)).all fun k ↦ decide (v / r^k % r < m)

theorem coeffTest_sound {m : ℕ} (hm : 0 < m) (ht : coeffTest n m = true)
    (p : Perm (Fin n)) (k : ℕ) : (rankGenLower p).coeff k < (m : ℤ) := by
  let w := (reversePerm : Perm (Fin n))
  let r := n.factorial + 1
  have hb (j : ℕ) : (rankGenLower w).coeff j < (r : ℤ) := by
    rw [coeff_rankGenLower]
    have h := Finset.card_le_univ ((lowerInterval w).filter (fun u ↦ length u = j))
    rw [Fintype.card_perm, Fintype.card_fin] at h
    exact_mod_cast Nat.lt_succ_of_le h
  have he : (qFactorial r n : ℤ) = (rankGenLower w).eval (r : ℤ) := by
    rw [qFactorial_eq, rankGenLower_reversePerm]
  apply lt_of_le_of_lt (le_longest p k)
  by_cases hk : k ≤ n.choose 2
  · rw [← SignedInsertion.coeff_eq_nat_div_mod (by unfold r; omega : 0 < r)
      (nonnegPoly_rankGenLower w) hb he k]
    have hh := List.all_eq_true.mp ht k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact_mod_cast of_decide_eq_true hh
  · rw [coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_rankGenLower]
      exact (length_le_choose_two _).trans_lt (not_le.mp hk))]
    exact_mod_cast hm

theorem small_ten : Small 10 := by
  intro p
  constructor
  · rw [natDegree_rankGenLower]
    exact (length_le_choose_two p).trans (by decide)
  · rw [← show ((2^22 : ℕ) : ℤ) = (2 : ℤ)^22 by decide]
    exact coeffTest_sound (n := 10) (m := 2^22) (by decide) (by decide +kernel) p

theorem small_eleven : Small 11 := by
  intro p
  constructor
  · rw [natDegree_rankGenLower]
    exact (length_le_choose_two p).trans (by decide)
  · rw [← show ((2^22 : ℕ) : ℤ) = (2 : ℤ)^22 by decide]
    exact coeffTest_sound (n := 11) (m := 2^22) (by decide) (by decide +kernel) p

end WeakBruhat.MinimumInsertion
