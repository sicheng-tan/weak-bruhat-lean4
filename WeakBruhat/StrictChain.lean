/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Family24153Mid
public import WeakBruhat.Family24153Master

/-!
# Complete Strict Inclusion Chain for Problems 26(a), 26(b), 26(c)

This file packages the complete, sharp hierarchy of the four permutation classes in
Fan Wei's Problem #26 (European J. Combin. 33 (2012) 572–582):

$$\mathrm{Separable} \;\subsetneq\; \mathbf{26(b)}\;(F \mid [n]!_q) \;\subsetneq\;
  \mathbf{26(c)}\;(\text{cyclotomic product}) \;\subsetneq\; \mathbf{26(a)}\;(\text{rank-symmetric}).$$

Main theorems proved in this file (zero `sorry`, standard axioms only):
* `exists_dividesQFact_not_isSeparable`: **Separable ⊊ 26(b)** for every `n ≥ 5`.
* `exists_isCyclotomicProduct_not_dividesQFact` (from `Family24153Master`): **26(b) ⊊ 26(c)**
  for every `n ≥ 7`.
* `exists_rankSymmetric_not_isCyclotomicProduct` (from `Family24153Mid`): **26(c) ⊊ 26(a)**
  for every `n ≥ 6`.
* `hierarchy_collapse_le_four`: for every `n ≤ 4`, all four classes **collapse** (coincide
  identically on `S_n`), establishing sharpness of the `n = 5` first phase transition.
* `strict_hierarchy_26abc`: unified flagship theorem combining all universal inclusions,
  all three infinite strict separations with exact thresholds, and the `n ≤ 4` collapse.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Sharp Infinite Separation Separable ⊊ 26(b) for ALL `n ≥ 5` -/

private lemma dividesQFact_one (m : ℕ) : DividesQFact (1 : Perm (Fin m)) := by
  have huniv : lowerInterval (1 : Perm (Fin m)) = {1} := by
    ext u
    simp only [mem_lowerInterval, Finset.mem_singleton]
    constructor
    · intro hu
      apply invSet_inj
      have hu' : invSet u ⊆ invSet 1 := hu
      rw [invSet_one] at hu' ⊢
      exact Finset.subset_empty.mp hu'
    · rintro rfl; exact weakLE_refl 1
  have h1 : rankGenLower (1 : Perm (Fin m)) = 1 := by
    simp [rankGenLower, huniv]
  rw [DividesQFact, h1]
  exact one_dvd _

/-- **Sharp Infinite Separation Theorem for Separable ⊊ 26(b)**:
for every `n ≥ 5`, there exists a non-separable permutation `π ∈ S_n` such that
`F(Λ_π, q) ∣ [n]!_q` (witnessed by `24153[1, 1, 1, 1, id_{n-4}]`). -/
public theorem exists_dividesQFact_not_isSeparable {n : ℕ} (hn : 5 ≤ n) :
    ∃ π : Perm (Fin n), DividesQFact π ∧ ¬ IsSeparable π := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  exact ⟨inflate24153Last (1 : Perm (Fin m)),
    dividesQFact_inflate24153Last (dividesQFact_one m),
    not_isSeparable_inflate24153Last (by omega) 1⟩

/-! ## Sharpness: Complete Collapse of all four classes for `n ≤ 4` -/

/-- Any order embedding `Fin k ↪o Fin k` is the identity. -/
private lemma orderEmbedding_fin_eq_id {k : ℕ} (φ : Fin k ↪o Fin k) (i : Fin k) : φ i = i := by
  cases k with
  | zero => exact i.elim0
  | succ k' =>
    have hge : ∀ j : Fin (k' + 1), j.val ≤ (φ j).val := by
      intro j
      induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (φ j.castSucc).val < (φ j.succ).val := φ.strictMono Fin.castSucc_lt_succ
        have hih : j.val ≤ (φ j.castSucc).val := ih
        show j.val + 1 ≤ (φ j.succ).val
        omega
    have hle : ∀ j : Fin (k' + 1), (φ j).val ≤ j.val := by
      intro j
      induction j using Fin.reverseInduction with
      | last =>
        have := (φ (Fin.last k')).isLt
        show (φ (Fin.last k')).val ≤ k'
        omega
      | cast j ih =>
        have hlt : (φ j.castSucc).val < (φ j.succ).val := φ.strictMono Fin.castSucc_lt_succ
        have hih : (φ j.succ).val ≤ j.val + 1 := ih
        show (φ j.castSucc).val ≤ j.val
        omega
    exact Fin.ext (le_antisymm (hle i) (hge i))

/-- Two permutations on `Fin k` inducing the same strict value order are equal. -/
private lemma perm_eq_of_lt_iff {k : ℕ} {σ τ : Perm (Fin k)}
    (h : ∀ a b : Fin k, σ a < σ b ↔ τ a < τ b) : σ = τ := by
  have hmono : StrictMono (fun a : Fin k ↦ σ (τ.symm a)) := by
    intro a b hab
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hab
  let φ : Fin k ↪o Fin k := OrderEmbedding.ofStrictMono (fun a ↦ σ (τ.symm a)) hmono
  apply Equiv.Perm.ext
  intro x
  have hφ := orderEmbedding_fin_eq_id φ (τ x)
  change σ (τ.symm (τ x)) = τ x at hφ
  simpa using hφ

private lemma pattern3142_eq_pattern2413_inv : pattern3142 = pattern2413⁻¹ := by
  apply Equiv.Perm.ext
  intro i
  apply pattern2413.injective
  have hinv : pattern2413 (pattern2413⁻¹ i) = i := pattern2413.apply_symm_apply i
  rw [hinv]
  fin_cases i <;> simp [pattern2413_apply, pattern3142_apply]

/-- For `n ≤ 4`, every rank-symmetric permutation in `S_n` is separable. -/
public theorem isSeparable_of_isRankSymmetric_le_four {n : ℕ} (hn : n ≤ 4)
    {π : Perm (Fin n)} (hrs : IsRankSymmetric π) : IsSeparable π := by
  have hlt3 : ∀ (m : ℕ), m ≤ 3 → ∀ σ : Perm (Fin m), IsSeparable σ := by
    intro m hm σ
    constructor
    · rintro ⟨φ, _⟩
      have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
      have h12 : (φ 1).val < (φ 2).val := φ.strictMono (by decide)
      have h23 : (φ 2).val < (φ 3).val := φ.strictMono (by decide)
      have h3 := (φ 3).isLt
      omega
    · rintro ⟨φ, _⟩
      have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
      have h12 : (φ 1).val < (φ 2).val := φ.strictMono (by decide)
      have h23 : (φ 2).val < (φ 3).val := φ.strictMono (by decide)
      have h3 := (φ 3).isLt
      omega
  by_cases hn3 : n ≤ 3
  · exact hlt3 n hn3 π
  · have hn4 : n = 4 := by omega
    subst hn4
    constructor
    · rintro ⟨φ, hφ⟩
      have hEq : π = pattern2413 := perm_eq_of_lt_iff fun a b ↦ by
        simpa only [orderEmbedding_fin_eq_id φ] using hφ a b
      rw [hEq] at hrs
      exact not_isRankSymmetric_pattern2413 hrs
    · rintro ⟨φ, hφ⟩
      have hEq : π = pattern3142 := perm_eq_of_lt_iff fun a b ↦ by
        simpa only [orderEmbedding_fin_eq_id φ] using hφ a b
      rw [hEq, pattern3142_eq_pattern2413_inv] at hrs
      exact not_isRankSymmetric_pattern2413_inv hrs

/-- **Complete Collapse for `n ≤ 4`**: all four classes (`Separable`, `26(b)`, `26(c)`, `26(a)`)
coincide identically on `S_n` for every `n ≤ 4`. -/
public theorem hierarchy_collapse_le_four {n : ℕ} (hn : n ≤ 4) (π : Perm (Fin n)) :
    (IsSeparable π ↔ DividesQFact π) ∧
    (DividesQFact π ↔ IsCyclotomicProduct (rankGenLower π)) ∧
    (IsCyclotomicProduct (rankGenLower π) ↔ IsRankSymmetric π) := by
  have ⟨h1, h2, h3⟩ := hierarchy_inclusions π
  have hback : IsRankSymmetric π → IsSeparable π := isSeparable_of_isRankSymmetric_le_four hn
  exact ⟨⟨h1, fun h ↦ hback (h3 (h2 h))⟩,
         ⟨h2, fun h ↦ h1 (hback (h3 h))⟩,
         ⟨h3, fun h ↦ h2 (h1 (hback h))⟩⟩

/-! ## Flagship Theorem: Complete Strict Inclusion Chain for Problems 26(a), 26(b), 26(c) -/

/-- **Complete Strict Hierarchy Theorem for Problems 26(a), 26(b), 26(c)**:
1. **Universal inclusions** (all `n`, all `π ∈ S_n`):
   `IsSeparable π → DividesQFact π → IsCyclotomicProduct (rankGenLower π) → IsRankSymmetric π`.
2. **Sharp infinite strict separations** at every link:
   * `Separable ⊊ 26(b)` for every `n ≥ 5`,
   * `26(b) ⊊ 26(c)` for every `n ≥ 7`,
   * `26(c) ⊊ 26(a)` for every `n ≥ 6`.
3. **Complete collapse** for every `n ≤ 4`. -/
public theorem strict_hierarchy_26abc :
    (∀ (n : ℕ) (π : Perm (Fin n)),
      (IsSeparable π → DividesQFact π) ∧
      (DividesQFact π → IsCyclotomicProduct (rankGenLower π)) ∧
      (IsCyclotomicProduct (rankGenLower π) → IsRankSymmetric π)) ∧
    (∀ n : ℕ, 5 ≤ n → ∃ π : Perm (Fin n), DividesQFact π ∧ ¬ IsSeparable π) ∧
    (∀ n : ℕ, 7 ≤ n → ∃ π : Perm (Fin n), IsCyclotomicProduct (rankGenLower π) ∧ ¬ DividesQFact π) ∧
    (∀ n : ℕ, 6 ≤ n → ∃ π : Perm (Fin n), IsRankSymmetric π ∧ ¬ IsCyclotomicProduct (rankGenLower π)) ∧
    (∀ (n : ℕ), n ≤ 4 → ∀ π : Perm (Fin n),
      (IsSeparable π ↔ DividesQFact π) ∧
      (DividesQFact π ↔ IsCyclotomicProduct (rankGenLower π)) ∧
      (IsCyclotomicProduct (rankGenLower π) ↔ IsRankSymmetric π)) :=
  ⟨fun _ π ↦ hierarchy_inclusions π,
   fun _ hn ↦ exists_dividesQFact_not_isSeparable hn,
   fun _ hn ↦ exists_isCyclotomicProduct_not_dividesQFact hn,
   fun _ hn ↦ exists_rankSymmetric_not_isCyclotomicProduct hn,
   fun _ hn π ↦ hierarchy_collapse_le_four hn π⟩

end WeakBruhat
