/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import WeakBruhat.RankGen
public import WeakBruhat.Separable

/-!
# Open problems and certified refutations on weak Bruhat rank symmetry (#26)

Source: F. Wei, *Product decompositions of the symmetric group induced by separable
permutations*, European J. Combin. 33 (2012) 572–582.

This file provides:
1. **Certified sufficient families** for rank symmetry of `Λ_π = [id, π]_R`:
   * all separable permutations (`separable_implies_rankSymmetric`),
   * all involutions (`involution_implies_rankSymmetric`),
   * all reverse-complement involutions (`rcInvolution_implies_rankSymmetric`),
   * closure under direct sum `⊕` and skew sum `⊖`.
2. **Certified structural refutations / no-go theorems** (zero `sorry`):
   * `exists_nonseparable_rankSymmetric_of_five` (witness `35142`),
   * `rankSymmetric_not_hereditary` (witness `24153` contains `2413`, ruling out any
     classical pattern-avoidance characterization of Problem 26(a)),
   * `not_dividesQFact_iff_separable_of_five` (witness `24153` is non-separable yet
     `F(Λ_{24153}, q) ∣ [5]!_q`, refuting the naive `DividesQFact ↔ IsSeparable` strawman).
3. **Clean statements of genuinely open / next-milestone problems**:
   * `SplittingCharacterization` (`F(Λ_π) F(V_π) = [n]! ↔ IsSeparable π`, Gaetz–Gao 2020 in Type A),
   * `RankSymmetricUnimodalConjecture` and `AllLowerIntervalUnimodalConjecture`,
   * proper `IsCyclotomicProduct` definition for Problem 26(c).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-! ## Certified sufficient families for Problem 26(a) -/

/-- All separable permutations are rank-symmetric (Wei 2012, Corollary 3.11). -/
public theorem separable_implies_rankSymmetric :
    ∀ π : Perm (Fin n), IsSeparable π → IsRankSymmetric π :=
  fun _ h ↦ isRankSymmetric_of_separable h

/-- Sanity alias kept for backwards compatibility. -/
public theorem conjecture_separable_subset (n : ℕ) :
    ∀ π : Perm (Fin n), IsSeparable π → IsRankSymmetric π :=
  separable_implies_rankSymmetric

/-- All involutions (`π⁻¹ = π`) are rank-symmetric via the anti-isomorphism `u ↦ π⁻¹ * u`. -/
public theorem involution_implies_rankSymmetric :
    ∀ π : Perm (Fin n), π⁻¹ = π → IsRankSymmetric π :=
  fun _ h ↦ isRankSymmetric_of_inv_eq h

/-- All reverse-complement involutions (`π⁻¹ = w₀ * π * w₀`) are rank-symmetric. -/
public theorem rcInvolution_implies_rankSymmetric :
    ∀ π : Perm (Fin n), π⁻¹ = reversePerm * π * reversePerm → IsRankSymmetric π :=
  fun _ h ↦ isRankSymmetric_of_inv_eq_conj_reversePerm h

/-- Rank symmetry is closed under direct sum `α ⊕ β`. -/
public theorem directSum_rankSymmetric {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsRankSymmetric α) (hβ : IsRankSymmetric β) :
    IsRankSymmetric (directSumPerm α β) :=
  isRankSymmetric_directSumPerm hα hβ

/-- Rank symmetry is closed under skew sum `α ⊖ β`. -/
public theorem skewSum_rankSymmetric {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsRankSymmetric α) (hβ : IsRankSymmetric β) :
    IsRankSymmetric (skewSumPerm α β) :=
  isRankSymmetric_skewSumPerm hα hβ

/-- **Cancellation construction (direct sum)**: for ANY permutation `τ` (even non-rank-symmetric!),
`τ ⊕ τ⁻¹` is ALWAYS rank-symmetric because `F(Λ_{τ ⊕ τ⁻¹}) = F(Λ_τ) * F(Λ_τ).reverse`. -/
public theorem directSum_inv_rankSymmetric {m : ℕ} (τ : Perm (Fin m)) :
    IsRankSymmetric (directSumPerm τ τ⁻¹) := by
  rw [IsRankSymmetric, palindromicPoly_iff_reverse, rankGenLower_directSumPerm,
    reverse_mul_of_domain, rankGenLower_reverse, rankGenLower_reverse, inv_inv, mul_comm]

/-- **Cancellation construction (skew sum)**: for ANY permutation `τ`,
`τ ⊖ τ⁻¹` is ALWAYS rank-symmetric. -/
public theorem skewSum_inv_rankSymmetric {m : ℕ} (τ : Perm (Fin m)) :
    IsRankSymmetric (skewSumPerm τ τ⁻¹) := by
  rw [IsRankSymmetric, palindromicPoly_iff_reverse, rankGenLower_skewSumPerm,
    reverse_mul_of_domain, reverse_mul_of_domain,
    (palindromicPoly_iff_reverse _).mp (palindromicPoly_qBinom m m),
    rankGenLower_reverse, rankGenLower_reverse, inv_inv]
  ring

/-! ## Concrete witnesses and certified refutations -/

/-- Helper to build an explicit permutation on `Fin k` from two inverse one-line vectors. -/
public def mkPerm {k : ℕ} (f g : Fin k → Fin k)
    (hfg : ∀ i : Fin k, g (f i) = i) (hgf : ∀ i : Fin k, f (g i) = i) : Perm (Fin k) :=
  ⟨f, g, hfg, hgf⟩

/-- Fast decidable verification of `invSet π = s` for concrete permutations. -/
private lemma invSet_eq_of_decide {k : ℕ} (π : Perm (Fin k)) (s : Finset (Fin k × Fin k))
    (h : ∀ p : Fin k × Fin k,
      decide (p.1.val < p.2.val ∧ (π.symm p.1).val > (π.symm p.2).val) = decide (p ∈ s)) :
    invSet π = s := by
  ext p
  rw [invSet, Finset.mem_filter]
  have hp := h p
  simp only [Finset.mem_univ, true_and, hp, decide_eq_true_eq]

/-- Concrete permutation `35142` (`![2, 4, 0, 3, 1]`), an involution containing `2413`. -/
public def perm35142 : Perm (Fin 5) :=
  mkPerm ![2, 4, 0, 3, 1] ![2, 4, 0, 3, 1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

/-- Concrete permutation `24153` (`![1, 3, 0, 4, 2]`), a reverse-complement involution
containing `2413` whose `F(Λ_π, q) = (1 + q)^2 (1 + q^2)` divides `[5]!_q`. -/
public def perm24153 : Perm (Fin 5) :=
  mkPerm ![1, 3, 0, 4, 2] ![2, 0, 4, 1, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

public lemma isRankSymmetric_perm35142 : IsRankSymmetric perm35142 := by
  apply isRankSymmetric_of_inv_eq
  ext i
  fin_cases i <;> rfl

public lemma not_isSeparable_perm35142 : ¬ IsSeparable perm35142 := by
  intro h
  exact h.1 (containsPattern_2413_of_indices
    (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))

/-- Non-separable rank-symmetric permutations exist at `n = 5`. -/
public def ExistsNonseparableRankSymmetric (n : ℕ) : Prop :=
  ∃ π : Perm (Fin n), IsRankSymmetric π ∧ ¬ IsSeparable π

public theorem exists_nonseparable_rankSymmetric_of_five :
    ExistsNonseparableRankSymmetric 5 :=
  ⟨perm35142, isRankSymmetric_perm35142, not_isSeparable_perm35142⟩

public lemma isRankSymmetric_perm24153 : IsRankSymmetric perm24153 := by
  apply isRankSymmetric_of_inv_eq_conj_reversePerm
  ext i
  fin_cases i <;> rfl

public lemma containsPattern_perm24153_2413 : ContainsPattern perm24153 pattern2413 :=
  containsPattern_2413_of_indices
    (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 4)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

public lemma not_isSeparable_perm24153 : ¬ IsSeparable perm24153 :=
  fun h ↦ h.1 containsPattern_perm24153_2413

/-- Computable `Fin 4` realization of `pattern2413`. -/
private def perm2413 : Perm (Fin 4) :=
  mkPerm ![1, 3, 0, 2] ![2, 0, 3, 1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private lemma perm2413_eq_pattern2413 : perm2413 = pattern2413 := by
  ext i
  fin_cases i <;> simp [perm2413, mkPerm, pattern2413_apply]

/-- Explicit length of `pattern2413`: `ℓ(2413) = 3`. -/
private lemma length_pattern2413 : length pattern2413 = 3 := by
  rw [← perm2413_eq_pattern2413]
  have hinv : invSet perm2413 = {(0, 1), (0, 3), (2, 3)} :=
    invSet_eq_of_decide _ _ (by decide)
  rw [length, hinv]
  decide

/-- The permutation `2413` is **not** rank-symmetric:
`F(Λ_{2413}, q) = 1 + 2q + q^2 + q^3` has `[q^1] = 2 ≠ 1 = [q^2]`. -/
public theorem not_isRankSymmetric_pattern2413 : ¬ IsRankSymmetric pattern2413 := by
  intro hsym
  have hdeg : (rankGenLower pattern2413).natDegree = 3 := by
    rw [natDegree_rankGenLower, length_pattern2413]
  have heq : (rankGenLower pattern2413).coeff 1 = (rankGenLower pattern2413).coeff 2 := by
    have := hsym 1 (by omega)
    simpa [hdeg] using this
  rw [coeff_rankGenLower, coeff_rankGenLower] at heq
  let s₀ : Perm (Fin 4) := mkPerm ![1, 0, 2, 3] ![1, 0, 2, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let s₂ : Perm (Fin 4) := mkPerm ![0, 1, 3, 2] ![0, 1, 3, 2]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let u₀ : Perm (Fin 4) := mkPerm ![1, 0, 3, 2] ![1, 0, 3, 2]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  have hs₀_inv : invSet s₀ = {(0, 1)} := invSet_eq_of_decide _ _ (by decide)
  have hs₂_inv : invSet s₂ = {(2, 3)} := invSet_eq_of_decide _ _ (by decide)
  have hu₀_inv : invSet u₀ = {(0, 1), (2, 3)} := invSet_eq_of_decide _ _ (by decide)
  have h2413_inv : invSet pattern2413 = {(0, 1), (0, 3), (2, 3)} := by
    rw [← perm2413_eq_pattern2413]
    exact invSet_eq_of_decide _ _ (by decide)
  have hcard1 : 2 ≤ ((lowerInterval pattern2413).filter fun u ↦ length u = 1).card := by
    have hsub : ({s₀, s₂} : Finset (Perm (Fin 4))) ⊆
        (lowerInterval pattern2413).filter fun u ↦ length u = 1 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter, mem_lowerInterval]
      rcases hu with rfl | rfl
      · refine ⟨?_, by rw [length, hs₀_inv]; decide⟩
        rw [WeakLE, hs₀_inv, h2413_inv]; decide
      · refine ⟨?_, by rw [length, hs₂_inv]; decide⟩
        rw [WeakLE, hs₂_inv, h2413_inv]; decide
    have hne : s₀ ≠ s₂ := by
      intro h; have := congrArg (fun f : Perm (Fin 4) ↦ f 0) h; simp [s₀, s₂, mkPerm] at this
    calc 2 = ({s₀, s₂} : Finset (Perm (Fin 4))).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcard2 : ((lowerInterval pattern2413).filter fun u ↦ length u = 2).card ≤ 1 := by
    have hsub : (lowerInterval pattern2413).filter (fun u ↦ length u = 2) ⊆ {u₀} := by
      intro u hu
      simp only [Finset.mem_filter, mem_lowerInterval, Finset.mem_singleton] at hu ⊢
      have hsub_inv : invSet u ⊆ {(0, 1), (0, 3), (2, 3)} := by
        simpa [WeakLE, h2413_inv] using hu.1
      have h03_not : ((0 : Fin 4), (3 : Fin 4)) ∉ invSet u := by
        intro h03
        have h30 : u.symm 3 < u.symm 0 := (mem_invSet_mk.mp h03).2
        have h02_not : ((0 : Fin 4), (2 : Fin 4)) ∉ invSet u := fun h ↦ by
          have := hsub_inv h; simp at this
        have h13_not : ((1 : Fin 4), (3 : Fin 4)) ∉ invSet u := fun h ↦ by
          have := hsub_inv h; simp at this
        have h02 : u.symm 0 < u.symm 2 := by
          have hle : u.symm 0 ≤ u.symm 2 := not_lt.mp fun hlt ↦
            h02_not (mem_invSet_mk.mpr ⟨by decide, hlt⟩)
          exact lt_of_le_of_ne hle (u.symm.injective.ne (by decide))
        have h13 : u.symm 1 < u.symm 3 := by
          have hle : u.symm 1 ≤ u.symm 3 := not_lt.mp fun hlt ↦
            h13_not (mem_invSet_mk.mpr ⟨by decide, hlt⟩)
          exact lt_of_le_of_ne hle (u.symm.injective.ne (by decide))
        have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ invSet u :=
          mem_invSet_mk.mpr ⟨by decide, lt_trans h13 h30⟩
        have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ invSet u :=
          mem_invSet_mk.mpr ⟨by decide, lt_trans h30 h02⟩
        have hge3 : 3 ≤ length u := by
          have h3sub : ({((0 : Fin 4), (1 : Fin 4)), (0, 3), (2, 3)} : Finset (Fin 4 × Fin 4)) ⊆
              invSet u := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> assumption
          calc 3 = ({((0 : Fin 4), (1 : Fin 4)), (0, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).card := by
                decide
            _ ≤ (invSet u).card := Finset.card_le_card h3sub
        have : length u = 2 := hu.2
        omega
      have hsub2 : invSet u ⊆ invSet u₀ := by
        intro p hp
        have hp3 := hsub_inv hp
        rw [hu₀_inv]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp3 ⊢
        rcases hp3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hp h03_not
        · exact Or.inr rfl
      have hcard_u0 : (invSet u₀).card = 2 := by rw [hu₀_inv]; decide
      have heq_inv : invSet u = invSet u₀ :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_u0]; exact le_of_eq hu.2.symm)
      exact invSet_inj heq_inv
    calc ((lowerInterval pattern2413).filter fun u ↦ length u = 2).card
        ≤ ({u₀} : Finset (Perm (Fin 4))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton u₀
  omega

/-- **No-go theorem (non-heredity)**: rank symmetry of lower weak Bruhat intervals is **not**
hereditary under classical pattern containment (`24153` is rank-symmetric and contains `2413`,
which is not). Consequently, Problem 26(a) admits no classical pattern-avoidance characterization. -/
public theorem rankSymmetric_not_hereditary :
    ∃ (σ : Perm (Fin 5)) (τ : Perm (Fin 4)),
      IsRankSymmetric σ ∧ ContainsPattern σ τ ∧ ¬ IsRankSymmetric τ :=
  ⟨perm24153, pattern2413, isRankSymmetric_perm24153,
    containsPattern_perm24153_2413, not_isRankSymmetric_pattern2413⟩

/-- `pattern2413⁻¹ = 3142` is also not rank-symmetric. -/
public theorem not_isRankSymmetric_pattern2413_inv : ¬ IsRankSymmetric pattern2413⁻¹ := by
  intro h
  apply not_isRankSymmetric_pattern2413
  rw [isRankSymmetric_iff_rankGenLower_inv] at h ⊢
  rw [inv_inv] at h
  exact h.symm

/-- **No-go theorem (non-closure on direct-sum summands at `n = 8`)**:
`2413 ⊕ 3142 ∈ S_8` is rank-symmetric even though NEITHER summand is rank-symmetric. -/
public theorem not_isRankSymmetric_directSum_downward_closed :
    ∃ (α β : Perm (Fin 4)),
      IsRankSymmetric (directSumPerm α β) ∧ ¬ IsRankSymmetric α ∧ ¬ IsRankSymmetric β :=
  ⟨pattern2413, pattern2413⁻¹, directSum_inv_rankSymmetric pattern2413,
    not_isRankSymmetric_pattern2413, not_isRankSymmetric_pattern2413_inv⟩

/-- **No-go theorem (non-closure on skew-sum summands at `n = 8`)**:
`2413 ⊖ 3142 ∈ S_8` is rank-symmetric even though NEITHER summand is rank-symmetric. -/
public theorem not_isRankSymmetric_skewSum_downward_closed :
    ∃ (α β : Perm (Fin 4)),
      IsRankSymmetric (skewSumPerm α β) ∧ ¬ IsRankSymmetric α ∧ ¬ IsRankSymmetric β :=
  ⟨pattern2413, pattern2413⁻¹, skewSum_inv_rankSymmetric pattern2413,
    not_isRankSymmetric_pattern2413, not_isRankSymmetric_pattern2413_inv⟩

/-! ## Problem 26(b): divisibility by `[n]!_q` and certified refutation of strawman -/

/-- `F(Λ_π, q)` divides `[n]!_q` in `ℤ[q]`. -/
public def DividesQFact (π : Perm (Fin n)) : Prop :=
  ∃ q : Polynomial ℤ, qFact n = rankGenLower π * q

public theorem dividesQFact_of_separable {π : Perm (Fin n)} (h : IsSeparable π) :
    DividesQFact π :=
  rankGenLower_dvd_qFact_of_separable h

/-- Exact rank generating function of the non-separable permutation `24153`:
`F(Λ_{24153}, q) = 1 + 2q + 2q^2 + 2q^3 + q^4`. -/
public theorem rankGenLower_perm24153 :
    rankGenLower perm24153 =
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have hinv24153 : invSet perm24153 = {(0, 1), (0, 3), (2, 3), (2, 4)} :=
    invSet_eq_of_decide _ _ (by decide)
  let p0 : Perm (Fin 5) := 1
  let p1 : Perm (Fin 5) := mkPerm ![0, 1, 3, 2, 4] ![0, 1, 3, 2, 4]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p2 : Perm (Fin 5) := mkPerm ![1, 0, 2, 3, 4] ![1, 0, 2, 3, 4]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p3 : Perm (Fin 5) := mkPerm ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p4 : Perm (Fin 5) := mkPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p5 : Perm (Fin 5) := mkPerm ![1, 0, 3, 4, 2] ![1, 0, 4, 2, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p6 : Perm (Fin 5) := mkPerm ![1, 3, 0, 2, 4] ![2, 0, 3, 1, 4]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  let p7 : Perm (Fin 5) := perm24153
  have hi0 : invSet p0 = ∅ := invSet_one
  have hi1 : invSet p1 = {(2, 3)} := invSet_eq_of_decide _ _ (by decide)
  have hi2 : invSet p2 = {(0, 1)} := invSet_eq_of_decide _ _ (by decide)
  have hi3 : invSet p3 = {(2, 3), (2, 4)} := invSet_eq_of_decide _ _ (by decide)
  have hi4 : invSet p4 = {(0, 1), (2, 3)} := invSet_eq_of_decide _ _ (by decide)
  have hi5 : invSet p5 = {(0, 1), (2, 3), (2, 4)} := invSet_eq_of_decide _ _ (by decide)
  have hi6 : invSet p6 = {(0, 1), (0, 3), (2, 3)} := invSet_eq_of_decide _ _ (by decide)
  have hi7 : invSet p7 = {(0, 1), (0, 3), (2, 3), (2, 4)} := hinv24153
  have hlow : lowerInterval perm24153 = {p0, p1, p2, p3, p4, p5, p6, p7} := by
    ext u
    rw [mem_lowerInterval]
    constructor
    · intro hu
      have hsub : invSet u ⊆ {(0, 1), (0, 3), (2, 3), (2, 4)} := by
        simpa [WeakLE, hinv24153] using hu
      have h03_imp : ((0 : Fin 5), (3 : Fin 5)) ∈ invSet u →
          ((0 : Fin 5), (1 : Fin 5)) ∈ invSet u ∧ ((2 : Fin 5), (3 : Fin 5)) ∈ invSet u := by
        intro h03
        have h30 : u.symm 3 < u.symm 0 := (mem_invSet_mk.mp h03).2
        have h02 : u.symm 0 < u.symm 2 := by
          have hnot : ((0 : Fin 5), (2 : Fin 5)) ∉ invSet u := fun h ↦ by
            have := hsub h; simp at this
          have hle : u.symm 0 ≤ u.symm 2 := not_lt.mp fun hlt ↦
            hnot (mem_invSet_mk.mpr ⟨by decide, hlt⟩)
          exact lt_of_le_of_ne hle (u.symm.injective.ne (by decide))
        have h13 : u.symm 1 < u.symm 3 := by
          have hnot : ((1 : Fin 5), (3 : Fin 5)) ∉ invSet u := fun h ↦ by
            have := hsub h; simp at this
          have hle : u.symm 1 ≤ u.symm 3 := not_lt.mp fun hlt ↦
            hnot (mem_invSet_mk.mpr ⟨by decide, hlt⟩)
          exact lt_of_le_of_ne hle (u.symm.injective.ne (by decide))
        exact ⟨mem_invSet_mk.mpr ⟨by decide, lt_trans h13 h30⟩,
          mem_invSet_mk.mpr ⟨by decide, lt_trans h30 h02⟩⟩
      have h24_imp : ((2 : Fin 5), (4 : Fin 5)) ∈ invSet u →
          ((2 : Fin 5), (3 : Fin 5)) ∈ invSet u := by
        intro h24
        have h42 : u.symm 4 < u.symm 2 := (mem_invSet_mk.mp h24).2
        have h34 : u.symm 3 < u.symm 4 := by
          have hnot : ((3 : Fin 5), (4 : Fin 5)) ∉ invSet u := fun h ↦ by
            have := hsub h; simp at this
          have hle : u.symm 3 ≤ u.symm 4 := not_lt.mp fun hlt ↦
            hnot (mem_invSet_mk.mpr ⟨by decide, hlt⟩)
          exact lt_of_le_of_ne hle (u.symm.injective.ne (by decide))
        exact mem_invSet_mk.mpr ⟨by decide, lt_trans h34 h42⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h01 : ((0 : Fin 5), (1 : Fin 5)) ∈ invSet u <;>
        by_cases h03 : ((0 : Fin 5), (3 : Fin 5)) ∈ invSet u <;>
        by_cases h23 : ((2 : Fin 5), (3 : Fin 5)) ∈ invSet u <;>
        by_cases h24 : ((2 : Fin 5), (4 : Fin 5)) ∈ invSet u
      · right; right; right; right; right; right; right
        exact invSet_inj (by
          rw [hi7]; ext p; constructor
          · exact fun hp ↦ hsub hp
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> assumption)
      · right; right; right; right; right; right; left
        exact invSet_inj (by
          rw [hi6]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hp h24
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
      · exact absurd (h03_imp h03).2 h23
      · exact absurd (h03_imp h03).2 h23
      · right; right; right; right; right; left
        exact invSet_inj (by
          rw [hi5]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hp h03
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
      · right; right; right; right; left
        exact invSet_inj (by
          rw [hi4]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hp h03
            · exact Or.inr rfl
            · exact absurd hp h24
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> assumption)
      · exact absurd (h24_imp h24) h23
      · right; right; left
        exact invSet_inj (by
          rw [hi2]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd hp h03
            · exact absurd hp h23
            · exact absurd hp h24
          · intro hp; simp only [Finset.mem_singleton] at hp; subst hp; exact h01)
      · exact absurd (h03_imp h03).1 h01
      · exact absurd (h03_imp h03).1 h01
      · exact absurd (h03_imp h03).1 h01
      · exact absurd (h03_imp h03).1 h01
      · right; right; right; left
        exact invSet_inj (by
          rw [hi3]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact absurd hp h01
            · exact absurd hp h03
            · exact Or.inl rfl
            · exact Or.inr rfl
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> assumption)
      · right; left
        exact invSet_inj (by
          rw [hi1]; ext p; constructor
          · intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact absurd hp h01
            · exact absurd hp h03
            · rfl
            · exact absurd hp h24
          · intro hp; simp only [Finset.mem_singleton] at hp; subst hp; exact h23)
      · exact absurd (h24_imp h24) h23
      · left
        exact invSet_inj (by
          rw [hi0]; ext p; simp only [Finset.notMem_empty, iff_false]
          intro hp; have := hsub hp; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl <;> contradiction)
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [WeakLE, hi0, hinv24153]; decide
      · rw [WeakLE, hi1, hinv24153]; decide
      · rw [WeakLE, hi2, hinv24153]; decide
      · rw [WeakLE, hi3, hinv24153]; decide
      · rw [WeakLE, hi4, hinv24153]; decide
      · rw [WeakLE, hi5, hinv24153]; decide
      · rw [WeakLE, hi6, hinv24153]; decide
      · exact weakLE_refl perm24153
  have hlen0 : length p0 = 0 := by rw [length, hi0]; decide
  have hlen1 : length p1 = 1 := by rw [length, hi1]; decide
  have hlen2 : length p2 = 1 := by rw [length, hi2]; decide
  have hlen3 : length p3 = 2 := by rw [length, hi3]; decide
  have hlen4 : length p4 = 2 := by rw [length, hi4]; decide
  have hlen5 : length p5 = 3 := by rw [length, hi5]; decide
  have hlen6 : length p6 = 3 := by rw [length, hi6]; decide
  have hlen7 : length p7 = 4 := by rw [length, hi7]; decide
  have hne : ∀ (x y : Perm (Fin 5)), invSet x ≠ invSet y → x ≠ y :=
    fun _ _ h heq ↦ h (by rw [heq])
  have hm0 : p0 ∉ ({p1, p2, p3, p4, p5, p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi0, hi1]; decide), hne _ _ (by rw [hi0, hi2]; decide),
      hne _ _ (by rw [hi0, hi3]; decide), hne _ _ (by rw [hi0, hi4]; decide),
      hne _ _ (by rw [hi0, hi5]; decide), hne _ _ (by rw [hi0, hi6]; decide),
      hne _ _ (by rw [hi0, hi7]; decide)⟩
  have hm1 : p1 ∉ ({p2, p3, p4, p5, p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi1, hi2]; decide), hne _ _ (by rw [hi1, hi3]; decide),
      hne _ _ (by rw [hi1, hi4]; decide), hne _ _ (by rw [hi1, hi5]; decide),
      hne _ _ (by rw [hi1, hi6]; decide), hne _ _ (by rw [hi1, hi7]; decide)⟩
  have hm2 : p2 ∉ ({p3, p4, p5, p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi2, hi3]; decide), hne _ _ (by rw [hi2, hi4]; decide),
      hne _ _ (by rw [hi2, hi5]; decide), hne _ _ (by rw [hi2, hi6]; decide),
      hne _ _ (by rw [hi2, hi7]; decide)⟩
  have hm3 : p3 ∉ ({p4, p5, p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi3, hi4]; decide), hne _ _ (by rw [hi3, hi5]; decide),
      hne _ _ (by rw [hi3, hi6]; decide), hne _ _ (by rw [hi3, hi7]; decide)⟩
  have hm4 : p4 ∉ ({p5, p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi4, hi5]; decide), hne _ _ (by rw [hi4, hi6]; decide),
      hne _ _ (by rw [hi4, hi7]; decide)⟩
  have hm5 : p5 ∉ ({p6, p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by rw [hi5, hi6]; decide), hne _ _ (by rw [hi5, hi7]; decide)⟩
  have hm6 : p6 ∉ ({p7} : Finset (Perm (Fin 5))) := by
    simp only [Finset.mem_singleton]
    exact hne _ _ (by rw [hi6, hi7]; decide)
  rw [rankGenLower, hlow, Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
    Finset.sum_insert hm3, Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_insert hm6,
    Finset.sum_singleton, hlen0, hlen1, hlen2, hlen3, hlen4, hlen5, hlen6, hlen7]
  ring

/-- `F(Λ_{24153}, q)` divides `[5]!_q` even though `24153` is NOT separable. -/
public theorem dividesQFact_perm24153 : DividesQFact perm24153 := by
  refine ⟨qInt 3 * qInt 5, ?_⟩
  rw [rankGenLower_perm24153]
  simp only [qFact, qInt, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **Certified refutation of the strawman `DividesQFact ↔ IsSeparable` conjecture at `n = 5`**. -/
public theorem not_dividesQFact_iff_separable_of_five :
    ¬ (∀ π : Perm (Fin 5), IsRankSymmetric π → (DividesQFact π ↔ IsSeparable π)) := by
  intro h
  exact not_isSeparable_perm24153 ((h perm24153 isRankSymmetric_perm24153).mp dividesQFact_perm24153)

/-! ## Problem 26(c) and clean statements of open / next-milestone problems -/

/-- A polynomial `p ∈ ℤ[X]` is a product of cyclotomic polynomials `Φ_d(X)` (`d ≥ 2`). -/
public def IsCyclotomicProduct (p : Polynomial ℤ) : Prop :=
  ∃ s : Multiset ℕ, (∀ d ∈ s, 2 ≤ d) ∧ p = (s.map fun d ↦ Polynomial.cyclotomic d ℤ).prod

/-- **Gaetz–Gao (2020) splitting characterization in Type A**:
the product decomposition `F(Λ_π, q) F(V_π, q) = [n]!_q` holds if and only if `π` is separable.
(The `←` direction is proved in `RankGen.lean` as `rankGen_mul_eq_qFact_of_separable`;
the `→` direction is the next major Type A formalization milestone.) -/
public def SplittingCharacterization (n : ℕ) : Prop :=
  ∀ π : Perm (Fin n), rankGenLower π * rankGenUpper π = qFact n ↔ IsSeparable π

/-- **Open unimodality question for rank-symmetric weak lower intervals**
(computationally verified for all `n ≤ 8`, 10,728 rank-symmetric permutations in `S_8`). -/
public def RankSymmetricUnimodalConjecture (n : ℕ) : Prop :=
  ∀ π : Perm (Fin n), IsRankSymmetric π → IsRankSymmetricUnimodal π

/-- **Stronger unimodality question for all weak lower intervals**
(computationally verified for all `n ≤ 7`, 5,040 permutations in `S_7`). -/
public def AllLowerIntervalUnimodalConjecture (n : ℕ) : Prop :=
  ∀ π : Perm (Fin n), UnimodalPoly (rankGenLower π)

end WeakBruhat
