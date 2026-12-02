/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import WeakBruhat.PolyUnimodal
public import WeakBruhat.WeakOrder
public import WeakBruhat.Separable

/-!
# Rank generating functions of weak Bruhat intervals

For `π ∈ S_n`:
* `rankGenLower π = F(Λ_π, q) = ∑_{u ≤ᵂ π} q^{ℓ(u)}`
* `rankGenUpper π = F(V_π, q) = ∑_{π ≤ᵂ u} q^{ℓ(u) - ℓ(π)}`

Main theorems proved in this file (with zero `sorry`):
* `rankGenLower_reverse`: `(rankGenLower π).reverse = rankGenLower π⁻¹`
* `isRankSymmetric_iff_rankGenLower_inv`: `IsRankSymmetric π ↔ rankGenLower π = rankGenLower π⁻¹`
* `isRankSymmetric_of_inv_eq` & `isRankSymmetric_of_inv_eq_conj_reversePerm`:
  every involution and reverse-complement involution is rank-symmetric.
* `rankGenUpper_eq_reverse_mul_reversePerm`: `F(V_π, q) = (F(Λ_{π w₀}, q)).reverse`
* `rankGenLower_directSumPerm` & `rankGenLower_skewSumPerm`:
  `F(Λ_{α ⊕ β}, q) = F(Λ_α, q) F(Λ_β, q)` and
  `F(Λ_{α ⊖ β}, q) = qBinom a b * F(Λ_α, q) * F(Λ_β, q)`.
* **Fan Wei's theorem (`rankGen_mul_eq_qFact_of_separable`)**:
  if `π` is separable, then `F(Λ_π, q) * F(V_π, q) = [n]!_q`, `IsRankSymmetric π`, and
  `F(Λ_π, q) ∣ [n]!_q`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-- Rank generating function of the lower weak interval `Λ_π = [id, π]`. -/
public noncomputable def rankGenLower (π : Perm (Fin n)) : Polynomial ℤ :=
  ∑ u ∈ lowerInterval π, Polynomial.X ^ length u

/-- Shifted rank generating function of the upper weak interval `V_π = [π, w₀]`:
`F(V_π, q) = ∑_{π ≤ᵂ u} q^{ℓ(u) - ℓ(π)}`. -/
public noncomputable def rankGenUpper (π : Perm (Fin n)) : Polynomial ℤ :=
  ∑ u ∈ upperInterval π, Polynomial.X ^ (length u - length π)

/-- `π` is rank-symmetric if `F(Λ_π, q)` is palindromic. -/
public def IsRankSymmetric (π : Perm (Fin n)) : Prop :=
  PalindromicPoly (rankGenLower π)

/-- Optional stronger property used in the paper's discussion: also unimodal. -/
public def IsRankSymmetricUnimodal (π : Perm (Fin n)) : Prop :=
  SymmetricUnimodalPoly (rankGenLower π)

/-- `q`-integer `[m]_q = 1 + X + ⋯ + X^{m-1}`. -/
public noncomputable def qInt (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ i

/-- `q`-factorial `[n]!_q`. -/
public noncomputable def qFact : ℕ → Polynomial ℤ
  | 0 => 1
  | m + 1 => qFact m * qInt (m + 1)

/-! ## Basic coefficient, degree, and symmetry identities -/

public lemma coeff_rankGenLower (π : Perm (Fin n)) (k : ℕ) :
    (rankGenLower π).coeff k =
      ((lowerInterval π).filter fun u ↦ length u = k).card := by
  classical
  rw [rankGenLower, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← Finset.sum_filter (p := fun u ↦ k = length u)]
  have hfilter : (lowerInterval π).filter (fun u ↦ k = length u) =
      (lowerInterval π).filter (fun u ↦ length u = k) := by
    ext u; simp [eq_comm]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]

public lemma natDegree_rankGenLower (π : Perm (Fin n)) :
    (rankGenLower π).natDegree = length π := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_rankGenLower]
    suffices h : (lowerInterval π).filter (fun u ↦ length u = k) = ∅ by simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro u hu hlen
    have hle : length u ≤ length π := length_mono (mem_lowerInterval.mp hu)
    omega
  · rw [coeff_rankGenLower]
    have hmem : π ∈ (lowerInterval π).filter (fun u ↦ length u = length π) := by
      simp [mem_lowerInterval, weakLE_refl]
    have hpos : 0 < ((lowerInterval π).filter (fun u ↦ length u = length π)).card :=
      Finset.card_pos.mpr ⟨π, hmem⟩
    omega

/-- **Canonical reversal identity**: `(F(Λ_π, q)).reverse = F(Λ_{π⁻¹}, q)`. -/
public theorem rankGenLower_reverse (π : Perm (Fin n)) :
    (rankGenLower π).reverse = rankGenLower π⁻¹ := by
  ext k
  rw [coeff_reverse, natDegree_rankGenLower]
  by_cases hk : k ≤ length π
  · rw [revAt_le hk, coeff_rankGenLower, coeff_rankGenLower]
    congr 1
    refine Finset.card_bij (fun u _ ↦ π⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, mem_lowerInterval] at hu ⊢
      refine ⟨inv_mul_weakLE_inv hu.1, ?_⟩
      rw [length_inv_mul_of_weakLE hu.1, hu.2]
      omega
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      simp only [Finset.mem_filter, mem_lowerInterval] at hv
      have hv' : π * v ≤ᵂ π := by
        simpa using inv_mul_weakLE_inv hv.1
      refine ⟨π * v, ?_, by simp⟩
      simp only [Finset.mem_filter, mem_lowerInterval]
      refine ⟨hv', ?_⟩
      have hlen : length (π * v) = length π⁻¹ - length v := by
        simpa using length_inv_mul_of_weakLE hv.1
      rw [hlen, length_inv, hv.2]
  · have hgt : length π < k := Nat.lt_of_not_le hk
    rw [revAt_eq_self_of_lt hgt]
    have h1 : (rankGenLower π).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLower]; exact hgt)
    have h2 : (rankGenLower π⁻¹).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLower, length_inv]; exact hgt)
    rw [h1, h2]

/-- **Exact reformulation of Problem 26(a)**:
`Λ_π` is rank-symmetric iff `F(Λ_π, q) = F(Λ_{π⁻¹}, q)`. -/
public theorem isRankSymmetric_iff_rankGenLower_inv (π : Perm (Fin n)) :
    IsRankSymmetric π ↔ rankGenLower π = rankGenLower π⁻¹ := by
  rw [IsRankSymmetric, palindromicPoly_iff_reverse, rankGenLower_reverse, eq_comm]

/-- Every involution (`π⁻¹ = π`) has a rank-symmetric lower weak Bruhat interval. -/
public theorem isRankSymmetric_of_inv_eq {π : Perm (Fin n)} (h : π⁻¹ = π) :
    IsRankSymmetric π := by
  rw [isRankSymmetric_iff_rankGenLower_inv, h]

/-- Conjugation by `w₀` preserves `F(Λ_π, q)`. -/
public theorem rankGenLower_conj_reversePerm (π : Perm (Fin n)) :
    rankGenLower (reversePerm * π * reversePerm) = rankGenLower π := by
  have hmul (w : Perm (Fin n)) :
      reversePerm * (reversePerm * w * reversePerm) * reversePerm = w := by
    ext x; simp [Perm.mul_apply]
  unfold rankGenLower
  refine Finset.sum_bij (fun u _ ↦ reversePerm * u * reversePerm) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_lowerInterval] at hu ⊢
    rw [← conj_reversePerm_weakLE_iff, hmul]
    exact hu
  · intro u₁ _ u₂ _ heq
    calc u₁ = reversePerm * (reversePerm * u₁ * reversePerm) * reversePerm := (hmul u₁).symm
      _ = reversePerm * (reversePerm * u₂ * reversePerm) * reversePerm := by rw [heq]
      _ = u₂ := hmul u₂
  · intro v hv
    rw [mem_lowerInterval] at hv
    exact ⟨reversePerm * v * reversePerm, by rwa [mem_lowerInterval, conj_reversePerm_weakLE_iff],
      hmul v⟩
  · intro u _
    rw [length_conj_reversePerm]

/-- Every reverse-complement involution (`π⁻¹ = w₀ * π * w₀`) is rank-symmetric. -/
public theorem isRankSymmetric_of_inv_eq_conj_reversePerm {π : Perm (Fin n)}
    (h : π⁻¹ = reversePerm * π * reversePerm) :
    IsRankSymmetric π := by
  rw [isRankSymmetric_iff_rankGenLower_inv, h, rankGenLower_conj_reversePerm]

/-- Transporting a permutation across `h : m = n` preserves `invSet` cardinality and `rankGenLower`. -/
public lemma length_castPerm {m n : ℕ} (h : m = n) (π : Perm (Fin m)) :
    length (castPerm h π) = length π := by
  subst h
  simp

public lemma rankGenLower_castPerm {m n : ℕ} (h : m = n) (π : Perm (Fin m)) :
    rankGenLower (castPerm h π) = rankGenLower π := by
  subst h
  simp

public lemma rankGenUpper_castPerm {m n : ℕ} (h : m = n) (π : Perm (Fin m)) :
    rankGenUpper (castPerm h π) = rankGenUpper π := by
  subst h
  simp

/-- Upper/lower duality for rank generating functions:
`F(V_π, q) = (F(Λ_{π w₀}, q)).reverse`. -/
public theorem rankGenUpper_eq_reverse_mul_reversePerm (π : Perm (Fin n)) :
    rankGenUpper π = (rankGenLower (π * reversePerm)).reverse := by
  ext k
  rw [rankGenUpper, finsetSum_coeff, coeff_reverse, natDegree_rankGenLower]
  simp only [coeff_X_pow]
  rw [← Finset.sum_filter (p := fun u ↦ k = length u - length π)]
  have hfilter : (upperInterval π).filter (fun u ↦ k = length u - length π) =
      (upperInterval π).filter (fun u ↦ length u - length π = k) := by
    ext u; simp [eq_comm]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hk : k ≤ length (π * reversePerm)
  · rw [revAt_le hk, coeff_rankGenLower]
    congr 1
    refine Finset.card_bij (fun u _ ↦ u * reversePerm) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, mem_upperInterval, mem_lowerInterval] at hu ⊢
      refine ⟨mul_reversePerm_weakLE_iff.mpr hu.1, ?_⟩
      have hsub := length_sub_eq_length_mul_reversePerm_sub hu.1
      have hle : length (u * reversePerm) ≤ length (π * reversePerm) :=
        length_mono (mul_reversePerm_weakLE_iff.mpr hu.1)
      omega
    · intro u₁ _ u₂ _ heq
      exact mul_right_cancel heq
    · intro v hv
      simp only [Finset.mem_filter, mem_lowerInterval] at hv
      have hv' : π ≤ᵂ v * reversePerm := by
        rw [← mul_reversePerm_weakLE_iff]
        simpa [mul_assoc] using hv.1
      refine ⟨v * reversePerm, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, mem_upperInterval]
      refine ⟨hv', ?_⟩
      have hsub := length_sub_eq_length_mul_reversePerm_sub hv'
      have hmul : v * reversePerm * reversePerm = v := by simp [mul_assoc]
      rw [hmul, hv.2] at hsub
      omega
  · have hgt : length (π * reversePerm) < k := Nat.lt_of_not_le hk
    rw [revAt_eq_self_of_lt hgt,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLower]; exact hgt)]
    suffices h : (upperInterval π).filter (fun u ↦ length u - length π = k) = ∅ by simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro u hu hlen
    have hsub := length_sub_eq_length_mul_reversePerm_sub (mem_upperInterval.mp hu)
    omega

/-! ## `q`-binomial polynomials via cross-inversions -/

/-- Number of cross-inversions `(i, j)` with `i ∈ S`, `j ∉ S`, and `i < j`. -/
public def crossInv {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card

/-- `q`-binomial coefficient `[(a + b) choose a]_q`, defined as the cross-inversion
generating function over `a`-element subsets of `Fin (a + b)`. -/
public noncomputable def qBinom (a b : ℕ) : Polynomial ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a, Polynomial.X ^ crossInv S

public lemma qBinom_zero_left (b : ℕ) : qBinom 0 b = 1 := by
  simp [qBinom, crossInv]

public lemma qBinom_zero_right (a : ℕ) : qBinom a 0 = 1 := by
  have huniv : ((Finset.univ : Finset (Fin (a + 0))).powersetCard a) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
  simp [qBinom, huniv, crossInv]

/-- Upper bound `crossInv S ≤ S.card * Sᶜ.card`. -/
private lemma crossInv_le_mul {m : ℕ} (S : Finset (Fin m)) :
    crossInv S ≤ S.card * Sᶜ.card := by
  calc crossInv S ≤ (S ×ˢ Sᶜ).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = S.card * Sᶜ.card := Finset.card_product S Sᶜ

/-- Reversing `S` complements `crossInv`: `crossInv (S.image Fin.rev) = S.card * Sᶜ.card - crossInv S`. -/
private lemma crossInv_image_rev {m : ℕ} (S : Finset (Fin m)) :
    crossInv (S.image Fin.rev) = S.card * Sᶜ.card - crossInv S := by
  have hcompl : (S.image Fin.rev)ᶜ = Sᶜ.image Fin.rev := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_image]
    constructor
    · intro h
      refine ⟨Fin.rev x, ?_, Fin.rev_rev x⟩
      intro hx
      exact h ⟨Fin.rev x, hx, Fin.rev_rev x⟩
    · rintro ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
      exact hy (Fin.rev_injective heq ▸ hz)
  have hcard_rev : crossInv (S.image Fin.rev) =
      ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1).card := by
    unfold crossInv
    rw [hcompl]
    refine Finset.card_bij (fun p _ ↦ (Fin.rev p.1, Fin.rev p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hxy ⊢
      rcases hxy with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hlt⟩
      refine ⟨⟨by simpa using ha, by simpa using hb⟩, ?_⟩
      simpa using Fin.rev_lt_rev.mp hlt
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.rev_injective heq.1) (Fin.rev_injective heq.2)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      refine ⟨(Fin.rev a, Fin.rev b), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨⟨a, hab.1.1, rfl⟩, ⟨b, hab.1.2, rfl⟩⟩, Fin.rev_lt_rev.mpr hab.2⟩
  have hdisj : Disjoint
      ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2)
      ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion :
      ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2) ∪ ((S ×ˢ Sᶜ).filter fun p ↦ p.2 < p.1) = S ×ˢ Sᶜ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : x ≠ y := fun heq ↦ (Finset.mem_compl.mp h.2) (heq ▸ h.1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hsum : crossInv S + crossInv (S.image Fin.rev) = S.card * Sᶜ.card := by
    rw [hcard_rev, crossInv, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]
  omega

/-- The `q`-binomial polynomial `qBinom a b` has degree `a * b`. -/
public lemma natDegree_qBinom (a b : ℕ) : (qBinom a b).natDegree = a * b := by
  have hcoeff : ∀ k, (qBinom a b).coeff k =
      (((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter fun S ↦ crossInv S = k).card := by
    intro k
    rw [qBinom, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [← Finset.sum_filter (p := fun S ↦ k = crossInv S)]
    have hf : ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter (fun S ↦ k = crossInv S) =
        ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter (fun S ↦ crossInv S = k) := by
      ext S; simp [eq_comm]
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    suffices h : ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter
        (fun S ↦ crossInv S = k) = ∅ by simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro S hS hci
    have hcardS : S.card = a := (Finset.mem_powersetCard.mp hS).2
    have hcardSc : Sᶜ.card = b := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin, hcardS] at this
      omega
    have hle := crossInv_le_mul S
    rw [hcardS, hcardSc] at hle
    omega
  · rw [hcoeff]
    let S₀ : Finset (Fin (a + b)) := Finset.univ.filter fun i ↦ i.val < a
    have hcardS₀ : S₀.card = a := calc
      S₀.card = (Finset.range a).card :=
        Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
      _ = a := Finset.card_range a
    have hcardS₀c : S₀ᶜ.card = b := by
      have := Finset.card_add_card_compl S₀
      rw [Fintype.card_fin, hcardS₀] at this
      omega
    have hciS₀ : crossInv S₀ = a * b := by
      unfold crossInv
      have hfilt : (S₀ ×ˢ S₀ᶜ).filter (fun p ↦ p.1 < p.2) = S₀ ×ˢ S₀ᶜ := by
        rw [Finset.filter_eq_self]
        intro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hx' : x.val < a := (Finset.mem_filter.mp hx).2
        have hy' : ¬ y.val < a := by
          simpa [S₀] using Finset.mem_compl.mp hy
        exact Fin.lt_def.mpr (show x.val < y.val by omega)
      rw [hfilt, Finset.card_product, hcardS₀, hcardS₀c]
    have hmem : S₀ ∈ ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter
        (fun S ↦ crossInv S = a * b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS₀⟩, hciS₀⟩
    have hpos := Finset.card_pos.mpr ⟨S₀, hmem⟩
    omega

/-- Every `q`-binomial polynomial `qBinom a b` is palindromic. -/
public lemma palindromicPoly_qBinom (a b : ℕ) : PalindromicPoly (qBinom a b) := by
  have hcoeff : ∀ k, (qBinom a b).coeff k =
      (((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter fun S ↦ crossInv S = k).card := by
    intro k
    rw [qBinom, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [← Finset.sum_filter (p := fun S ↦ k = crossInv S)]
    have hf : ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter (fun S ↦ k = crossInv S) =
        ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter (fun S ↦ crossInv S = k) := by
      ext S; simp [eq_comm]
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  intro k hk
  rw [natDegree_qBinom] at hk ⊢
  rw [hcoeff, hcoeff]
  congr 1
  refine Finset.card_bij (fun S _ ↦ S.image Fin.rev) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    have hcardSc : Sᶜ.card = b := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin, hS.1] at this
      omega
    refine ⟨by rw [Finset.card_image_of_injective _ Fin.rev_injective, hS.1], ?_⟩
    rw [crossInv_image_rev, hS.1, hcardSc, hS.2]
  · intro S₁ _ S₂ _ heq
    ext x
    have hmem : Fin.rev x ∈ S₁.image Fin.rev ↔ Fin.rev x ∈ S₂.image Fin.rev := by rw [heq]
    simpa [Fin.rev_injective.mem_set_image, Finset.mem_image] using hmem
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    have hcardTc : Tᶜ.card = b := by
      have := Finset.card_add_card_compl T
      rw [Fintype.card_fin, hT.1] at this
      omega
    have hrev_rev : (T.image Fin.rev).image Fin.rev = T := by
      ext x; simp
    refine ⟨T.image Fin.rev, ?_, hrev_rev⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_image_of_injective _ Fin.rev_injective, hT.1], ?_⟩
    rw [crossInv_image_rev, hT.1, hcardTc, hT.2]
    omega

/-- `q`-Pascal recurrence:
`qBinom (a + 1) (b + 1) = qBinom a (b + 1) + X ^ (a + 1) * qBinom (a + 1) b`. -/
public lemma qBinom_succ_succ (a b : ℕ) :
    qBinom (a + 1) (b + 1) = qBinom a (b + 1) + Polynomial.X ^ (a + 1) * qBinom (a + 1) b := by
  classical
  have hcast : a + 1 + (b + 1) = a + (b + 1) + 1 := by omega
  let last : Fin (a + 1 + (b + 1)) := ⟨a + b + 1, by omega⟩
  have hlast_ge : ∀ x : Fin (a + 1 + (b + 1)), x ≤ last := fun x ↦ by
    show x.val ≤ a + b + 1; omega
  have hsplit : (Finset.univ : Finset (Fin (a + 1 + (b + 1)))).powersetCard (a + 1) =
      (((Finset.univ : Finset (Fin (a + 1 + (b + 1)))).powersetCard (a + 1)).filter
          fun S ↦ last ∈ S) ∪
      (((Finset.univ : Finset (Fin (a + 1 + (b + 1)))).powersetCard (a + 1)).filter
          fun S ↦ last ∉ S) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin (a + 1 + (b + 1)))).powersetCard (a + 1)).filter
          fun S ↦ last ∈ S)
      (((Finset.univ : Finset (Fin (a + 1 + (b + 1)))).powersetCard (a + 1)).filter
          fun S ↦ last ∉ S) :=
    Finset.disjoint_filter_filter_not _ _ _
  rw [qBinom, hsplit, Finset.sum_union hdisj]
  congr 1
  · -- Subsets containing `last`: map `S' ⊆ Fin (a + (b + 1))` to `insert last (S'.image emb)`.
    let emb : Fin (a + (b + 1)) ↪ Fin (a + 1 + (b + 1)) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hemb_ne : ∀ i : Fin (a + (b + 1)), emb i ≠ last := fun i h ↦ by
      have := congrArg Fin.val h
      change i.val = a + b + 1 at this
      omega
    rw [qBinom]
    symm
    refine Finset.sum_bij (fun S' _ ↦ insert last (S'.map emb)) ?_ ?_ ?_ ?_
    · intro S' hS'
      rw [Finset.mem_powersetCard] at hS'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, true_or, and_true]
      have hnot : last ∉ S'.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro i _ hi; exact hemb_ne i hi
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS'.2]
    · intro S₁ _ S₂ _ heq
      ext i
      have hmem : emb i ∈ insert last (S₁.map emb) ↔ emb i ∈ insert last (S₂.map emb) := by
        rw [heq]
      simp only [Finset.mem_insert, hemb_ne i, false_or, Finset.mem_map] at hmem
      constructor
      · intro h
        rcases hmem.mp ⟨i, h, rfl⟩ with ⟨j, hj, hij⟩
        exact emb.injective hij ▸ hj
      · intro h
        rcases hmem.mpr ⟨i, h, rfl⟩ with ⟨j, hj, hij⟩
        exact emb.injective hij ▸ hj
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let S' : Finset (Fin (a + (b + 1))) := Finset.univ.filter fun i ↦ emb i ∈ S
      have hmap : insert last (S'.map emb) = S := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hS.2
          · exact hi
        · intro hx
          by_cases hxl : x = last
          · exact Or.inl hxl
          · refine Or.inr ⟨⟨x.val, by
              have : x.val ≠ a + b + 1 := fun h ↦ hxl (Fin.ext h)
              omega⟩, ?_, by ext; rfl⟩
            convert hx
      have hnot : last ∉ S'.map emb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro i _ hi; exact hemb_ne i hi
      have hcardS' : S'.card = a := by
        have := congrArg Finset.card hmap
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS.1] at this
        omega
      exact ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS'⟩, hmap⟩
    · intro S' _
      congr 1
      unfold crossInv
      refine Finset.card_bij (fun p _ ↦ (emb p.1, emb p.2)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_map] at hxy ⊢
        refine ⟨⟨Or.inr ⟨x, hxy.1.1, rfl⟩, ?_⟩, hxy.2⟩
        rintro (h | ⟨z, hz, heq⟩)
        · exact hemb_ne y h
        · exact hxy.1.2 (emb.injective heq ▸ hz)
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (emb.injective heq.1) (emb.injective heq.2)
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_map] at hxy
        rcases hxy.1.1 with rfl | ⟨i, hi, rfl⟩
        · exact absurd hxy.2 (not_lt.mpr (hlast_ge y))
        · have hyl : y ≠ last := fun h ↦ hxy.1.2 (Or.inl h)
          let j : Fin (a + (b + 1)) := ⟨y.val, by
            have : y.val ≠ a + b + 1 := fun h ↦ hyl (Fin.ext h)
            omega⟩
          have hjy : emb j = y := by ext; rfl
          refine ⟨(i, j), ?_, Prod.ext rfl hjy⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
          refine ⟨⟨hi, fun hj ↦ hxy.1.2 (Or.inr ⟨j, hj, hjy⟩)⟩, ?_⟩
          exact Fin.lt_def.mpr hxy.2
  · -- Subsets not containing `last`: map `S' ⊆ Fin ((a + 1) + b)` to `S'.map emb`; adds `a + 1`.
    let emb : Fin ((a + 1) + b) ↪ Fin (a + 1 + (b + 1)) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hemb_lt : ∀ i : Fin ((a + 1) + b), emb i < last := fun i ↦ by
      show i.val < a + b + 1; omega
    rw [qBinom, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S' _ ↦ S'.map emb) ?_ ?_ ?_ ?_
    · intro S' hS'
      rw [Finset.mem_powersetCard] at hS'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_map, hS'.2, Finset.mem_map, not_exists, not_and]
      intro i _ hi
      exact ne_of_lt (hemb_lt i) hi
    · intro S₁ _ S₂ _ heq
      ext i
      have hmem : emb i ∈ S₁.map emb ↔ emb i ∈ S₂.map emb := by rw [heq]
      simpa [Finset.mem_map] using hmem
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let S' : Finset (Fin ((a + 1) + b)) := Finset.univ.filter fun i ↦ emb i ∈ S
      have hmap : S'.map emb = S := by
        ext x
        simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hxl : x ≠ last := fun h ↦ hS.2 (h ▸ hx)
          refine ⟨⟨x.val, by
            have : x.val ≠ a + b + 1 := fun h ↦ hxl (Fin.ext h)
            omega⟩, ?_, by ext; rfl⟩
          convert hx
      have hcardS' : S'.card = a + 1 := by
        have := congrArg Finset.card hmap
        rw [Finset.card_map, hS.1] at this
        exact this
      exact ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS'⟩, hmap⟩
    · intro S' hS'
      rw [← pow_add]
      congr 1
      have hcardS' : S'.card = a + 1 := (Finset.mem_powersetCard.mp hS').2
      have hci : crossInv (S'.map emb) = (a + 1) + crossInv S' := by
        unfold crossInv
        let T := ((S'.map emb) ×ˢ (S'.map emb)ᶜ).filter fun p ↦ p.1 < p.2
        have hTsplit : T = (T.filter fun p ↦ p.2 = last) ∪ (T.filter fun p ↦ p.2 ≠ last) :=
          (Finset.filter_union_filter_not_eq _ _).symm
        have hTdisj : Disjoint (T.filter fun p ↦ p.2 = last) (T.filter fun p ↦ p.2 ≠ last) :=
          Finset.disjoint_filter_filter_not _ _ _
        have h1' : (T.filter fun p ↦ p.2 = last).card = a + 1 := calc
          (T.filter fun p ↦ p.2 = last).card = (S'.map emb).card := by
            refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
            · intro ⟨x, y⟩ hxy
              simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hxy
              rcases hxy.1.1.1 with ⟨i, hi, rfl⟩
              exact Finset.mem_map_of_mem emb hi
            · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
              have hy₁ : y₁ = last := (Finset.mem_filter.mp h₁).2
              have hy₂ : y₂ = last := (Finset.mem_filter.mp h₂).2
              exact Prod.ext heq (hy₁.trans hy₂.symm)
            · intro x hx
              rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
              refine ⟨(emb i, last), ?_, rfl⟩
              simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
                Finset.mem_map, not_exists, not_and]
              exact ⟨⟨⟨⟨i, hi, rfl⟩, fun j _ hj ↦ ne_of_lt (hemb_lt j) hj⟩, hemb_lt i⟩, trivial⟩
          _ = S'.card := Finset.card_map emb
          _ = a + 1 := hcardS'
        have h2 : (T.filter fun p ↦ p.2 ≠ last).card =
            ((S' ×ˢ S'ᶜ).filter fun p ↦ p.1 < p.2).card := by
          symm
          refine Finset.card_bij (fun p _ ↦ (emb p.1, emb p.2)) ?_ ?_ ?_
          · intro ⟨i, j⟩ hij
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hij
            simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_map]
            refine ⟨⟨⟨⟨i, hij.1.1, rfl⟩, ?_⟩, hij.2⟩, ne_of_lt (hemb_lt j)⟩
            rintro ⟨z, hz, heq⟩
            exact hij.1.2 (emb.injective heq ▸ hz)
          · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (emb.injective heq.1) (emb.injective heq.2)
          · intro ⟨x, y⟩ hxy
            simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
              Finset.mem_map] at hxy
            rcases hxy.1.1.1 with ⟨i, hi, rfl⟩
            let j : Fin ((a + 1) + b) := ⟨y.val, by
              have : y.val ≠ a + b + 1 := fun h ↦ hxy.2 (Fin.ext h)
              omega⟩
            have hjy : emb j = y := by ext; rfl
            refine ⟨(i, j), ?_, Prod.ext rfl hjy⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
            refine ⟨⟨hi, fun hj ↦ hxy.1.1.2 ⟨j, hj, hjy⟩⟩, ?_⟩
            exact Fin.lt_def.mpr hxy.1.2
        show T.card = (a + 1) + ((S' ×ˢ S'ᶜ).filter fun p ↦ p.1 < p.2).card
        rw [hTsplit, Finset.card_union_of_disjoint hTdisj, h1', h2]
      exact hci.symm

/-- `q`-integer addition identity: `[a]_q + X^a * [b]_q = [a + b]_q`. -/
private lemma qInt_add (a b : ℕ) :
    qInt a + Polynomial.X ^ a * qInt b = qInt (a + b) := by
  rw [qInt, qInt, qInt, Finset.mul_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]

/-- Fundamental `q`-binomial / `q`-factorial identity:
`qBinom a b * qFact a * qFact b = qFact (a + b)`. -/
public theorem qBinom_mul_qFact_mul_qFact (a b : ℕ) :
    qBinom a b * qFact a * qFact b = qFact (a + b) := by
  induction a generalizing b with
  | zero => simp [qBinom_zero_left, qFact]
  | succ a iha =>
    induction b with
    | zero => simp [qBinom_zero_right, qFact]
    | succ b ihb =>
      rw [qBinom_succ_succ, add_mul, add_mul]
      have h1 : qBinom a (b + 1) * qFact (a + 1) * qFact (b + 1) =
          qFact (a + (b + 1)) * qInt (a + 1) := by
        have hqa : qFact (a + 1) = qFact a * qInt (a + 1) := rfl
        rw [hqa]
        calc qBinom a (b + 1) * (qFact a * qInt (a + 1)) * qFact (b + 1)
            = (qBinom a (b + 1) * qFact a * qFact (b + 1)) * qInt (a + 1) := by ring
          _ = qFact (a + (b + 1)) * qInt (a + 1) := by rw [iha (b + 1)]
      have h2 : Polynomial.X ^ (a + 1) * qBinom (a + 1) b * qFact (a + 1) * qFact (b + 1) =
          qFact ((a + 1) + b) * (Polynomial.X ^ (a + 1) * qInt (b + 1)) := by
        have hqb : qFact (b + 1) = qFact b * qInt (b + 1) := rfl
        rw [hqb]
        calc Polynomial.X ^ (a + 1) * qBinom (a + 1) b * qFact (a + 1) *
              (qFact b * qInt (b + 1))
            = (qBinom (a + 1) b * qFact (a + 1) * qFact b) *
                (Polynomial.X ^ (a + 1) * qInt (b + 1)) := by ring
          _ = qFact ((a + 1) + b) * (Polynomial.X ^ (a + 1) * qInt (b + 1)) := by rw [ihb]
      have hadd : a + (b + 1) = (a + 1) + b := by omega
      have hadd2 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
      rw [h1, h2, hadd, ← mul_add, qInt_add, hadd2, qFact]

/-! ## Direct sum and skew sum formulas for `rankGenLower` -/

/-- Inversion set decomposition for a direct sum: `ℓ(α ⊕ β) = ℓ(α) + ℓ(β)`. -/
public lemma length_directSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    length (directSumPerm α β) = length α + length β := by
  let embL : Fin a × Fin a ↪ Fin (a + b) × Fin (a + b) :=
    ⟨fun p ↦ (Fin.castAdd b p.1, Fin.castAdd b p.2), fun _ _ h ↦ by
      ext <;> simp_all [Fin.ext_iff]⟩
  let embR : Fin b × Fin b ↪ Fin (a + b) × Fin (a + b) :=
    ⟨fun p ↦ (Fin.natAdd a p.1, Fin.natAdd a p.2), fun _ _ h ↦ by
      ext <;> simp_all [Fin.ext_iff]⟩
  have hsplit : invSet (directSumPerm α β) = (invSet α).map embL ∪ (invSet β).map embR := by
    ext ⟨x, y⟩
    simp only [mem_invSet_mk, directSumPerm_symm, Finset.mem_union, Finset.mem_map]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) y
      · simp only [directSumPerm_castAdd, Fin.lt_def, Fin.val_castAdd]
        constructor
        · intro h
          exact Or.inl ⟨(i, i'), mem_invSet_mk.mpr h, rfl⟩
        · rintro (⟨⟨p1, p2⟩, hp, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
          · have h1 : p1.val = i.val := congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            have h2 : p2.val = i'.val := congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
            have hp1 : p1 = i := Fin.ext h1
            have hp2 : p2 = i' := Fin.ext h2
            subst hp1; subst hp2; exact mem_invSet_mk.mp hp
          · have h1 : a + p1.val = i.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            omega
      · simp only [directSumPerm_castAdd, directSumPerm_natAdd, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd]
        constructor
        · rintro ⟨_, hlt⟩; omega
        · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
          · have h2 : p2.val = a + j'.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
            omega
          · have h1 : a + p1.val = i.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            omega
    · refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) y
      · simp only [directSumPerm_castAdd, directSumPerm_natAdd, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd]
        constructor
        · rintro ⟨hlt, _⟩; omega
        · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
          · have h1 : p1.val = a + j.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            omega
          · have h2 : a + p2.val = i'.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
            omega
      · simp only [directSumPerm_natAdd, Fin.lt_def, Fin.val_natAdd]
        constructor
        · rintro ⟨h1, h2⟩
          exact Or.inr ⟨(j, j'), mem_invSet_mk.mpr ⟨by omega, by omega⟩, rfl⟩
        · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, hp, h⟩)
          · have h1 : p1.val = a + j.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            omega
          · have h1 : a + p1.val = a + j.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
            have h2 : a + p2.val = a + j'.val :=
              congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
            have hp1 : p1 = j := Fin.ext (by omega)
            have hp2 : p2 = j' := Fin.ext (by omega)
            subst hp1; subst hp2
            rcases mem_invSet_mk.mp hp with ⟨hp1, hp2⟩
            exact ⟨by omega, by omega⟩
  have hdisj : Disjoint ((invSet α).map embL) ((invSet β).map embR) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨⟨x1, _⟩, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨⟨x2, _⟩, _, h⟩
    have h1 : a + x2.val = x1.val := congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
    omega
  rw [length, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    length, length]

/-- Weak order characterization below a direct sum `α ⊕ β`. -/
public lemma directSumPerm_weakLE_directSumPerm {a b : ℕ}
    {u₁ α : Perm (Fin a)} {u₂ β : Perm (Fin b)} :
    directSumPerm u₁ u₂ ≤ᵂ directSumPerm α β ↔ u₁ ≤ᵂ α ∧ u₂ ≤ᵂ β := by
  constructor
  · intro h
    refine ⟨fun ⟨x, y⟩ hxy ↦ ?_, fun ⟨x, y⟩ hxy ↦ ?_⟩
    · have hmem : (Fin.castAdd b x, Fin.castAdd b y) ∈ invSet (directSumPerm u₁ u₂) := by
        rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_castAdd, directSumPerm_castAdd]
        exact mem_invSet_mk.mp hxy
      have := h hmem
      rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_castAdd, directSumPerm_castAdd] at this
      exact mem_invSet_mk.mpr this
    · have hmem : (Fin.natAdd a x, Fin.natAdd a y) ∈ invSet (directSumPerm u₁ u₂) := by
        rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_natAdd, directSumPerm_natAdd]
        rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
        exact ⟨Fin.natAdd_lt_natAdd_iff a |>.mpr h1, Fin.natAdd_lt_natAdd_iff a |>.mpr h2⟩
      have := h hmem
      rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_natAdd, directSumPerm_natAdd] at this
      exact mem_invSet_mk.mpr
        ⟨(Fin.natAdd_lt_natAdd_iff a).mp this.1, (Fin.natAdd_lt_natAdd_iff a).mp this.2⟩
  · rintro ⟨h₁, h₂⟩ ⟨x, y⟩
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left i' =>
        intro hxy
        rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_castAdd, directSumPerm_castAdd] at hxy ⊢
        exact mem_invSet_mk.mp (h₁ (mem_invSet_mk.mpr hxy))
      | right j' =>
        intro hxy
        rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_castAdd, directSumPerm_natAdd] at hxy
        have : a + (u₂.symm j').val < (u₁.symm i).val := hxy.2
        omega
    | right j =>
      induction y using Fin.addCases with
      | left i' =>
        intro hxy
        rw [mem_invSet_mk] at hxy
        have : a + j.val < i'.val := hxy.1
        omega
      | right j' =>
        intro hxy
        rw [mem_invSet_mk, directSumPerm_symm, directSumPerm_natAdd, directSumPerm_natAdd] at hxy ⊢
        have := h₂ (mem_invSet_mk.mpr
          ⟨(Fin.natAdd_lt_natAdd_iff a).mp hxy.1, (Fin.natAdd_lt_natAdd_iff a).mp hxy.2⟩)
        rcases mem_invSet_mk.mp this with ⟨ha1, ha2⟩
        exact ⟨(Fin.natAdd_lt_natAdd_iff a).mpr ha1, (Fin.natAdd_lt_natAdd_iff a).mpr ha2⟩

/-- Every permutation `u ≤ᵂ α ⊕ β` splits as `u₁ ⊕ u₂` with `u₁ ≤ᵂ α` and `u₂ ≤ᵂ β`. -/
public lemma exists_directSumPerm_of_weakLE {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    {u : Perm (Fin (a + b))} (h : u ≤ᵂ directSumPerm α β) :
    ∃ u₁ u₂, u₁ ≤ᵂ α ∧ u₂ ≤ᵂ β ∧ u = directSumPerm u₁ u₂ := by
  have hsep : ∀ x y : Fin (a + b), x.val < a → a ≤ y.val → u.symm x < u.symm y := by
    intro x y hx hy
    have hxy : x < y := Fin.lt_def.mpr (by omega)
    have hnot : (x, y) ∉ invSet (directSumPerm α β) := by
      rw [mem_invSet_mk, directSumPerm_symm]
      rintro ⟨_, hlt⟩
      have hx' : x = Fin.castAdd b ⟨x.val, hx⟩ := by ext; rfl
      have hy' : y = Fin.natAdd a ⟨y.val - a, by omega⟩ := by ext; simp; omega
      rw [hx', hy', directSumPerm_castAdd, directSumPerm_natAdd] at hlt
      change a + (β.symm _).val < (α.symm _).val at hlt
      omega
    have hnotu : (x, y) ∉ invSet u := fun hu ↦ hnot (h hu)
    rw [mem_invSet_mk] at hnotu
    have hle : u.symm x ≤ u.symm y := not_lt.mp fun hlt ↦ hnotu ⟨hxy, hlt⟩
    exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hxy))
  have hdir_symm : ∀ x : Fin (a + b), x.val < a → (u.symm x).val < a :=
    directCut_of_lt_sep hsep
  rcases decompose_directCut hdir_symm with ⟨v₁, v₂, hv⟩
  have hu : u = directSumPerm v₁.symm v₂.symm := by
    apply Equiv.symm_bijective.injective
    rw [hv, directSumPerm_symm, Equiv.symm_symm, Equiv.symm_symm]
  have hle : v₁.symm ≤ᵂ α ∧ v₂.symm ≤ᵂ β :=
    directSumPerm_weakLE_directSumPerm.mp (hu ▸ h)
  exact ⟨v₁.symm, v₂.symm, hle.1, hle.2, hu⟩

/-- **Direct-sum product formula**: `F(Λ_{α ⊕ β}, q) = F(Λ_α, q) * F(Λ_β, q)`. -/
public theorem rankGenLower_directSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    rankGenLower (directSumPerm α β) = rankGenLower α * rankGenLower β := by
  rw [rankGenLower, rankGenLower, rankGenLower, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ directSumPerm p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨u₁, u₂⟩ hp
    simp only [Finset.mem_product, mem_lowerInterval] at hp ⊢
    exact directSumPerm_weakLE_directSumPerm.mpr hp
  · intro ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ heq
    have h1 : u₁ = v₁ := by
      ext i
      have := congrArg (fun f ↦ (f (Fin.castAdd b i)).val) heq
      simpa using this
    have h2 : u₂ = v₂ := by
      ext j
      have := congrArg (fun f ↦ (f (Fin.natAdd a j)).val) heq
      simp only [directSumPerm_natAdd, Fin.val_natAdd] at this
      omega
    exact Prod.ext h1 h2
  · intro u hu
    rcases exists_directSumPerm_of_weakLE (mem_lowerInterval.mp hu) with ⟨u₁, u₂, h1, h2, rfl⟩
    exact ⟨(u₁, u₂), Finset.mem_product.mpr ⟨mem_lowerInterval.mpr h1, mem_lowerInterval.mpr h2⟩, rfl⟩
  · intro ⟨u₁, u₂⟩ _
    rw [length_directSumPerm, pow_add]

/-- Interleave `u₁ : Perm (Fin a)` on positions `S` (receiving large values `{b..b+a-1}`)
and `u₂ : Perm (Fin b)` on positions `Sᶜ` (receiving small values `{0..b-1}`). -/
private noncomputable def shufflePerm {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a)
    (u₁ : Perm (Fin a)) (u₂ : Perm (Fin b)) : Perm (Fin (a + b)) :=
  have hSc : Sᶜ.card = b := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  { toFun := fun x ↦
      if hx : x ∈ S then
        finCongr (Nat.add_comm b a) (Fin.natAdd b (u₁ (eS.symm ⟨x, hx⟩)))
      else
        finCongr (Nat.add_comm b a) (Fin.castAdd a (u₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)))
    invFun := fun y ↦
      if hy : y.val < b then
        (eSc (u₂.symm ⟨y.val, hy⟩)).val
      else
        (eS (u₁.symm ⟨y.val - b, by omega⟩)).val
    left_inv := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceDIte]
        have hnot : ¬ (finCongr (Nat.add_comm b a) (Fin.natAdd b (u₁ (eS.symm ⟨x, hx⟩)))).val < b := by
          simp
        simp only [hnot, ↓reduceDIte]
        have hidx : (⟨(finCongr (Nat.add_comm b a)
            (Fin.natAdd b (u₁ (eS.symm ⟨x, hx⟩)))).val - b, by omega⟩ : Fin a) =
            u₁ (eS.symm ⟨x, hx⟩) := by ext; simp
        rw [hidx, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      · simp only [hx, ↓reduceDIte]
        have hlt : (finCongr (Nat.add_comm b a)
            (Fin.castAdd a (u₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)))).val < b := by
          simp
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨(finCongr (Nat.add_comm b a)
            (Fin.castAdd a (u₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)))).val, hlt⟩ : Fin b) =
            u₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩) := by ext; simp
        rw [hidx, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
    right_inv := fun y ↦ by
      by_cases hy : y.val < b
      · simp only [hy, ↓reduceDIte]
        have hnot : (eSc (u₂.symm ⟨y.val, hy⟩)).val ∉ S :=
          Finset.mem_compl.mp (eSc (u₂.symm ⟨y.val, hy⟩)).property
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨(eSc (u₂.symm ⟨y.val, hy⟩)).val, Finset.mem_compl.mpr hnot⟩ : {z // z ∈ Sᶜ}) =
            eSc (u₂.symm ⟨y.val, hy⟩) := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply, Equiv.apply_symm_apply]
        ext; simp
      · simp only [hy, ↓reduceDIte]
        have hmem : (eS (u₁.symm ⟨y.val - b, by omega⟩)).val ∈ S :=
          (eS (u₁.symm ⟨y.val - b, by omega⟩)).property
        simp only [hmem, ↓reduceDIte]
        have hsub : (⟨(eS (u₁.symm ⟨y.val - b, by omega⟩)).val, hmem⟩ : {z // z ∈ S}) =
            eS (u₁.symm ⟨y.val - b, by omega⟩) := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply, Equiv.apply_symm_apply]
        ext; simp; omega }

/-- Length of `shufflePerm S hS u₁ u₂` equals `crossInv S + ℓ(u₁) + ℓ(u₂)`. -/
private lemma length_shufflePerm {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a)
    (u₁ : Perm (Fin a)) (u₂ : Perm (Fin b)) :
    length (shufflePerm S hS u₁ u₂) = crossInv S + length u₁ + length u₂ := by
  have hSc : Sᶜ.card = b := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let π := shufflePerm S hS u₁ u₂
  have hsymm_lt : ∀ j : Fin b,
      π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) = (eSc (u₂.symm j)).val := fun j ↦ by
    change (if hy : (finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val < b then _ else _) = _
    have hy : (finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val < b := by simp
    simp only [hy, ↓reduceDIte]
    have hj : (⟨(finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val, hy⟩ : Fin b) = j := by
      ext; simp
    rw [hj]
  have hsymm_ge : ∀ i : Fin a,
      π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i)) = (eS (u₁.symm i)).val := fun i ↦ by
    change (if hy : (finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val < b then _ else _) = _
    have hy : ¬ (finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val < b := by simp
    simp only [hy, ↓reduceDIte]
    have hi : (⟨(finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val - b, by omega⟩ : Fin a) = i := by
      ext; simp
    rw [hi]
  -- Partition `invSet π` into cross (`x < b ≤ y`), high (`b ≤ x, b ≤ y`), and low (`x < b, y < b`).
  let Icross := (invSet π).filter fun p ↦ p.1.val < b ∧ b ≤ p.2.val
  let Ihigh := (invSet π).filter fun p ↦ b ≤ p.1.val ∧ b ≤ p.2.val
  let Ilow := (invSet π).filter fun p ↦ p.1.val < b ∧ p.2.val < b
  have hpart : invSet π = Icross ∪ Ihigh ∪ Ilow := by
    ext ⟨x, y⟩
    simp only [Icross, Ihigh, Ilow, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hxy : x.val < y.val := (mem_invSet_mk.mp h).1
      by_cases hx : x.val < b
      · by_cases hy : y.val < b
        · exact Or.inr ⟨h, hx, hy⟩
        · exact Or.inl (Or.inl ⟨h, hx, not_lt.mp hy⟩)
      · exact Or.inl (Or.inr ⟨h, not_lt.mp hx, by omega⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Icross Ihigh := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.1
    have a2 := (Finset.mem_filter.mp h2).2.1
    omega
  have hd2 : Disjoint (Icross ∪ Ihigh) Ilow := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have b2 := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := (Finset.mem_filter.mp h1).2.2; omega
    · have := (Finset.mem_filter.mp h1).2.2; omega
  have hc_cross : Icross.card = crossInv S := by
    unfold crossInv
    refine Finset.card_bij (fun p _ ↦ (π.symm p.2, π.symm p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      dsimp only at hx hy
      have hx' : x = finCongr (Nat.add_comm b a) (Fin.castAdd a ⟨x.val, hx⟩) := by ext; simp
      have hy' : y = finCongr (Nat.add_comm b a) (Fin.natAdd b ⟨y.val - b, by omega⟩) := by
        ext; simp; omega
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, (mem_invSet_mk.mp hinv).2⟩
      · rw [hy', hsymm_ge]; exact (eS _).property
      · rw [hx', hsymm_lt]; exact (eSc _).property
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (π.symm.injective heq.2) (π.symm.injective heq.1)
    · intro ⟨i, j⟩ hij
      rcases Finset.mem_filter.mp hij with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hi, hj⟩
      let x := finCongr (Nat.add_comm b a) (Fin.castAdd a (u₂ (eSc.symm ⟨j, hj⟩)))
      let y := finCongr (Nat.add_comm b a) (Fin.natAdd b (u₁ (eS.symm ⟨i, hi⟩)))
      have hsx : π.symm x = j := by
        rw [hsymm_lt, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      have hsy : π.symm y = i := by
        rw [hsymm_ge, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      refine ⟨(x, y), ?_, Prod.ext hsy hsx⟩
      simp only [Icross, Finset.mem_filter, mem_invSet_mk]
      have hxb : x.val < b := by simp [x]
      have hyb : b ≤ y.val := by simp [y]
      exact ⟨⟨Fin.lt_def.mpr (show x.val < y.val by omega), by rw [hsx, hsy]; exact hlt⟩, hxb, hyb⟩
  have hc_high : Ihigh.card = length u₁ := by
    unfold length
    symm
    refine Finset.card_bij
      (fun p _ ↦ (finCongr (Nat.add_comm b a) (Fin.natAdd b p.1),
                  finCongr (Nat.add_comm b a) (Fin.natAdd b p.2))) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      simp only [Ihigh, Finset.mem_filter, mem_invSet_mk, hsymm_ge]
      refine ⟨⟨Fin.lt_def.mpr (by simp; exact h1), ?_⟩, by simp, by simp⟩
      exact Subtype.coe_lt_coe.mpr (eS.strictMono h2)
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : i₁ = i₂ := Fin.ext (by
        have := congrArg Fin.val heq.1; simp at this; omega)
      have h2 : j₁ = j₂ := Fin.ext (by
        have := congrArg Fin.val heq.2; simp at this; omega)
      exact Prod.ext h1 h2
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      dsimp only at hx hy
      let i : Fin a := ⟨x.val - b, by omega⟩
      let j : Fin a := ⟨y.val - b, by omega⟩
      have hx' : finCongr (Nat.add_comm b a) (Fin.natAdd b i) = x := by ext; simp [i]; omega
      have hy' : finCongr (Nat.add_comm b a) (Fin.natAdd b j) = y := by ext; simp [j]; omega
      refine ⟨(i, j), ?_, Prod.ext hx' hy'⟩
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      rw [← hx', ← hy', hsymm_ge, hsymm_ge] at h2
      have h2' : u₁.symm j < u₁.symm i := eS.lt_iff_lt.mp (Subtype.coe_lt_coe.mp h2)
      have hxy_val : x.val < y.val := h1
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by show x.val - b < y.val - b; omega), h2'⟩
  have hc_low : Ilow.card = length u₂ := by
    unfold length
    symm
    refine Finset.card_bij
      (fun p _ ↦ (finCongr (Nat.add_comm b a) (Fin.castAdd a p.1),
                  finCongr (Nat.add_comm b a) (Fin.castAdd a p.2))) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      simp only [Ilow, Finset.mem_filter, mem_invSet_mk, hsymm_lt]
      refine ⟨⟨Fin.lt_def.mpr (by simp; exact h1), ?_⟩, by simp, by simp⟩
      exact Subtype.coe_lt_coe.mpr (eSc.strictMono h2)
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : i₁ = i₂ := Fin.ext (by
        have := congrArg Fin.val heq.1; simp at this; exact this)
      have h2 : j₁ = j₂ := Fin.ext (by
        have := congrArg Fin.val heq.2; simp at this; exact this)
      exact Prod.ext h1 h2
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      let i : Fin b := ⟨x.val, hx⟩
      let j : Fin b := ⟨y.val, hy⟩
      have hx' : finCongr (Nat.add_comm b a) (Fin.castAdd a i) = x := by ext; simp [i]
      have hy' : finCongr (Nat.add_comm b a) (Fin.castAdd a j) = y := by ext; simp [j]
      refine ⟨(i, j), ?_, Prod.ext hx' hy'⟩
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      rw [← hx', ← hy', hsymm_lt, hsymm_lt] at h2
      have h2' : u₂.symm j < u₂.symm i := eSc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp h2)
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by show x.val < y.val; exact h1), h2'⟩
  show (invSet π).card = crossInv S + length u₁ + length u₂
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hc_cross, hc_high, hc_low]

/-- Weak order characterization for `shufflePerm` below `skewSumPerm α β`. -/
private lemma shufflePerm_weakLE_skewSumPerm {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a)
    {u₁ α : Perm (Fin a)} {u₂ β : Perm (Fin b)} :
    shufflePerm S hS u₁ u₂ ≤ᵂ skewSumPerm α β ↔ u₁ ≤ᵂ α ∧ u₂ ≤ᵂ β := by
  have hSc : Sᶜ.card = b := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let π := shufflePerm S hS u₁ u₂
  have hsymm_lt : ∀ j : Fin b,
      π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) = (eSc (u₂.symm j)).val := fun j ↦ by
    change (if hy : (finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val < b then _ else _) = _
    have hy : (finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val < b := by simp
    simp only [hy, ↓reduceDIte]
    have hj : (⟨(finCongr (Nat.add_comm b a) (Fin.castAdd a j)).val, hy⟩ : Fin b) = j := by
      ext; simp
    rw [hj]
  have hsymm_ge : ∀ i : Fin a,
      π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i)) = (eS (u₁.symm i)).val := fun i ↦ by
    change (if hy : (finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val < b then _ else _) = _
    have hy : ¬ (finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val < b := by simp
    simp only [hy, ↓reduceDIte]
    have hi : (⟨(finCongr (Nat.add_comm b a) (Fin.natAdd b i)).val - b, by omega⟩ : Fin a) = i := by
      ext; simp
    rw [hi]
  constructor
  · intro h
    refine ⟨fun ⟨i, j⟩ hij ↦ ?_, fun ⟨i, j⟩ hij ↦ ?_⟩
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (finCongr (Nat.add_comm b a) (Fin.natAdd b i),
          finCongr (Nat.add_comm b a) (Fin.natAdd b j)) ∈ invSet π := by
        rw [mem_invSet_mk, hsymm_ge, hsymm_ge]
        exact ⟨Fin.lt_def.mpr (by simp; exact h1), Subtype.coe_lt_coe.mpr (eS.strictMono h2)⟩
      have hmem' := h hmem
      rw [mem_invSet_mk, skewSumPerm_symm_natAdd, skewSumPerm_symm_natAdd] at hmem'
      exact mem_invSet_mk.mpr ⟨h1, hmem'.2⟩
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (finCongr (Nat.add_comm b a) (Fin.castAdd a i),
          finCongr (Nat.add_comm b a) (Fin.castAdd a j)) ∈ invSet π := by
        rw [mem_invSet_mk, hsymm_lt, hsymm_lt]
        exact ⟨Fin.lt_def.mpr (by simp; exact h1), Subtype.coe_lt_coe.mpr (eSc.strictMono h2)⟩
      have hmem' := h hmem
      rw [mem_invSet_mk, skewSumPerm_symm_castAdd, skewSumPerm_symm_castAdd] at hmem'
      exact mem_invSet_mk.mpr ⟨h1, (Fin.natAdd_lt_natAdd_iff a).mp hmem'.2⟩
  · rintro ⟨h₁, h₂⟩ ⟨x, y⟩ hxy
    rcases mem_invSet_mk.mp hxy with ⟨hlt, hinv⟩
    rw [mem_invSet_mk]
    refine ⟨hlt, ?_⟩
    by_cases hx : x.val < b
    · have hx' : x = finCongr (Nat.add_comm b a) (Fin.castAdd a ⟨x.val, hx⟩) := by ext; simp
      by_cases hy : y.val < b
      · have hy' : y = finCongr (Nat.add_comm b a) (Fin.castAdd a ⟨y.val, hy⟩) := by ext; simp
        rw [hx', hy', hsymm_lt, hsymm_lt] at hinv
        have hlt2 : u₂.symm ⟨y.val, hy⟩ < u₂.symm ⟨x.val, hx⟩ :=
          eSc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hinv)
        have hmem := h₂ (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hlt, hlt2⟩)
        rw [hx', hy', skewSumPerm_symm_castAdd, skewSumPerm_symm_castAdd]
        exact (Fin.natAdd_lt_natAdd_iff a).mpr (mem_invSet_mk.mp hmem).2
      · have hy' : y = finCongr (Nat.add_comm b a) (Fin.natAdd b ⟨y.val - b, by omega⟩) := by
          ext; simp; omega
        rw [hx', hy', skewSumPerm_symm_castAdd, skewSumPerm_symm_natAdd]
        exact Fin.lt_def.mpr (by simp; omega)
    · have hxy_val : x.val < y.val := hlt
      have hy : ¬ y.val < b := by omega
      have hx' : x = finCongr (Nat.add_comm b a) (Fin.natAdd b ⟨x.val - b, by omega⟩) := by
        ext; simp; omega
      have hy' : y = finCongr (Nat.add_comm b a) (Fin.natAdd b ⟨y.val - b, by omega⟩) := by
        ext; simp; omega
      rw [hx', hy', hsymm_ge, hsymm_ge] at hinv
      have hlt1 : u₁.symm ⟨y.val - b, by omega⟩ < u₁.symm ⟨x.val - b, by omega⟩ :=
        eS.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hinv)
      have hmem := h₁ (mem_invSet_mk.mpr
        ⟨Fin.lt_def.mpr (by show x.val - b < y.val - b; omega), hlt1⟩)
      rw [hx', hy', skewSumPerm_symm_natAdd, skewSumPerm_symm_natAdd]
      exact (mem_invSet_mk.mp hmem).2

private lemma shufflePerm_apply_of_mem {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a)
    (u₁ : Perm (Fin a)) (u₂ : Perm (Fin b)) {x : Fin (a + b)} (hx : x ∈ S) :
    shufflePerm S hS u₁ u₂ x =
      finCongr (Nat.add_comm b a) (Fin.natAdd b (u₁ ((S.orderIsoOfFin hS).symm ⟨x, hx⟩))) := by
  change (if hx' : x ∈ S then _ else _) = _
  simp only [hx, ↓reduceDIte]

private lemma shufflePerm_apply_of_notMem {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a)
    (hSc : Sᶜ.card = b) (u₁ : Perm (Fin a)) (u₂ : Perm (Fin b)) {x : Fin (a + b)} (hx : x ∉ S) :
    shufflePerm S hS u₁ u₂ x =
      finCongr (Nat.add_comm b a)
        (Fin.castAdd a (u₂ ((Sᶜ.orderIsoOfFin hSc).symm ⟨x, Finset.mem_compl.mpr hx⟩))) := by
  change (if hx' : x ∈ S then _ else _) = _
  simp only [hx, ↓reduceDIte]

/-- Every permutation `u : Perm (Fin (a + b))` decomposes as `shufflePerm S hS u₁ u₂`. -/
private lemma exists_shufflePerm {a b : ℕ} (u : Perm (Fin (a + b))) :
    ∃ (S : Finset (Fin (a + b))) (hS : S.card = a) (u₁ : Perm (Fin a)) (u₂ : Perm (Fin b)),
      u = shufflePerm S hS u₁ u₂ := by
  let S : Finset (Fin (a + b)) := Finset.univ.filter fun x ↦ b ≤ (u x).val
  have hS : S.card = a := calc
    S.card = (Finset.range a).card :=
      Finset.card_bij (fun x _ ↦ (u x).val - b)
        (fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          exact u.injective (Fin.ext (by omega)))
        (fun k hk ↦ by
          have hkb : b + k < a + b := by have := Finset.mem_range.mp hk; omega
          refine ⟨u.symm ⟨b + k, hkb⟩, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            omega
          · simp only [Equiv.apply_symm_apply]; omega)
    _ = a := Finset.card_range a
  have hSc : Sᶜ.card = b := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let u₁ : Perm (Fin a) :=
    { toFun := fun i ↦ ⟨(u (eS i).val).val - b, by
        have := (Finset.mem_filter.mp (eS i).property).2; omega⟩
      invFun := fun i ↦ eS.symm ⟨u.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i)), by
        simp [S]⟩
      left_inv := fun i ↦ by
        have h1 := (Finset.mem_filter.mp (eS i).property).2
        have hlt_a : (u (eS i).val).val - b < a := by omega
        have heq : finCongr (Nat.add_comm b a)
            (Fin.natAdd b (⟨(u (eS i).val).val - b, hlt_a⟩ : Fin a)) = u (eS i).val := by
          ext; simp; omega
        change eS.symm ⟨u.symm (finCongr (Nat.add_comm b a)
          (Fin.natAdd b ⟨(u (eS i).val).val - b, hlt_a⟩)), _⟩ = i
        have hsub : (⟨u.symm (finCongr (Nat.add_comm b a)
            (Fin.natAdd b ⟨(u (eS i).val).val - b, hlt_a⟩)), by simp [S]⟩ : {z // z ∈ S}) = eS i := by
          apply Subtype.ext
          change u.symm _ = (eS i).val
          rw [heq, Equiv.symm_apply_apply]
        rw [hsub, OrderIso.symm_apply_apply]
      right_inv := fun i ↦ by
        ext
        simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega }
  let u₂ : Perm (Fin b) :=
    { toFun := fun j ↦ ⟨(u (eSc j).val).val, by
        have hnot := Finset.mem_compl.mp (eSc j).property
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot⟩
      invFun := fun j ↦ eSc.symm ⟨u.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j)), by
        simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd, not_le]
        exact j.isLt⟩
      left_inv := fun j ↦ by
        have hlt_b : (u (eSc j).val).val < b := by
          have hnot := Finset.mem_compl.mp (eSc j).property
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot
        have heq : finCongr (Nat.add_comm b a)
            (Fin.castAdd a (⟨(u (eSc j).val).val, hlt_b⟩ : Fin b)) = u (eSc j).val := by
          ext; rfl
        change eSc.symm ⟨u.symm (finCongr (Nat.add_comm b a)
          (Fin.castAdd a ⟨(u (eSc j).val).val, hlt_b⟩)), _⟩ = j
        have hsub : (⟨u.symm (finCongr (Nat.add_comm b a)
            (Fin.castAdd a ⟨(u (eSc j).val).val, hlt_b⟩)), by
              simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd, not_le]
              exact hlt_b⟩ : {z // z ∈ Sᶜ}) = eSc j := by
          apply Subtype.ext
          change u.symm _ = (eSc j).val
          rw [heq, Equiv.symm_apply_apply]
        rw [hsub, OrderIso.symm_apply_apply]
      right_inv := fun j ↦ by
        ext
        simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd] }
  refine ⟨S, hS, u₁, u₂, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · have hxb : b ≤ (u x).val := (Finset.mem_filter.mp hx).2
    rw [shufflePerm_apply_of_mem S hS u₁ u₂ hx]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, u₁, Equiv.coe_fn_mk]
    dsimp only [eS]
    rw [OrderIso.apply_symm_apply]
    dsimp only
    omega
  · rw [shufflePerm_apply_of_notMem S hS hSc u₁ u₂ hx]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, u₂, Equiv.coe_fn_mk]
    dsimp only [eSc]
    rw [OrderIso.apply_symm_apply]

/-- **Skew-sum product formula**:
`F(Λ_{α ⊖ β}, q) = qBinom a b * F(Λ_α, q) * F(Λ_β, q)`. -/
public theorem rankGenLower_skewSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    rankGenLower (skewSumPerm α β) = qBinom a b * rankGenLower α * rankGenLower β := by
  classical
  let Pset := (Finset.univ : Finset (Fin (a + b))).powersetCard a
  rw [rankGenLower, qBinom, rankGenLower, rankGenLower,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p hp ↦ shufflePerm p.1.1
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1).2
      p.1.2 p.2) ?_ ?_ ?_ ?_
  · intro ⟨⟨S, u₁⟩, u₂⟩ hp
    simp only [Finset.mem_product, mem_lowerInterval] at hp ⊢
    exact shufflePerm_weakLE_skewSumPerm S _ |>.mpr ⟨hp.1.2, hp.2⟩
  · intro ⟨⟨S₁, u₁⟩, u₂⟩ hp₁ ⟨⟨S₂, v₁⟩, v₂⟩ hp₂ heq
    have hS₁ : S₁.card = a :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₁).1).1).2
    have hS₂ : S₂.card = a :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hp₂).1).1).2
    have hSeq : S₁ = S₂ := by
      ext x
      have hx := congrArg (fun f ↦ b ≤ (f x).val) heq
      have hmem (S : Finset (Fin (a + b))) (hS : S.card = a) (w₁ : Perm (Fin a)) (w₂ : Perm (Fin b)) :
          b ≤ (shufflePerm S hS w₁ w₂ x).val ↔ x ∈ S := by
        have hSc : Sᶜ.card = b := by
          have := Finset.card_add_card_compl S
          rw [Fintype.card_fin, hS] at this; omega
        by_cases h : x ∈ S
        · rw [shufflePerm_apply_of_mem S hS w₁ w₂ h]; simp [h]
        · rw [shufflePerm_apply_of_notMem S hS hSc w₁ w₂ h]
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, h, iff_false, not_le]
          exact (w₂ _).isLt
      rw [hmem S₁ hS₁ u₁ u₂, hmem S₂ hS₂ v₁ v₂] at hx
      exact eq_iff_iff.mp hx
    subst hSeq
    have hu₁ : u₁ = v₁ := by
      ext i
      let eS := S₁.orderIsoOfFin hS₁
      have hx := congrArg (fun f ↦ (f (eS i).val).val) heq
      have hval (w₁ : Perm (Fin a)) (w₂ : Perm (Fin b)) :
          (shufflePerm S₁ hS₁ w₁ w₂ (eS i).val).val = b + (w₁ i).val := by
        have hm : (eS i).val ∈ S₁ := (eS i).property
        rw [shufflePerm_apply_of_mem S₁ hS₁ w₁ w₂ hm]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        have hsub : (⟨(eS i).val, hm⟩ : {z // z ∈ S₁}) = eS i := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
      rw [hval u₁ u₂, hval v₁ v₂] at hx
      omega
    have hu₂ : u₂ = v₂ := by
      ext j
      have hSc : S₁ᶜ.card = b := by
        have := Finset.card_add_card_compl S₁
        rw [Fintype.card_fin, hS₁] at this
        omega
      let eSc := S₁ᶜ.orderIsoOfFin hSc
      have hx := congrArg (fun f ↦ (f (eSc j).val).val) heq
      have hval (w₁ : Perm (Fin a)) (w₂ : Perm (Fin b)) :
          (shufflePerm S₁ hS₁ w₁ w₂ (eSc j).val).val = (w₂ j).val := by
        have hm : (eSc j).val ∉ S₁ := Finset.mem_compl.mp (eSc j).property
        rw [shufflePerm_apply_of_notMem S₁ hS₁ hSc w₁ w₂ hm]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        have hsub : (⟨(eSc j).val, Finset.mem_compl.mpr hm⟩ : {z // z ∈ S₁ᶜ}) = eSc j :=
          Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
      rw [hval u₁ u₂, hval v₁ v₂] at hx
      exact hx
    exact Prod.ext (Prod.ext rfl hu₁) hu₂
  · intro u hu
    rcases exists_shufflePerm u with ⟨S, hS, u₁, u₂, rfl⟩
    have hle := (shufflePerm_weakLE_skewSumPerm S hS).mp (mem_lowerInterval.mp hu)
    refine ⟨((S, u₁), u₂), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_lowerInterval]
    exact ⟨⟨hS, hle.1⟩, hle.2⟩
  · intro ⟨⟨S, u₁⟩, u₂⟩ hp
    rw [length_shufflePerm, pow_add, pow_add]

/-! ## Closure of rank-symmetry under direct and skew sums -/

public theorem isRankSymmetric_directSumPerm {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsRankSymmetric α) (hβ : IsRankSymmetric β) :
    IsRankSymmetric (directSumPerm α β) := by
  rw [IsRankSymmetric, rankGenLower_directSumPerm]
  exact palindromicPoly_mul hα hβ

public theorem isRankSymmetric_skewSumPerm {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsRankSymmetric α) (hβ : IsRankSymmetric β) :
    IsRankSymmetric (skewSumPerm α β) := by
  rw [IsRankSymmetric, rankGenLower_skewSumPerm]
  exact palindromicPoly_mul (palindromicPoly_mul (palindromicPoly_qBinom a b) hα) hβ

/-! ## Fan Wei's main theorems for separable permutations -/

/-- Upper rank generating function of a direct sum `α ⊕ β`. -/
public theorem rankGenUpper_directSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    rankGenUpper (directSumPerm α β) = qBinom b a * rankGenUpper β * rankGenUpper α := by
  rw [rankGenUpper_eq_reverse_mul_reversePerm, directSumPerm_mul_reversePerm,
    rankGenLower_castPerm, rankGenLower_skewSumPerm]
  rw [reverse_mul_of_domain, reverse_mul_of_domain,
    (palindromicPoly_iff_reverse _).mp (palindromicPoly_qBinom b a),
    ← rankGenUpper_eq_reverse_mul_reversePerm, ← rankGenUpper_eq_reverse_mul_reversePerm]

/-- Upper rank generating function of a skew sum `α ⊖ β`. -/
public theorem rankGenUpper_skewSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    rankGenUpper (skewSumPerm α β) = rankGenUpper β * rankGenUpper α := by
  rw [rankGenUpper_eq_reverse_mul_reversePerm, skewSumPerm_mul_reversePerm,
    rankGenLower_castPerm, rankGenLower_directSumPerm, reverse_mul_of_domain,
    ← rankGenUpper_eq_reverse_mul_reversePerm, ← rankGenUpper_eq_reverse_mul_reversePerm]

/-- Inductive core of Wei's theorem on a `SeparatingTree`. -/
private theorem separatingTree_product_and_symmetric :
    ∀ {n : ℕ} (t : SeparatingTree n),
      rankGenLower t.toPerm * rankGenUpper t.toPerm = qFact n ∧
      IsRankSymmetric t.toPerm := by
  intro n t
  induction t with
  | leaf =>
    have hlow : rankGenLower (1 : Perm (Fin 1)) = 1 := by
      have huniv : lowerInterval (1 : Perm (Fin 1)) = {1} := by
        ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenLower, huniv]
    have hup : rankGenUpper (1 : Perm (Fin 1)) = 1 := by
      have huniv : upperInterval (1 : Perm (Fin 1)) = {1} := by
        ext u; simp [mem_upperInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenUpper, huniv]
    refine ⟨?_, ?_⟩
    · simp [SeparatingTree.toPerm, hlow, hup, qFact, qInt]
    · simp [SeparatingTree.toPerm, IsRankSymmetric, hlow, palindromicPoly_one]
  | @directSum a b t₁ t₂ ih₁ ih₂ =>
    refine ⟨?_, isRankSymmetric_directSumPerm ih₁.2 ih₂.2⟩
    change rankGenLower (directSumPerm t₁.toPerm t₂.toPerm) *
      rankGenUpper (directSumPerm t₁.toPerm t₂.toPerm) = qFact (a + b)
    rw [rankGenLower_directSumPerm, rankGenUpper_directSumPerm]
    calc rankGenLower t₁.toPerm * rankGenLower t₂.toPerm *
          (qBinom b a * rankGenUpper t₂.toPerm * rankGenUpper t₁.toPerm)
        = qBinom b a * (rankGenLower t₂.toPerm * rankGenUpper t₂.toPerm) *
            (rankGenLower t₁.toPerm * rankGenUpper t₁.toPerm) := by ring
      _ = qBinom b a * qFact b * qFact a := by rw [ih₁.1, ih₂.1]
      _ = qFact (b + a) := qBinom_mul_qFact_mul_qFact b a
      _ = qFact (a + b) := by rw [Nat.add_comm]
  | @skewSum a b t₁ t₂ ih₁ ih₂ =>
    refine ⟨?_, isRankSymmetric_skewSumPerm ih₁.2 ih₂.2⟩
    change rankGenLower (skewSumPerm t₁.toPerm t₂.toPerm) *
      rankGenUpper (skewSumPerm t₁.toPerm t₂.toPerm) = qFact (a + b)
    rw [rankGenLower_skewSumPerm, rankGenUpper_skewSumPerm]
    calc qBinom a b * rankGenLower t₁.toPerm * rankGenLower t₂.toPerm *
          (rankGenUpper t₂.toPerm * rankGenUpper t₁.toPerm)
        = qBinom a b * (rankGenLower t₁.toPerm * rankGenUpper t₁.toPerm) *
            (rankGenLower t₂.toPerm * rankGenUpper t₂.toPerm) := by ring
      _ = qBinom a b * qFact a * qFact b := by rw [ih₁.1, ih₂.1]
      _ = qFact (a + b) := qBinom_mul_qFact_mul_qFact a b

/-- **Stanley / Wei product formula (Theorem 3.1 in Wei 2012)**:
for every separable permutation `π ∈ S_n`, `F(Λ_π, q) * F(V_π, q) = [n]!_q`. -/
public theorem rankGen_mul_eq_qFact_of_separable {π : Perm (Fin n)}
    (h : IsSeparable π) :
    rankGenLower π * rankGenUpper π = qFact n := by
  cases n with
  | zero =>
    have hπ : π = 1 := Subsingleton.elim π 1
    subst hπ
    have hlow : rankGenLower (1 : Perm (Fin 0)) = 1 := by
      have huniv : lowerInterval (1 : Perm (Fin 0)) = {1} := by
        ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenLower, huniv]
    have hup : rankGenUpper (1 : Perm (Fin 0)) = 1 := by
      have huniv : upperInterval (1 : Perm (Fin 0)) = {1} := by
        ext u; simp [mem_upperInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenUpper, huniv]
    simp [hlow, hup, qFact]
  | succ m =>
    rcases exists_separatingTree (Nat.succ_pos m) h with ⟨t, rfl⟩
    exact (separatingTree_product_and_symmetric t).1

/-- **Separable ⇒ rank-symmetric (Corollary 3.11 in Wei 2012)**. -/
public theorem isRankSymmetric_of_separable {π : Perm (Fin n)}
    (h : IsSeparable π) : IsRankSymmetric π := by
  cases n with
  | zero =>
    have hπ : π = 1 := Subsingleton.elim π 1
    subst hπ
    have hlow : rankGenLower (1 : Perm (Fin 0)) = 1 := by
      have huniv : lowerInterval (1 : Perm (Fin 0)) = {1} := by
        ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenLower, huniv]
    simp [IsRankSymmetric, hlow, palindromicPoly_one]
  | succ m =>
    rcases exists_separatingTree (Nat.succ_pos m) h with ⟨t, rfl⟩
    exact (separatingTree_product_and_symmetric t).2

/-- **Separable ⇒ `F(Λ_π, q)` divides `[n]!_q`**. -/
public theorem rankGenLower_dvd_qFact_of_separable {π : Perm (Fin n)}
    (h : IsSeparable π) : ∃ q : Polynomial ℤ, qFact n = rankGenLower π * q :=
  ⟨rankGenUpper π, (rankGen_mul_eq_qFact_of_separable h).symm⟩

end WeakBruhat
