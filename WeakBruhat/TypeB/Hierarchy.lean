/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.Separable

/-!
# Complete Strict Hierarchy in Type `B_n`: Universal Obstruction, Sharp Thresholds, and `I_m`

This file establishes the complete four-level strict hierarchy in Coxeter Type `B_n`,
proving every phase-transition threshold is **sharp**:

$$\mathrm{IsTreeSeparableB} \;\subseteq\; \mathrm{SplitsB} \;\subsetneq\;
  \mathbf{26_B(b)}\;(F \mid W_{B_n}) \;\subsetneq\;
  \mathbf{26_B(c)}\;(\text{cyclotomic product}) \;\subsetneq\;
  \mathbf{26_B(a)}\;(\text{rank-symmetric}).$$

Main theorems proved in this file (zero `sorry`, zero `native_decide`, standard axioms only):

1. **New Universal `Φ₂`-Quotient Cyclotomic Obstruction**:
   * `isCyclotomicProduct_of_qInt_two_mul`: if `IsCyclotomicProduct (qInt 2 * Q)`, then
     `IsCyclotomicProduct Q`.
   * `eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul`: if `IsCyclotomicProduct (qInt 2 * Q)`,
     then `0 ≤ Q.eval (-1)` — ruling out cyclotomicity even when `P(-1) = 0` renders the
     naive `P(-1) ≥ 0` obstruction blind!
2. **Sharp Infinite Separation `26_B(b) ⊊ 26_B(c)` for ALL `n ≥ 2`**:
   * `chainZ m = (1, …, m, -(m+2), m+1) ∈ B_{m+2}` satisfies `rankGenLowerB (chainZ m) = [2m+3]_q`,
     hence `IsCyclotomicProduct` yet `¬ DividesPoincareB (chainZ m)` (`Φ_{2m+3} ∤ W_{B_{m+2}}`).
   * `exists_isCyclotomicProductB_not_dividesPoincareB`: sharp threshold `n = 2`.
3. **Sharp Infinite Separation `SplitsB ⊊ 26_B(b)` for ALL `n ≥ 3` + `B₃` Polynomial-Set Separation**:
   * `nonSepDivY m = directSumB (chainZ 0) (1 : Perm (Fin (m + 1))) ∈ B_{m+3}` satisfies
     `rankGenLowerB = [3]_q ∣ W_{B_{m+3}}` yet `¬ SplitsB` (`9 ≠ 8` at `q = 1`).
   * `exists_dividesPoincareB_not_splitsB`: sharp threshold `n = 3`.
   * `permB3PolySep = (3, -2, 1) ∈ B_3` has `F = [3]_q (1 + q²) ∣ W_{B_3}` yet **NO** element
     `u ∈ B_3` with `SplitsB u` realizes this polynomial (`b3_polynomial_set_separation`).
4. **Sharp Infinite Separation `26_B(c) ⊊ 26_B(a)` for ALL `n ≥ 4` (Growing-Degree `F(-1) = 0` Unimodal Family)**:
   * `invFamilyI m = (1, …, m+1, -(m+4), m+3, -(m+2)) ∈ B_{m+4}` is an involution (`invFamilyI_inv`),
     satisfies the exact closed-form factorization
     $$F(\Lambda_{I_m}, q) = [2]_q \cdot \Big(\sum_{j=0}^{2m+4} q^{2j} + q \Big(\sum_{i=0}^{m+1} q^{2i}\Big)\Big(\sum_{j=0}^{m+2} q^{2j}\Big)\Big),$$
     has `F(Λ_{I_m}, -1) = 0` (evading `P(-1) ≥ 0`), is **always rank-symmetric and rank-unimodal**
     (`isRankSymmetricUnimodalB_invFamilyI`), yet satisfies `¬ IsCyclotomicProduct` for every `m : ℕ`
     via the new `Φ₂`-quotient obstruction `Q_m(-1) = -(m² + 3m + 1) < 0`!
5. **Sharpness Collapse at `n = 1` & Unified Flagship Theorem `strict_hierarchy_26B`**.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Universal `Φ₂`-Quotient Cyclotomic Obstruction -/

private lemma monic_of_isCyclotomicProduct {P : Polynomial ℤ} (hP : IsCyclotomicProduct P) :
    P.Monic := by
  rcases hP with ⟨s, hs, rfl⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.cyclotomic.monic d ℤ).mul
      (ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk))

/-- **Universal `Φ₂`-Quotient Stability**: if `[2]_q * Q` is a product of cyclotomic polynomials
`Φ_d` (`d ≥ 2`), then `Q` itself is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public theorem isCyclotomicProduct_of_qInt_two_mul {Q : Polynomial ℤ}
    (h : IsCyclotomicProduct (qInt 2 * Q)) : IsCyclotomicProduct Q := by
  have hM : (qInt 2 * Q).Monic := monic_of_isCyclotomicProduct h
  have h2 : (qInt 2).Monic := monic_qInt (by omega)
  have hQM : Q.Monic := by
    rw [Polynomial.Monic] at hM h2 ⊢
    rw [Polynomial.leadingCoeff_mul, h2, one_mul] at hM
    exact hM
  exact isCyclotomicProduct_of_dvd_of_monic hQM ⟨qInt 2, mul_comm _ _⟩ h

/-- **Universal `Φ₂`-Quotient Cyclotomic Obstruction**:
if `P = (1 + X) * Q` is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`), then `Q(-1) ≥ 0`.
This provides an infinite algebraic obstruction even when `P(-1) = 0` defeats `P(-1) ≥ 0`. -/
public theorem eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul {Q : Polynomial ℤ}
    (h : IsCyclotomicProduct (qInt 2 * Q)) : 0 ≤ Q.eval (-1) :=
  eval_neg_one_nonneg_of_isCyclotomicProduct (isCyclotomicProduct_of_qInt_two_mul h)

/-! ## Section 2: Sharp Separation `26_B(b) ⊊ 26_B(c)` for ALL `n ≥ 2` via `chainZ m` -/

/-- The chain element `Z_m = (1, …, m, -(m+2), m+1) ∈ B_{m+2}` (`n = m + 2 ≥ 2`). -/
public def chainZ (m : ℕ) : PermB (m + 2) where
  absPerm := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩
  isNeg := fun i ↦ decide (i.val = m)

private lemma chainZ_inv_entry_lt {m : ℕ} (i : Fin (m + 2)) (hi : i.val < m) :
    (chainZ m)⁻¹.entry i = (i.val + 1 : ℤ) := by
  have h1 : i ≠ ⟨m, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have h2 : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hsymm : (chainZ m).absPerm⁻¹ i = i := by
    change (Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩).symm i = i
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hneg : (chainZ m)⁻¹.isNeg i = false := by
    rw [PermB.inv_isNeg, hsymm]
    simp [chainZ, show i.val ≠ m by omega]
  simp [PermB.entry, PermB.inv_absPerm, hsymm, hneg]

private lemma chainZ_inv_entry_m (m : ℕ) :
    (chainZ m)⁻¹.entry ⟨m, by omega⟩ = (m + 2 : ℤ) := by
  have hsymm : (chainZ m).absPerm⁻¹ ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
    change (Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩).symm ⟨m, by omega⟩ = _
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have hneg : (chainZ m)⁻¹.isNeg ⟨m, by omega⟩ = false := by
    rw [PermB.inv_isNeg, hsymm]; simp [chainZ]
  simp [PermB.entry, PermB.inv_absPerm, hsymm, hneg]
  omega

private lemma chainZ_inv_entry_last (m : ℕ) :
    (chainZ m)⁻¹.entry ⟨m + 1, by omega⟩ = -(m + 1 : ℤ) := by
  have hsymm : (chainZ m).absPerm⁻¹ ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
    change (Equiv.swap (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩).symm ⟨m + 1, by omega⟩ = _
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
  have hneg : (chainZ m)⁻¹.isNeg ⟨m + 1, by omega⟩ = true := by
    rw [PermB.inv_isNeg, hsymm]; simp [chainZ]
  simp [PermB.entry, PermB.inv_absPerm, hsymm, hneg]

private lemma weakLEB_chainZ_iff {m : ℕ} {u : PermB (m + 2)} :
    u ≤ᴮ chainZ m ↔
      (∀ i : Fin (m + 2), i.val ≤ m → 0 < u⁻¹.entry i) ∧
      (∀ i j : Fin (m + 2), i < j → j.val ≤ m → u⁻¹.entry i < u⁻¹.entry j) ∧
      0 < u⁻¹.entry ⟨m, by omega⟩ + u⁻¹.entry ⟨m + 1, by omega⟩ := by
  rw [weakLEB_iff_rootInvSetB]
  constructor
  · rintro ⟨hs, hd, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      by_contra hle
      have hne := u⁻¹.entry_ne_zero i
      have hlt : u⁻¹.entry i < 0 := by omega
      have hmem := mem_shortInvSetB.mp (hs (mem_shortInvSetB.mpr hlt))
      by_cases him : i.val < m
      · rw [chainZ_inv_entry_lt i him] at hmem; omega
      · have hieq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq, chainZ_inv_entry_m] at hmem; omega
    · intro i j hij hj
      by_contra hle
      have hne : u⁻¹.entry i ≠ u⁻¹.entry j := fun h ↦ by
        have h1 := congrArg Int.natAbs h
        rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
        exact ne_of_lt hij (u⁻¹.absPerm.injective (Fin.ext (by omega)))
      have hgt : u⁻¹.entry j < u⁻¹.entry i := by omega
      have hmem := (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr ⟨hij, hgt⟩))).2
      have hi : i.val < m := by have : i.val < j.val := hij; omega
      rw [chainZ_inv_entry_lt i hi] at hmem
      by_cases hjm : j.val < m
      · rw [chainZ_inv_entry_lt j hjm] at hmem
        have : i.val < j.val := hij; omega
      · have hjeq : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, chainZ_inv_entry_m] at hmem; omega
    · by_contra hle
      have hne : u⁻¹.entry ⟨m, by omega⟩ + u⁻¹.entry ⟨m + 1, by omega⟩ ≠ 0 := fun h ↦ by
        have h1 : (u⁻¹.entry ⟨m, by omega⟩).natAbs = (u⁻¹.entry ⟨m + 1, by omega⟩).natAbs := by omega
        rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
        have h2 : (u⁻¹.absPerm ⟨m, by omega⟩).val = (u⁻¹.absPerm ⟨m + 1, by omega⟩).val := by omega
        have heq := u⁻¹.absPerm.injective (Fin.ext h2)
        have h3 := congrArg Fin.val heq; dsimp at h3; omega
      have hlt : u⁻¹.entry ⟨m, by omega⟩ + u⁻¹.entry ⟨m + 1, by omega⟩ < 0 := by omega
      have hmem := (mem_sumInvSetB_mk.mp (hsum (mem_sumInvSetB_mk.mpr
        ⟨by rw [Fin.lt_def]; simp, hlt⟩))).2
      rw [chainZ_inv_entry_m, chainZ_inv_entry_last] at hmem
      omega
  · rintro ⟨hpos, hinc, hlast⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hlt := mem_shortInvSetB.mp hi
      have hge : ¬ i.val ≤ m := fun h ↦ by have := hpos i h; omega
      have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hieq, mem_shortInvSetB, chainZ_inv_entry_last]; omega
    · intro ⟨i, j⟩ hij
      rcases mem_diffInvSetB_mk.mp hij with ⟨hlt, hgt⟩
      have hge : ¬ j.val ≤ m := fun h ↦ by have := hinc i j hlt h; omega
      have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      rw [mem_diffInvSetB_mk, hjeq, chainZ_inv_entry_last]
      refine ⟨hjeq ▸ hlt, ?_⟩
      by_cases hi : i.val < m
      · rw [chainZ_inv_entry_lt i hi]; omega
      · have hieq : i = ⟨m, by omega⟩ :=
          Fin.ext (by have : i.val < j.val := hlt; rw [hjeq] at this; dsimp at this ⊢; omega)
        rw [hieq, chainZ_inv_entry_m]; omega
    · intro ⟨i, j⟩ hij
      rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hadd⟩
      have hge : ¬ j.val ≤ m := fun h ↦ by
        have h1 := hpos i (by have : i.val < j.val := hlt; omega)
        have h2 := hpos j h
        omega
      have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      have hi : i.val < m := by
        by_contra hgei
        have hieq : i = ⟨m, by omega⟩ :=
          Fin.ext (by have : i.val < j.val := hlt; rw [hjeq] at this; dsimp at this ⊢; omega)
        rw [hieq, hjeq] at hadd; omega
      rw [mem_sumInvSetB_mk, hjeq, chainZ_inv_entry_lt i hi, chainZ_inv_entry_last]
      exact ⟨hjeq ▸ hlt, by omega⟩

/-- Helper constructing the element of `Λ_{chainZ m}` with last-coordinate absolute value `k`
and sign `negLast`. -/
private noncomputable def chainZElemAux (m : ℕ) (k : Fin (m + 2)) (negLast : Bool) : PermB (m + 2) :=
  let f : Fin (m + 2) → Fin (m + 2) := fun i ↦
    if hi : i.val = m + 1 then k
    else if i.val < k.val then ⟨i.val, by omega⟩
    else ⟨i.val + 1, by have := i.isLt; omega⟩
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j hEq
    dsimp only [f] at hEq
    split_ifs at hEq with h1 h2 h3 h4 h5 h6
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · exact Fin.ext (congrArg Fin.val hEq)
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · have := congrArg Fin.val hEq; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
  (⟨Equiv.ofBijective f hbij, fun i ↦ if i.val = m + 1 then negLast else false⟩ : PermB (m + 2))⁻¹

private lemma chainZElemAux_inv_entry_le (m : ℕ) (k : Fin (m + 2)) (negLast : Bool)
    (i : Fin (m + 2)) (hi : i.val ≤ m) :
    (chainZElemAux m k negLast)⁻¹.entry i =
      if i.val < k.val then (i.val + 1 : ℤ) else (i.val + 2 : ℤ) := by
  have hne : i.val ≠ m + 1 := by omega
  simp only [chainZElemAux, inv_inv, PermB.entry, Equiv.ofBijective_apply, hne, ↓reduceDIte,
    ↓reduceIte, Bool.false_eq_true]
  split_ifs
  · simp
  · simp; ring

private lemma chainZElemAux_inv_entry_last (m : ℕ) (k : Fin (m + 2)) (negLast : Bool) :
    (chainZElemAux m k negLast)⁻¹.entry ⟨m + 1, by omega⟩ =
      if negLast then -(k.val + 1 : ℤ) else (k.val + 1 : ℤ) := by
  simp [chainZElemAux, PermB.entry]

/-- Construct the unique element of `Λ_{chainZ m}` of length `r ∈ Fin (2 * m + 3)`. -/
private noncomputable def chainZElem (m : ℕ) (r : Fin (2 * m + 3)) : PermB (m + 2) :=
  chainZElemAux m
    (if hr : r.val ≤ m + 1 then ⟨m + 1 - r.val, by omega⟩ else ⟨r.val - (m + 2), by omega⟩)
    (decide (m + 1 < r.val))

private lemma lengthB_chainZElem (m : ℕ) (r : Fin (2 * m + 3)) :
    lengthB (chainZElem m r) = r.val := by
  let k : Fin (m + 2) :=
    if hr : r.val ≤ m + 1 then ⟨m + 1 - r.val, by omega⟩ else ⟨r.val - (m + 2), by omega⟩
  let u := chainZElem m r
  have hu_def : u = chainZElemAux m k (decide (m + 1 < r.val)) := rfl
  have hpos_i : ∀ i : Fin (m + 2), i.val ≤ m → u⁻¹.entry i =
      if i.val < k.val then (i.val + 1 : ℤ) else (i.val + 2 : ℤ) := fun i hi ↦ by
    rw [hu_def]; exact chainZElemAux_inv_entry_le m k _ i hi
  have hlast_pos : r.val ≤ m + 1 → u⁻¹.entry ⟨m + 1, by omega⟩ = (k.val + 1 : ℤ) := by
    intro hr
    have hnot : ¬ (m + 1 < r.val) := by omega
    rw [hu_def, chainZElemAux_inv_entry_last]; simp [hnot]
  have hlast_neg : m + 1 < r.val → u⁻¹.entry ⟨m + 1, by omega⟩ = -(k.val + 1 : ℤ) := by
    intro hr
    rw [hu_def, chainZElemAux_inv_entry_last]; simp [hr]
  by_cases hr : r.val ≤ m + 1
  · have hshort : shortInvSetB u = ∅ := by
      ext i; simp only [mem_shortInvSetB, Finset.notMem_empty, iff_false]
      by_cases hi : i.val ≤ m
      · rw [hpos_i i hi]; split_ifs <;> omega
      · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hieq, hlast_pos hr]; omega
    have hsum : sumInvSetB u = ∅ := by
      ext ⟨i, j⟩; simp only [mem_sumInvSetB_mk, Finset.notMem_empty, iff_false, not_and]
      intro hlt
      have h1 : 0 < u⁻¹.entry i := by
        rw [hpos_i i (by have : i.val < j.val := hlt; have := j.isLt; omega)]
        split_ifs <;> omega
      have h2 : 0 < u⁻¹.entry j := by
        by_cases hj : j.val ≤ m
        · rw [hpos_i j hj]; split_ifs <;> omega
        · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [hjeq, hlast_pos hr]; omega
      omega
    have hdiff : (diffInvSetB u).card = r.val := by
      have hkval : k.val = m + 1 - r.val := by simp [k, hr]
      refine (Finset.card_bij (s := diffInvSetB u) (t := Finset.Ico k.val (m + 1))
        (fun p _ ↦ p.1.val) ?_ ?_ ?_).trans (by rw [Nat.card_Ico]; omega)
      · intro ⟨i, j⟩ hp
        rcases mem_diffInvSetB_mk.mp hp with ⟨hlt, hgt⟩
        have hltv : i.val < j.val := hlt
        have hjeq : j = ⟨m + 1, by omega⟩ := by
          by_contra hne
          have hjle : j.val ≤ m := by
            have := j.isLt
            have hnv : j.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          rw [hpos_i i (by omega), hpos_i j hjle] at hgt
          split_ifs at hgt <;> omega
        rw [hpos_i i (by rw [hjeq] at hltv; dsimp at hltv; omega), hjeq, hlast_pos hr] at hgt
        have hi_ge : k.val ≤ i.val := by
          by_contra hlti
          have hlti' : i.val < k.val := by omega
          simp only [hlti', ↓reduceIte] at hgt; omega
        exact Finset.mem_Ico.mpr ⟨by omega, by rw [hjeq] at hltv; dsimp at hltv; omega⟩
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
        dsimp only at hEq
        have hj1 : j₁ = ⟨m + 1, by omega⟩ := by
          rcases mem_diffInvSetB_mk.mp h1 with ⟨hlt, hgt⟩
          by_contra hne
          have hjle : j₁.val ≤ m := by
            have := j₁.isLt
            have hnv : j₁.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₁.val < j₁.val := hlt
          rw [hpos_i i₁ (by omega), hpos_i j₁ hjle] at hgt
          split_ifs at hgt <;> omega
        have hj2 : j₂ = ⟨m + 1, by omega⟩ := by
          rcases mem_diffInvSetB_mk.mp h2 with ⟨hlt, hgt⟩
          by_contra hne
          have hjle : j₂.val ≤ m := by
            have := j₂.isLt
            have hnv : j₂.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₂.val < j₂.val := hlt
          rw [hpos_i i₂ (by omega), hpos_i j₂ hjle] at hgt
          split_ifs at hgt <;> omega
        exact Prod.ext (Fin.ext hEq) (hj1.trans hj2.symm)
      · intro t ht
        rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
        refine ⟨(⟨t, by omega⟩, ⟨m + 1, by omega⟩), ?_, rfl⟩
        rw [mem_diffInvSetB_mk, hpos_i ⟨t, by omega⟩ (by dsimp; omega), hlast_pos hr]
        refine ⟨by rw [Fin.lt_def]; dsimp; omega, ?_⟩
        have hnot : ¬ (t < k.val) := by omega
        dsimp; simp only [hnot, ↓reduceIte]; omega
    change (shortInvSetB u).card + (diffInvSetB u).card + (sumInvSetB u).card = r.val
    simp [hshort, hsum, hdiff]
  · have hgt : m + 1 < r.val := by omega
    have hkval : k.val = r.val - (m + 2) := by simp [k, hr]
    have hshort : shortInvSetB u = {⟨m + 1, by omega⟩} := by
      ext i; simp only [mem_shortInvSetB, Finset.mem_singleton]
      by_cases hi : i.val ≤ m
      · rw [hpos_i i hi]
        have hne : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, iff_false]; split_ifs <;> omega
      · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hieq, hlast_neg hgt]; simp; omega
    have hdiff : (diffInvSetB u).card = m + 1 := by
      refine (Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_).trans (Finset.card_range (m + 1))
      · intro ⟨i, j⟩ hp
        rcases mem_diffInvSetB_mk.mp hp with ⟨hlt, _⟩
        have hltv : i.val < j.val := hlt; have hjlt := j.isLt
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
        dsimp only at hEq
        have hj1 : j₁ = ⟨m + 1, by omega⟩ := by
          rcases mem_diffInvSetB_mk.mp h1 with ⟨hlt, hgt1⟩
          by_contra hne
          have hjle : j₁.val ≤ m := by
            have := j₁.isLt
            have hnv : j₁.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₁.val < j₁.val := hlt
          rw [hpos_i i₁ (by omega), hpos_i j₁ hjle] at hgt1; split_ifs at hgt1 <;> omega
        have hj2 : j₂ = ⟨m + 1, by omega⟩ := by
          rcases mem_diffInvSetB_mk.mp h2 with ⟨hlt, hgt2⟩
          by_contra hne
          have hjle : j₂.val ≤ m := by
            have := j₂.isLt
            have hnv : j₂.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₂.val < j₂.val := hlt
          rw [hpos_i i₂ (by omega), hpos_i j₂ hjle] at hgt2; split_ifs at hgt2 <;> omega
        exact Prod.ext (Fin.ext hEq) (hj1.trans hj2.symm)
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨(⟨t, by omega⟩, ⟨m + 1, by omega⟩), ?_, rfl⟩
        rw [mem_diffInvSetB_mk, hpos_i ⟨t, by omega⟩ (by dsimp; omega), hlast_neg hgt]
        refine ⟨by rw [Fin.lt_def]; dsimp; omega, ?_⟩
        dsimp; split_ifs <;> omega
    have hsum : (sumInvSetB u).card = k.val := by
      refine (Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_).trans (Finset.card_range k.val)
      · intro ⟨i, j⟩ hp
        rcases mem_sumInvSetB_mk.mp hp with ⟨hlt, hadd⟩
        have hltv : i.val < j.val := hlt
        have hjeq : j = ⟨m + 1, by omega⟩ := by
          by_contra hne
          have hjle : j.val ≤ m := by
            have := j.isLt
            have hnv : j.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          rw [hpos_i i (by omega), hpos_i j hjle] at hadd; split_ifs at hadd <;> omega
        rw [hpos_i i (by rw [hjeq] at hltv; dsimp at hltv; omega), hjeq, hlast_neg hgt] at hadd
        have hilt : i.val < k.val := by
          by_contra hge
          have hge' : ¬ (i.val < k.val) := by omega
          simp only [hge', ↓reduceIte] at hadd; omega
        exact Finset.mem_range.mpr hilt
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
        dsimp only at hEq
        have hj1 : j₁ = ⟨m + 1, by omega⟩ := by
          rcases mem_sumInvSetB_mk.mp h1 with ⟨hlt, hadd⟩
          by_contra hne
          have hjle : j₁.val ≤ m := by
            have := j₁.isLt
            have hnv : j₁.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₁.val < j₁.val := hlt
          rw [hpos_i i₁ (by omega), hpos_i j₁ hjle] at hadd; split_ifs at hadd <;> omega
        have hj2 : j₂ = ⟨m + 1, by omega⟩ := by
          rcases mem_sumInvSetB_mk.mp h2 with ⟨hlt, hadd⟩
          by_contra hne
          have hjle : j₂.val ≤ m := by
            have := j₂.isLt
            have hnv : j₂.val ≠ m + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
            omega
          have : i₂.val < j₂.val := hlt
          rw [hpos_i i₂ (by omega), hpos_i j₂ hjle] at hadd; split_ifs at hadd <;> omega
        exact Prod.ext (Fin.ext hEq) (hj1.trans hj2.symm)
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨(⟨t, by omega⟩, ⟨m + 1, by omega⟩), ?_, rfl⟩
        rw [mem_sumInvSetB_mk, hpos_i ⟨t, by omega⟩ (by dsimp; omega), hlast_neg hgt]
        refine ⟨by rw [Fin.lt_def]; dsimp; omega, ?_⟩
        dsimp; simp only [ht', ↓reduceIte]; omega
    rw [lengthB, hshort, Finset.card_singleton, hdiff, hsum, hkval]
    omega

/-- **Exact generating function of `chainZ m`**: `F(Λ_{Z_m}, q) = [2m + 3]_q`. -/
public theorem rankGenLowerB_chainZ (m : ℕ) :
    rankGenLowerB (chainZ m) = qInt (2 * m + 3) := by
  rw [rankGenLowerB, qInt]
  symm
  refine Finset.sum_bij (fun r hr ↦ chainZElem m ⟨r, Finset.mem_range.mp hr⟩) ?_ ?_ ?_ ?_
  · intro r hr
    let rf : Fin (2 * m + 3) := ⟨r, Finset.mem_range.mp hr⟩
    rw [mem_lowerIntervalB, weakLEB_chainZ_iff]
    let k : Fin (m + 2) :=
      if h : rf.val ≤ m + 1 then ⟨m + 1 - rf.val, by omega⟩ else ⟨rf.val - (m + 2), by omega⟩
    have hpos_i : ∀ i : Fin (m + 2), i.val ≤ m → (chainZElem m rf)⁻¹.entry i =
        if i.val < k.val then (i.val + 1 : ℤ) else (i.val + 2 : ℤ) := fun i hi ↦
      chainZElemAux_inv_entry_le m k _ i hi
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; rw [hpos_i i hi]; split_ifs <;> omega
    · intro i j hij hj
      have hltv : i.val < j.val := hij
      rw [hpos_i i (by omega), hpos_i j hj]
      split_ifs <;> omega
    · rw [hpos_i ⟨m, by omega⟩ le_rfl]
      by_cases hrf : rf.val ≤ m + 1
      · have hlast : (chainZElem m rf)⁻¹.entry ⟨m + 1, by omega⟩ = (k.val + 1 : ℤ) := by
          have hnot : ¬ (m + 1 < rf.val) := by omega
          change (chainZElemAux m k (decide (m + 1 < rf.val)))⁻¹.entry ⟨m + 1, by omega⟩ = _
          rw [chainZElemAux_inv_entry_last]; simp [hnot]
        rw [hlast]; dsimp; split_ifs <;> omega
      · have hgt : m + 1 < rf.val := by omega
        have hklt : k.val < m + 1 := by simp [k, hrf]; have := rf.isLt; omega
        have hnot : ¬ (m < k.val) := by omega
        have hlast : (chainZElem m rf)⁻¹.entry ⟨m + 1, by omega⟩ = -(k.val + 1 : ℤ) := by
          change (chainZElemAux m k (decide (m + 1 < rf.val)))⁻¹.entry ⟨m + 1, by omega⟩ = _
          rw [chainZElemAux_inv_entry_last]; simp [hgt]
        rw [hlast]; dsimp; simp only [hnot, ↓reduceIte]; omega
  · intro r₁ hr₁ r₂ hr₂ hEq
    have h := congrArg lengthB hEq
    rw [lengthB_chainZElem, lengthB_chainZElem] at h
    exact h
  · intro u hu
    rw [mem_lowerIntervalB, weakLEB_chainZ_iff] at hu
    rcases hu with ⟨hpos, hinc, hlast⟩
    let k : Fin (m + 2) := u⁻¹.absPerm ⟨m + 1, by omega⟩
    have huniq : ∀ i : Fin (m + 2), i.val ≤ m → u⁻¹.entry i =
        if i.val < k.val then (i.val + 1 : ℤ) else (i.val + 2 : ℤ) := by
      -- The `m + 1` values `u⁻¹.absPerm i` (`i ≤ m`) are strictly increasing in `{0..m+1} \ {k}`.
      have hval_pos : ∀ i : Fin (m + 2), i.val ≤ m → u⁻¹.entry i = ((u⁻¹.absPerm i).val + 1 : ℤ) := by
        intro i hi
        have hf := (PermB.entry_pos_iff u⁻¹ i).mp (hpos i hi)
        simp [PermB.entry, hf]
      have hstrict : ∀ i j : Fin (m + 2), i < j → j.val ≤ m →
          (u⁻¹.absPerm i).val < (u⁻¹.absPerm j).val := by
        intro i j hij hj
        have hlt := hinc i j hij hj
        rw [hval_pos i (by have : i.val < j.val := hij; omega), hval_pos j hj] at hlt
        omega
      have hne_k : ∀ i : Fin (m + 2), i.val ≤ m → (u⁻¹.absPerm i).val ≠ k.val := by
        intro i hi hEq
        have := u⁻¹.absPerm.injective (Fin.ext hEq)
        have := congrArg Fin.val this; dsimp at this; omega
      -- Standard squeeze on strictly increasing map `Fin (m + 1) → {0..m+1} \ {k}`
      have hge : ∀ i : Fin (m + 2), i.val ≤ m →
          (if i.val < k.val then i.val else i.val + 1) ≤ (u⁻¹.absPerm i).val := by
        intro i hi
        induction iv : i.val generalizing i with
        | zero =>
          by_cases hk0 : 0 < k.val
          · simp [hk0]
          · have hk' : k.val = 0 := by omega
            have hne := hne_k i hi
            simp only [hk0, ↓reduceIte]; omega
        | succ t ih =>
          have hprev := ih ⟨t, by omega⟩ (by dsimp; omega) rfl
          have hlt := hstrict ⟨t, by omega⟩ i (by rw [Fin.lt_def]; dsimp; omega) hi
          have hne := hne_k i hi
          split_ifs at hprev ⊢ <;> omega
      have hle : ∀ i : Fin (m + 2), i.val ≤ m →
          (u⁻¹.absPerm i).val ≤ (if i.val < k.val then i.val else i.val + 1) := by
        intro i hi
        induction d : m - i.val generalizing i with
        | zero =>
          have him : i.val = m := by omega
          have hlt := (u⁻¹.absPerm i).isLt
          have hne := hne_k i hi
          split_ifs <;> omega
        | succ d' ih =>
          have hnext := ih ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hlt := hstrict i ⟨i.val + 1, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega) (by dsimp; omega)
          have hne := hne_k i hi
          dsimp only at hnext
          split_ifs at hnext ⊢ <;> omega
      intro i hi
      rw [hval_pos i hi]
      have h1 := hge i hi
      have h2 := hle i hi
      split_ifs at h1 h2 ⊢ <;> omega
    by_cases hneg : u⁻¹.isNeg ⟨m + 1, by omega⟩ = true
    · have hklt : k.val < m + 1 := by
        have hm := huniq ⟨m, by omega⟩ le_rfl
        have hlast_e : u⁻¹.entry ⟨m + 1, by omega⟩ = -(k.val + 1 : ℤ) := by
          simp [PermB.entry, hneg, k]
        rw [hm, hlast_e] at hlast
        by_contra hge
        have hkeq : k.val = m + 1 := by have := k.isLt; omega
        have hmlt : (⟨m, by omega⟩ : Fin (m + 2)).val < k.val := by dsimp; omega
        simp only [hmlt, ↓reduceIte] at hlast; omega
      let r := m + 2 + k.val
      have hr : r ∈ Finset.range (2 * m + 3) := Finset.mem_range.mpr (by omega)
      refine ⟨r, hr, ?_⟩
      suffices h : (chainZElem m ⟨r, Finset.mem_range.mp hr⟩)⁻¹ = u⁻¹ from inv_injective h
      have hce : chainZElem m ⟨r, Finset.mem_range.mp hr⟩ = chainZElemAux m k true := by
        unfold chainZElem
        have hnot : ¬ (r ≤ m + 1) := by omega
        have hgt : m + 1 < r := by omega
        have hkeq : (if h : r ≤ m + 1 then (⟨m + 1 - r, by omega⟩ : Fin (m + 2))
            else ⟨r - (m + 2), by omega⟩) = k := by
          simp only [hnot, ↓reduceDIte]; exact Fin.ext (by dsimp [r]; omega)
        simp only [hkeq, hgt, decide_true]
      rw [hce]
      apply PermB.ext
      · apply Equiv.ext; intro i
        apply Fin.ext
        by_cases hi : i.val ≤ m
        · have hu_i := huniq i hi
          have hu_pos := (PermB.entry_pos_iff u⁻¹ i).mp (hpos i hi)
          have hu_abs : (u⁻¹.absPerm i).val = if i.val < k.val then i.val else i.val + 1 := by
            simp only [PermB.entry, hu_pos, Bool.false_eq_true, ↓reduceIte] at hu_i
            split_ifs at hu_i ⊢ <;> omega
          have hne : i.val ≠ m + 1 := by omega
          simp only [chainZElemAux, inv_inv, Equiv.ofBijective_apply, hne, ↓reduceDIte, hu_abs]
          split_ifs <;> rfl
        · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hieq]
          simp [chainZElemAux, k]
      · funext i
        by_cases hi : i.val ≤ m
        · have hne : i.val ≠ m + 1 := by omega
          have hu_pos := (PermB.entry_pos_iff u⁻¹ i).mp (hpos i hi)
          simp [chainZElemAux, hne, hu_pos]
        · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hieq]
          simp [chainZElemAux, hneg]
    · have hf : u⁻¹.isNeg ⟨m + 1, by omega⟩ = false := by
        cases h' : u⁻¹.isNeg ⟨m + 1, by omega⟩ <;> simp_all
      let r := m + 1 - k.val
      have hr : r ∈ Finset.range (2 * m + 3) := Finset.mem_range.mpr (by omega)
      refine ⟨r, hr, ?_⟩
      suffices h : (chainZElem m ⟨r, Finset.mem_range.mp hr⟩)⁻¹ = u⁻¹ from inv_injective h
      have hce : chainZElem m ⟨r, Finset.mem_range.mp hr⟩ = chainZElemAux m k false := by
        unfold chainZElem
        have hle : r ≤ m + 1 := by omega
        have hnot : ¬ (m + 1 < r) := by omega
        have hkeq : (if h : r ≤ m + 1 then (⟨m + 1 - r, by omega⟩ : Fin (m + 2))
            else ⟨r - (m + 2), by omega⟩) = k := by
          simp only [hle, ↓reduceDIte]; exact Fin.ext (by have := k.isLt; dsimp [r]; omega)
        simp only [hkeq, hnot, decide_false]
      rw [hce]
      apply PermB.ext
      · apply Equiv.ext; intro i
        apply Fin.ext
        by_cases hi : i.val ≤ m
        · have hu_i := huniq i hi
          have hu_pos := (PermB.entry_pos_iff u⁻¹ i).mp (hpos i hi)
          have hu_abs : (u⁻¹.absPerm i).val = if i.val < k.val then i.val else i.val + 1 := by
            simp only [PermB.entry, hu_pos, Bool.false_eq_true, ↓reduceIte] at hu_i
            split_ifs at hu_i ⊢ <;> omega
          have hne : i.val ≠ m + 1 := by omega
          simp only [chainZElemAux, inv_inv, Equiv.ofBijective_apply, hne, ↓reduceDIte, hu_abs]
          split_ifs <;> rfl
        · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hieq]
          simp [chainZElemAux, k]
      · funext i
        by_cases hi : i.val ≤ m
        · have hne : i.val ≠ m + 1 := by omega
          have hu_pos := (PermB.entry_pos_iff u⁻¹ i).mp (hpos i hi)
          simp [chainZElemAux, hu_pos]
        · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hieq]
          simp [chainZElemAux, hf]
  · intro r hr
    rw [lengthB_chainZElem]

public theorem not_dividesPoincareB_chainZ (m : ℕ) : ¬ DividesPoincareB (chainZ m) := by
  rw [DividesPoincareB, rankGenLowerB_chainZ]
  intro hdvd
  have hΦ_dvd_q : Polynomial.cyclotomic (2 * m + 3) ℤ ∣ qInt (2 * m + 3) :=
    (cyclotomic_dvd_qInt_iff (by omega) (by omega)).mpr dvd_rfl
  have hΦ_dvd_P : Polynomial.cyclotomic (2 * m + 3) ℤ ∣ poincareB (m + 2) :=
    dvd_trans hΦ_dvd_q hdvd
  have hprime : Prime (Polynomial.cyclotomic (2 * m + 3) ℤ) :=
    (Polynomial.cyclotomic.irreducible (by omega : 0 < 2 * m + 3)).prime
  have haux : ∀ k : ℕ, Polynomial.cyclotomic (2 * m + 3) ℤ ∣ poincareB k →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ (2 * m + 3) ∣ 2 * j := by
    intro k
    induction k with
    | zero =>
      intro h1
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1)
      rw [Polynomial.natDegree_cyclotomic] at hdeg
      have hpos : 0 < Nat.totient (2 * m + 3) := Nat.totient_pos.mpr (by omega)
      omega
    | succ k' ih =>
      intro h
      rw [poincareB] at h
      rcases hprime.dvd_or_dvd h with hL | hR
      · rcases ih hL with ⟨j, h1, h2, h3⟩
        exact ⟨j, h1, by omega, h3⟩
      · exact ⟨k' + 1, by omega, le_rfl, (cyclotomic_dvd_qInt_iff (by omega) (by omega)).mp hR⟩
  rcases haux (m + 2) hΦ_dvd_P with ⟨j, hj1, hj2, hdj⟩
  have hcop : Nat.Coprime (2 * m + 3) 2 := by
    have : Nat.Coprime 2 (2 * m + 3) := by
      rw [Nat.coprime_two_left]
      exact ⟨m + 1, by omega⟩
    exact this.symm
  have hdvd_j : (2 * m + 3) ∣ j := hcop.dvd_of_dvd_mul_left hdj
  have hle : 2 * m + 3 ≤ j := Nat.le_of_dvd (by omega) hdvd_j
  omega

/-- **Sharp Infinite Separation `26_B(b) ⊊ 26_B(c)` for ALL `n ≥ 2`**. -/
public theorem exists_isCyclotomicProductB_not_dividesPoincareB {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : PermB n, IsCyclotomicProduct (rankGenLowerB w) ∧ ¬ DividesPoincareB w := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨chainZ m, by rw [rankGenLowerB_chainZ]; exact isCyclotomicProduct_qInt (by omega),
    not_dividesPoincareB_chainZ m⟩

/-! ## Section 3: Sharp Separation `SplitsB ⊊ 26_B(b)` for ALL `n ≥ 3` + `B₃` Polynomial Separation -/

/-- Non-splitting `26_B(b)` witness `Y_m = (-2, 1, 3, …, m+3) ∈ B_{2 + (m + 1)}` (`n ≥ 3`). -/
public def nonSepDivY (m : ℕ) : PermB (2 + (m + 1)) :=
  directSumB (chainZ 0) (1 : Perm (Fin (m + 1)))

private lemma rankGenLower_one_fin (k : ℕ) : rankGenLower (1 : Perm (Fin k)) = 1 := by
  have h : lowerInterval (1 : Perm (Fin k)) = {1} := by
    ext u
    simp only [mem_lowerInterval, Finset.mem_singleton]
    refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ weakLE_refl 1⟩
    have hsub : invSet u ⊆ invSet 1 := hu
    rw [invSet_one] at hsub
    exact invSet_inj ((Finset.subset_empty.mp hsub).trans invSet_one.symm)
  simp [rankGenLower, h]

private lemma rankGenUpper_one_fin (k : ℕ) : rankGenUpper (1 : Perm (Fin k)) = qFact k := by
  have hsep : IsSeparable (1 : Perm (Fin k)) := by
    constructor
    · rintro ⟨φ, hφ⟩
      have h02 : (1 : Perm (Fin k)) (φ 0) < (1 : Perm (Fin k)) (φ 2) :=
        φ.strictMono (show (0 : Fin 4) < 2 by decide)
      exact absurd ((hφ 0 2).mp h02) (by decide)
    · rintro ⟨φ, hφ⟩
      have h01 : (1 : Perm (Fin k)) (φ 0) < (1 : Perm (Fin k)) (φ 1) :=
        φ.strictMono (show (0 : Fin 4) < 1 by decide)
      exact absurd ((hφ 0 1).mp h01) (by decide)
  have h := rankGen_mul_eq_qFact_of_separable hsep
  rw [rankGenLower_one_fin, one_mul] at h
  exact h

public lemma rankGenLowerB_nonSepDivY (m : ℕ) :
    rankGenLowerB (nonSepDivY m) = qInt 3 := by
  rw [nonSepDivY, rankGenLowerB_directSumB, rankGenLowerB_chainZ, rankGenLower_one_fin, mul_one]

public lemma dividesPoincareB_nonSepDivY (m : ℕ) : DividesPoincareB (nonSepDivY m) := by
  rw [DividesPoincareB, rankGenLowerB_nonSepDivY]
  have hdvd3 : qInt 3 ∣ poincareB 3 := by
    rw [poincareB]
    have h6 : qInt 6 = qInt 3 * (1 + Polynomial.X ^ 3) := qInt_two_mul 3
    exact dvd_mul_of_dvd_right ⟨1 + Polynomial.X ^ 3, h6⟩ _
  have hmono : ∀ a b : ℕ, a ≤ b → poincareB a ∣ poincareB b := by
    intro a b hab
    induction hab with
    | refl => exact dvd_rfl
    | @step k _ ih => exact dvd_trans ih ⟨qInt (2 * (k + 1)), rfl⟩
  exact dvd_trans hdvd3 (hmono 3 (2 + (m + 1)) (by omega))

public lemma not_splitsB_nonSepDivY (m : ℕ) : ¬ SplitsB (nonSepDivY m) := by
  rw [SplitsB, nonSepDivY, rankGenLowerB_directSumB, rankGenUpperB_directSumB,
    rankGenLowerB_chainZ, rankGenLower_one_fin, mul_one, rankGenUpper_one_fin]
  have hupperZ0 : rankGenUpperB (chainZ 0) = qInt 3 := by
    have hw : PermB.w0B * (chainZ 0)⁻¹ = chainZ 0 := by
      apply PermB.ext
      · apply Equiv.ext; intro i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
    rw [rankGenUpperB_eq_rankGenLowerB_w0B_mul_inv, hw, rankGenLowerB_chainZ]
  rw [hupperZ0]
  intro heq
  have hcp := crossPolyB_mul_poincareB_mul_qFact 2 (m + 1)
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) (heq.trans hcp.symm)
  simp only [Polynomial.eval_mul] at h1
  have hq3 : (qInt 3).eval 1 = 3 := by simp [qInt, Polynomial.eval_finsetSum]
  have hp2 : (poincareB 2).eval 1 = 8 := by
    simp [poincareB, qInt, Polynomial.eval_finsetSum]
  have hqFact_pos : ∀ k : ℕ, 0 < (qFact k).eval 1 := by
    intro k
    induction k with
    | zero => simp [qFact]
    | succ r ih =>
      rw [qFact, Polynomial.eval_mul]
      have hq : (qInt (r + 1)).eval 1 = (r + 1 : ℤ) := by simp [qInt, Polynomial.eval_finsetSum]
      rw [hq]; nlinarith
  have hcp_pos : 0 < (crossPolyB 2 (m + 1)).eval 1 := by
    rw [crossPolyB, Polynomial.eval_finsetSum]
    have hnonempty : (crossSetB 2 (m + 1)).Nonempty := by
      let A : Finset (Fin (2 + (m + 1))) := Finset.univ.filter fun i ↦ i.val < m + 1
      have hAc : A.card = m + 1 := by
        rw [← Finset.card_image_of_injective A Fin.val_injective]
        have himg : A.image Fin.val = Finset.range (m + 1) := by
          ext t; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨i, hi, hit⟩ ↦ hit ▸ hi, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
        rw [himg, Finset.card_range]
      exact ⟨(A, ∅), mem_crossSetB.mpr ⟨hAc, Finset.empty_subset _⟩⟩
    have hsum : (∑ x ∈ crossSetB 2 (m + 1), ((Polynomial.X : Polynomial ℤ) ^ crossWeightB x.1 x.2).eval 1) =
        ((crossSetB 2 (m + 1)).card : ℤ) := by
      simp
    rw [hsum]
    exact Int.natCast_pos.mpr (Finset.card_pos.mpr hnonempty)
  have hqf := hqFact_pos (m + 1)
  rw [hq3, hp2] at h1
  nlinarith

/-- **Sharp Infinite Separation `SplitsB ⊊ 26_B(b)` for ALL `n ≥ 3`**. -/
public theorem exists_dividesPoincareB_not_splitsB {n : ℕ} (hn : 3 ≤ n) :
    ∃ w : PermB n, DividesPoincareB w ∧ ¬ SplitsB w := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 + (m + 1) := ⟨n - 3, by omega⟩
  exact ⟨nonSepDivY m, dividesPoincareB_nonSepDivY m, not_splitsB_nonSepDivY m⟩

/-! ### `B₃` Polynomial-Set Separation (`w₃ = (3, -2, 1) ∈ B_3`) -/

/-- The `B₃` witness `(3, -2, 1)` realizing `[3]_q (1 + q²) ∣ W_{B_3}` which NO splitting element
of `B₃` can realize. -/
public def permB3PolySep : PermB 3 where
  absPerm := Equiv.swap 0 2
  isNeg := fun i ↦ decide (i.val = 1)

private lemma permB3PolySep_inv : permB3PolySep⁻¹ = permB3PolySep := by
  apply PermB.ext
  · apply Equiv.ext; intro i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

/-- Exact rank generating function `F(Λ_{(3,-2,1)}, q) = [3]_q (1 + q²)`. -/
public theorem rankGenLowerB_permB3PolySep :
    rankGenLowerB permB3PolySep = qInt 3 * (1 + Polynomial.X ^ 2) := by
  let mk3 : Perm (Fin 3) → (Fin 3 → Bool) → PermB 3 := fun p s ↦ ⟨p, s⟩
  let v0 : PermB 3 := 1
  let v1 : PermB 3 := (mk3 (Equiv.swap 0 1) (fun _ ↦ false))⁻¹
  let v2 : PermB 3 := (mk3 (Equiv.swap 0 2 * Equiv.swap 1 2) (fun _ ↦ false))⁻¹
  let v3 : PermB 3 := (mk3 (Equiv.swap 0 1) (fun i ↦ decide (i.val = 1)))⁻¹
  let v4 : PermB 3 := (mk3 (Equiv.swap 0 2 * Equiv.swap 1 2) (fun i ↦ decide (i.val = 1)))⁻¹
  let v5 : PermB 3 := permB3PolySep
  have hchar : ∀ u : PermB 3, u ≤ᴮ permB3PolySep ↔
      u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 ∨ u = v4 ∨ u = v5 := by
    intro u
    rw [weakLEB_iff_rootInvSetB]
    have hsw : shortInvSetB permB3PolySep = {1} := by
      ext i; fin_cases i <;> decide
    have hdw : diffInvSetB permB3PolySep = {(0, 1), (0, 2)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
    have hsumw : sumInvSetB permB3PolySep = {(1, 2)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
    rw [hsw, hdw, hsumw]
    constructor
    · rintro ⟨hs, hd, hsum⟩
      have h0p : 0 < u⁻¹.entry 0 := by
        by_contra h; have hne := u⁻¹.entry_ne_zero 0
        have hlt : u⁻¹.entry 0 < 0 := by omega
        have := hs (mem_shortInvSetB.mpr hlt); simp at this
      have h2p : 0 < u⁻¹.entry 2 := by
        by_contra h; have hne := u⁻¹.entry_ne_zero 2
        have hlt : u⁻¹.entry 2 < 0 := by omega
        have := hs (mem_shortInvSetB.mpr hlt); simp at this
      have h12 : u⁻¹.entry 1 < u⁻¹.entry 2 := by
        by_contra h
        have hne : u⁻¹.entry 1 ≠ u⁻¹.entry 2 := fun he ↦ by
          have h1 := congrArg Int.natAbs he; rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
          have h2 : (u⁻¹.absPerm 1).val = (u⁻¹.absPerm 2).val := by omega
          have := u⁻¹.absPerm.injective (Fin.ext h2); exact absurd this (by decide)
        have hgt : u⁻¹.entry 2 < u⁻¹.entry 1 := by omega
        have := hd (mem_diffInvSetB_mk.mpr ⟨by decide, hgt⟩); simp at this
      have h01s : 0 < u⁻¹.entry 0 + u⁻¹.entry 1 := by
        by_contra h
        have hne : u⁻¹.entry 0 + u⁻¹.entry 1 ≠ 0 := fun he ↦ by
          have h1 : (u⁻¹.entry 0).natAbs = (u⁻¹.entry 1).natAbs := by omega
          rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
          have h2 : (u⁻¹.absPerm 0).val = (u⁻¹.absPerm 1).val := by omega
          have := u⁻¹.absPerm.injective (Fin.ext h2); exact absurd this (by decide)
        have hlt : u⁻¹.entry 0 + u⁻¹.entry 1 < 0 := by omega
        have := hsum (mem_sumInvSetB_mk.mpr ⟨by decide, hlt⟩); simp at this
      have h0f : u⁻¹.isNeg 0 = false := (PermB.entry_pos_iff u⁻¹ 0).mp h0p
      have h2f : u⁻¹.isNeg 2 = false := (PermB.entry_pos_iff u⁻¹ 2).mp h2p
      have hne01 : u⁻¹.absPerm 0 ≠ u⁻¹.absPerm 1 := u⁻¹.absPerm.injective.ne (by decide)
      have hne02 : u⁻¹.absPerm 0 ≠ u⁻¹.absPerm 2 := u⁻¹.absPerm.injective.ne (by decide)
      have hne12 : u⁻¹.absPerm 1 ≠ u⁻¹.absPerm 2 := u⁻¹.absPerm.injective.ne (by decide)
      have hmatch : ∀ w : PermB 3,
          (∀ i : Fin 3, u⁻¹.absPerm i = w⁻¹.absPerm i) →
          (∀ i : Fin 3, u⁻¹.isNeg i = w⁻¹.isNeg i) → u = w := fun w h1 h2 ↦
        inv_injective (PermB.ext (Equiv.ext h1) (funext h2))
      have he0 : u⁻¹.entry 0 = ((u⁻¹.absPerm 0).val + 1 : ℤ) := by
        simp only [PermB.entry, h0f, Bool.false_eq_true, ↓reduceIte]
      have he2 : u⁻¹.entry 2 = ((u⁻¹.absPerm 2).val + 1 : ℤ) := by
        simp only [PermB.entry, h2f, Bool.false_eq_true, ↓reduceIte]
      have he1 : u⁻¹.entry 1 = if u⁻¹.isNeg 1 then -((u⁻¹.absPerm 1).val + 1 : ℤ) else ((u⁻¹.absPerm 1).val + 1 : ℤ) := by
        simp only [PermB.entry]
      rw [he1, he2] at h12
      rw [he0, he1] at h01s
      generalize hp0 : u⁻¹.absPerm 0 = p0 at hne01 hne02 h12 h01s
      generalize hp1 : u⁻¹.absPerm 1 = p1 at hne01 hne12 h12 h01s
      generalize hp2 : u⁻¹.absPerm 2 = p2 at hne02 hne12 h12 h01s
      generalize hn1 : u⁻¹.isNeg 1 = n1 at h12 h01s
      have hcases : (p0 = 0 ∧ p1 = 1 ∧ p2 = 2 ∧ n1 = false) ∨
          (p0 = 1 ∧ p1 = 0 ∧ p2 = 2 ∧ n1 = false) ∨
          (p0 = 2 ∧ p1 = 0 ∧ p2 = 1 ∧ n1 = false) ∨
          (p0 = 1 ∧ p1 = 0 ∧ p2 = 2 ∧ n1 = true) ∨
          (p0 = 2 ∧ p1 = 0 ∧ p2 = 1 ∧ n1 = true) ∨
          (p0 = 2 ∧ p1 = 1 ∧ p2 = 0 ∧ n1 = true) := by
        clear hmatch he0 he1 he2 hs hd hsum hsw hdw hsumw h0f h2f h0p h2p hp0 hp1 hp2 hn1 u v0 v1 v2 v3 v4 v5 mk3
        fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> cases n1 <;>
          simp_all only [Fin.isValue, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] <;>
          first | decide | omega
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left; exact hmatch v0
          (fun i ↦ by fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by fin_cases i; exact h0f; exact hn1; exact h2f)
      · right; left
        exact hmatch v1
          (fun i ↦ by dsimp only [v1, mk3]; rw [inv_inv]; fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by dsimp only [v1, mk3]; rw [inv_inv]; fin_cases i; exact h0f; exact hn1; exact h2f)
      · right; right; left
        exact hmatch v2
          (fun i ↦ by dsimp only [v2, mk3]; rw [inv_inv]; fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by dsimp only [v2, mk3]; rw [inv_inv]; fin_cases i; exact h0f; exact hn1; exact h2f)
      · right; right; right; left
        exact hmatch v3
          (fun i ↦ by dsimp only [v3, mk3]; rw [inv_inv]; fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by dsimp only [v3, mk3]; rw [inv_inv]; fin_cases i; exact h0f; exact hn1; exact h2f)
      · right; right; right; right; left
        exact hmatch v4
          (fun i ↦ by dsimp only [v4, mk3]; rw [inv_inv]; fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by dsimp only [v4, mk3]; rw [inv_inv]; fin_cases i; exact h0f; exact hn1; exact h2f)
      · right; right; right; right; right
        exact hmatch v5
          (fun i ↦ by dsimp only [v5]; rw [permB3PolySep_inv]; fin_cases i; exact hp0; exact hp1; exact hp2)
          (fun i ↦ by dsimp only [v5]; rw [permB3PolySep_inv]; fin_cases i; exact h0f; exact hn1; exact h2f)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by dsimp only [v0]; decide, by dsimp only [v0]; decide, by dsimp only [v0]; decide⟩
      · refine ⟨fun i hi ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_⟩
        · rw [mem_shortInvSetB] at hi; dsimp only [v1, mk3] at hi; rw [inv_inv] at hi
          fin_cases i <;> simp [PermB.entry] at hi; omega
        · rw [mem_diffInvSetB_mk] at hp; dsimp only [v1, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
        · rw [mem_sumInvSetB_mk] at hp; dsimp only [v1, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
      · refine ⟨fun i hi ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_⟩
        · rw [mem_shortInvSetB] at hi; dsimp only [v2, mk3] at hi; rw [inv_inv] at hi
          fin_cases i <;> simp [PermB.entry] at hi <;> omega
        · rw [mem_diffInvSetB_mk] at hp; dsimp only [v2, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
        · rw [mem_sumInvSetB_mk] at hp; dsimp only [v2, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢ <;> omega
      · refine ⟨fun i hi ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_⟩
        · rw [mem_shortInvSetB] at hi; dsimp only [v3, mk3] at hi; rw [inv_inv] at hi
          fin_cases i <;> simp [PermB.entry] at hi ⊢; omega
        · rw [mem_diffInvSetB_mk] at hp; dsimp only [v3, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
        · rw [mem_sumInvSetB_mk] at hp; dsimp only [v3, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
      · refine ⟨fun i hi ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_, fun ⟨a, b⟩ hp ↦ ?_⟩
        · rw [mem_shortInvSetB] at hi; dsimp only [v4, mk3] at hi; rw [inv_inv] at hi
          fin_cases i <;> simp [PermB.entry] at hi ⊢ <;> omega
        · rw [mem_diffInvSetB_mk] at hp; dsimp only [v4, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢; omega
        · rw [mem_sumInvSetB_mk] at hp; dsimp only [v4, mk3] at hp; rw [inv_inv] at hp
          fin_cases a <;> fin_cases b <;> simp [PermB.entry] at hp ⊢ <;> omega
      · exact ⟨by rw [hsw], by rw [hdw], by rw [hsumw]⟩
  have hset : lowerIntervalB permB3PolySep = {v0, v1, v2, v3, v4, v5} := by
    ext u; simp [mem_lowerIntervalB, hchar]
  have hlen0 : lengthB v0 = 0 := lengthB_one
  have hlen1 : lengthB v1 = 1 := by dsimp only [v1, mk3]; decide
  have hlen2 : lengthB v2 = 2 := by dsimp only [v2, mk3]; decide
  have hlen3 : lengthB v3 = 2 := by dsimp only [v3, mk3]; decide
  have hlen4 : lengthB v4 = 3 := by dsimp only [v4, mk3]; decide
  have hlen5 : lengthB v5 = 4 := by dsimp only [v5]; decide
  have hne : v0 ∉ ({v1, v2, v3, v4, v5} : Finset (PermB 3)) ∧
      v1 ∉ ({v2, v3, v4, v5} : Finset (PermB 3)) ∧
      v2 ∉ ({v3, v4, v5} : Finset (PermB 3)) ∧
      v3 ∉ ({v4, v5} : Finset (PermB 3)) ∧
      v4 ≠ v5 := by dsimp only [v0, v1, v2, v3, v4, v5, mk3]; decide
  rw [rankGenLowerB, hset,
    Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_insert hne.2.2.1,
    Finset.sum_insert hne.2.2.2.1, Finset.sum_pair hne.2.2.2.2,
    hlen0, hlen1, hlen2, hlen3, hlen4, hlen5]
  simp only [qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  ring

/-- **Type-`B₃` Polynomial-Set Separation Theorem**:
`permB3PolySep = (3, -2, 1) ∈ B_3` belongs to `26_B(b)` (`F = [3]_q (1 + q²) ∣ W_{B_3}`), yet
**NO** splitting element `u ∈ B_3` (in particular no Type-`B` separable element!) can realize its
rank generating polynomial. -/
public theorem b3_polynomial_set_separation :
    DividesPoincareB permB3PolySep ∧
    ¬ ∃ u : PermB 3, SplitsB u ∧ rankGenLowerB u = rankGenLowerB permB3PolySep := by
  constructor
  · rw [DividesPoincareB, rankGenLowerB_permB3PolySep]
    refine ⟨qInt 2 * qInt 2 * (1 + Polynomial.X ^ 3), ?_⟩
    simp only [poincareB, qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  · rintro ⟨u, hsplit, heq⟩
    rw [rankGenLowerB_permB3PolySep] at heq
    rw [SplitsB, heq, rankGenUpperB_eq_rankGenLowerB_w0B_mul_inv] at hsplit
    let v : PermB 3 := PermB.w0B * u⁻¹
    have hFv : rankGenLowerB v = qInt 2 * qInt 2 * (1 + Polynomial.X ^ 3) := by
      have hP3 : poincareB 3 = qInt 3 * (1 + Polynomial.X ^ 2) * (qInt 2 * qInt 2 * (1 + Polynomial.X ^ 3)) := by
        simp only [poincareB, qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        ring
      have hne : qInt 3 * (1 + Polynomial.X ^ 2) ≠ 0 := by
        intro h0
        have := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) h0
        simp [qInt, Polynomial.eval_finsetSum] at this
      exact mul_left_cancel₀ hne (hsplit.trans hP3)
    have hFv_exp : rankGenLowerB v =
        1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
      rw [hFv]; simp only [qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
    have hlen5 : lengthB v = 5 := by
      have h := natDegree_rankGenLowerB v
      rw [hFv_exp] at h
      have hdeg : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 : Polynomial ℤ).natDegree = 5 := by
        compute_degree!
      omega
    have hc1 : desB v⁻¹ = 2 := by
      have h := coeff_one_rankGenLowerB v
      rw [hFv_exp] at h
      have hval : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 : Polynomial ℤ).coeff 1 = 2 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
        norm_num
      omega
    have hc2 : ((lowerIntervalB v).filter fun x ↦ lengthB x = 2).card = 1 := by
      have h := coeff_rankGenLowerB v 2
      rw [hFv_exp] at h
      have hval : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 : Polynomial ℤ).coeff 2 = 1 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
        norm_num
      omega
    -- Any two distinct length-2 elements below `v` contradict `hc2 = 1`!
    have hcontra_pair : ∀ x y : PermB 3, x ≠ y → x ≤ᴮ v → y ≤ᴮ v →
        lengthB x = 2 → lengthB y = 2 → False := by
      intro x y hne hx hy hlx hly
      have hsub : ({x, y} : Finset (PermB 3)) ⊆ (lowerIntervalB v).filter fun z ↦ lengthB z = 2 := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr hx, hlx⟩
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr hy, hly⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hc2] at hc
      omega
    -- Five explicit length-2 elements of `B_3`
    let g01 : PermB 3 := s0B (by decide) * sAdjB 0 (by decide)
    let g10 : PermB 3 := sAdjB 0 (by decide) * s0B (by decide)
    let g12 : PermB 3 := sAdjB 0 (by decide) * sAdjB 1 (by decide)
    let g21 : PermB 3 := sAdjB 1 (by decide) * sAdjB 0 (by decide)
    let g02 : PermB 3 := s0B (by decide) * sAdjB 1 (by decide)
    have hlen_g : lengthB g01 = 2 ∧ lengthB g10 = 2 ∧ lengthB g12 = 2 ∧
        lengthB g21 = 2 ∧ lengthB g02 = 2 := by dsimp only [g01, g10, g12, g21, g02]; decide
    have hne_g : g01 ≠ g10 ∧ g12 ≠ g21 ∧ g02 ≠ g01 ∧ g02 ≠ g21 := by
      dsimp only [g01, g10, g12, g21, g02]; decide
    have h01_le : g01 ≤ᴮ v ↔ v⁻¹.entry 0 < 0 ∧ v⁻¹.entry 0 + v⁻¹.entry 1 < 0 := by
      rw [weakLEB_iff_rootInvSetB]
      have hs : shortInvSetB g01 = {0} := by dsimp only [g01]; decide
      have hd : diffInvSetB g01 = ∅ := by dsimp only [g01]; decide
      have hsu : sumInvSetB g01 = {(0, 1)} := by dsimp only [g01]; decide
      rw [hs, hd, hsu]; simp [mem_shortInvSetB]
    have h10_le : g10 ≤ᴮ v ↔ v⁻¹.entry 1 < 0 ∧ v⁻¹.entry 1 < v⁻¹.entry 0 := by
      rw [weakLEB_iff_rootInvSetB]
      have hs : shortInvSetB g10 = {1} := by dsimp only [g10]; decide
      have hd : diffInvSetB g10 = {(0, 1)} := by dsimp only [g10]; decide
      have hsu : sumInvSetB g10 = ∅ := by dsimp only [g10]; decide
      rw [hs, hd, hsu]; simp [mem_shortInvSetB]
    have h12_le : g12 ≤ᴮ v ↔ v⁻¹.entry 1 < v⁻¹.entry 0 ∧ v⁻¹.entry 2 < v⁻¹.entry 0 := by
      rw [weakLEB_iff_rootInvSetB]
      have hs : shortInvSetB g12 = ∅ := by dsimp only [g12]; decide
      have hd : diffInvSetB g12 = {(0, 1), (0, 2)} := by dsimp only [g12]; decide
      have hsu : sumInvSetB g12 = ∅ := by dsimp only [g12]; decide
      rw [hs, hd, hsu]; simp [Finset.insert_subset_iff]
    have h21_le : g21 ≤ᴮ v ↔ v⁻¹.entry 2 < v⁻¹.entry 0 ∧ v⁻¹.entry 2 < v⁻¹.entry 1 := by
      rw [weakLEB_iff_rootInvSetB]
      have hs : shortInvSetB g21 = ∅ := by dsimp only [g21]; decide
      have hd : diffInvSetB g21 = {(0, 2), (1, 2)} := by dsimp only [g21]; decide
      have hsu : sumInvSetB g21 = ∅ := by dsimp only [g21]; decide
      rw [hs, hd, hsu]; simp [Finset.insert_subset_iff]
    have h02_le : g02 ≤ᴮ v ↔ v⁻¹.entry 0 < 0 ∧ v⁻¹.entry 2 < v⁻¹.entry 1 := by
      rw [weakLEB_iff_rootInvSetB]
      have hs : shortInvSetB g02 = {0} := by dsimp only [g02]; decide
      have hd : diffInvSetB g02 = {(1, 2)} := by dsimp only [g02]; decide
      have hsu : sumInvSetB g02 = ∅ := by dsimp only [g02]; decide
      rw [hs, hd, hsu]; simp [mem_shortInvSetB]
    -- Expand `desB v⁻¹ = 2` into the 3 descent booleans `d0, d1, d2`
    let d0 := v⁻¹.entry 0 < 0
    let d1 := v⁻¹.entry 1 < v⁻¹.entry 0
    let d2 := v⁻¹.entry 2 < v⁻¹.entry 1
    have hdes_sum : (if d0 then 1 else 0) + (if d1 then 1 else 0) + (if d2 then 1 else 0) = 2 := by
      have hA : ((Finset.univ : Finset (Fin 3)).filter fun i ↦
          ∃ hi : i.val + 1 < 3, v⁻¹.entry ⟨i.val + 1, hi⟩ < v⁻¹.entry i).card =
          (if d1 then 1 else 0) + (if d2 then 1 else 0) := by
        have hU : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hU]
        simp only [Finset.filter_insert, Finset.filter_singleton]
        have hnot2 : ¬ ∃ hi : (2 : Fin 3).val + 1 < 3, v⁻¹.entry ⟨(2 : Fin 3).val + 1, hi⟩ < v⁻¹.entry 2 := by
          rintro ⟨hi, _⟩; simp at hi
        have h1iff : (∃ hi : (1 : Fin 3).val + 1 < 3, v⁻¹.entry ⟨(1 : Fin 3).val + 1, hi⟩ < v⁻¹.entry 1) ↔ d2 :=
          ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by decide, h⟩⟩
        have h0iff : (∃ hi : (0 : Fin 3).val + 1 < 3, v⁻¹.entry ⟨(0 : Fin 3).val + 1, hi⟩ < v⁻¹.entry 0) ↔ d1 :=
          ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by decide, h⟩⟩
        simp only [hnot2, h0iff, h1iff, ↓reduceIte]
        by_cases h1 : d1 <;> by_cases h2 : d2 <;> simp [h1, h2]
      unfold desB at hc1
      simp only [show (0 : ℕ) < 3 by omega, ↓reduceDIte] at hc1
      rw [hA] at hc1
      change (if d0 then 1 else 0) + ((if d1 then 1 else 0) + (if d2 then 1 else 0)) = 2 at hc1
      omega
    by_cases h0 : d0
    · by_cases h1 : d1
      · exact hcontra_pair g01 g10 hne_g.1
          (h01_le.mpr ⟨h0, by dsimp [d0, d1] at h0 h1; omega⟩)
          (h10_le.mpr ⟨by dsimp [d0, d1] at h0 h1; omega, h1⟩)
          hlen_g.1 hlen_g.2.1
      · have h2 : d2 := by by_contra h2; simp [h0, h1, h2] at hdes_sum
        have hg02 : g02 ≤ᴮ v := h02_le.mpr ⟨h0, h2⟩
        by_cases hs01 : v⁻¹.entry 0 + v⁻¹.entry 1 < 0
        · exact hcontra_pair g02 g01 hne_g.2.2.1 hg02 (h01_le.mpr ⟨h0, hs01⟩)
            hlen_g.2.2.2.2 hlen_g.1
        · by_cases hd02 : v⁻¹.entry 2 < v⁻¹.entry 0
          · exact hcontra_pair g02 g21 hne_g.2.2.2 hg02 (h21_le.mpr ⟨hd02, h2⟩)
              hlen_g.2.2.2.2 hlen_g.2.2.2.1
          · -- Neither `(0,1) ∈ sum` nor `(0,2) ∈ diff`: `lengthB v ≤ 2 + 1 + 1 = 4 < 5`!
            have hsh_sub : shortInvSetB v ⊆ {0, 2} := by
              intro i hi
              have hlt := mem_shortInvSetB.mp hi
              fin_cases i
              · simp
              · exfalso; change v⁻¹.entry 1 < 0 at hlt; dsimp [d0] at h0; omega
              · simp
            have hdf_sub : diffInvSetB v ⊆ {(1, 2)} := by
              intro ⟨i, j⟩ hij
              rcases mem_diffInvSetB_mk.mp hij with ⟨hlt, hgt⟩
              dsimp [d1] at h1
              fin_cases i <;> fin_cases j <;> simp at hlt ⊢ <;>
                (try change v⁻¹.entry 1 < v⁻¹.entry 0 at hgt) <;>
                (try change v⁻¹.entry 2 < v⁻¹.entry 0 at hgt) <;> omega
            have hsu_sub : sumInvSetB v ⊆ {(0, 2)} := by
              intro ⟨i, j⟩ hij
              rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hadd⟩
              dsimp [d0] at h0
              fin_cases i <;> fin_cases j <;> simp at hlt ⊢ <;>
                (try change v⁻¹.entry 0 + v⁻¹.entry 1 < 0 at hadd) <;>
                (try change v⁻¹.entry 1 + v⁻¹.entry 2 < 0 at hadd) <;> omega
            have c1 : (shortInvSetB v).card ≤ 2 :=
              le_trans (Finset.card_le_card hsh_sub) (by decide)
            have c2 : (diffInvSetB v).card ≤ 1 :=
              le_trans (Finset.card_le_card hdf_sub) (by decide)
            have c3 : (sumInvSetB v).card ≤ 1 :=
              le_trans (Finset.card_le_card hsu_sub) (by decide)
            unfold lengthB at hlen5
            omega
    · have h12 : d1 ∧ d2 := by
        by_cases h1 : d1 <;> by_cases h2 : d2 <;> simp [h0, h1, h2] at hdes_sum ⊢
      exact hcontra_pair g12 g21 hne_g.2.1
        (h12_le.mpr ⟨h12.1, lt_trans h12.2 h12.1⟩)
        (h21_le.mpr ⟨lt_trans h12.2 h12.1, h12.2⟩)
        hlen_g.2.2.1 hlen_g.2.2.2.1

/-! ## Section 4: Growing-Degree `F(-1) = 0` Unimodal Involution Family `invFamilyI m` (`26_B(c) ⊊ 26_B(a)` for ALL `n ≥ 4`) -/

/-- The infinite involution family `I_m = (1, …, m+1, -(m+4), m+3, -(m+2)) ∈ B_{m+4}` (`n = m + 4 ≥ 4`). -/
public def invFamilyI (m : ℕ) : PermB (m + 4) where
  absPerm := Equiv.swap ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩
  isNeg := fun i ↦ decide (i.val = m + 1 ∨ i.val = m + 3)

public theorem invFamilyI_inv (m : ℕ) : (invFamilyI m)⁻¹ = invFamilyI m := by
  apply PermB.ext
  · apply Equiv.ext; intro i
    change (Equiv.swap (⟨m + 1, by omega⟩ : Fin (m + 4)) ⟨m + 3, by omega⟩).symm i = _
    rw [Equiv.symm_swap]; rfl
  · funext i
    rw [PermB.inv_isNeg]
    change decide ((Equiv.swap (⟨m + 1, by omega⟩ : Fin (m + 4)) ⟨m + 3, by omega⟩ i).val = m + 1 ∨
        (Equiv.swap (⟨m + 1, by omega⟩ : Fin (m + 4)) ⟨m + 3, by omega⟩ i).val = m + 3) =
      decide (i.val = m + 1 ∨ i.val = m + 3)
    by_cases h1 : i = ⟨m + 1, by omega⟩
    · subst h1; simp
    · by_cases h3 : i = ⟨m + 3, by omega⟩
      · subst h3; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]

public theorem isRankSymmetricB_invFamilyI (m : ℕ) : IsRankSymmetricB (invFamilyI m) :=
  isRankSymmetricB_of_inv_eq (invFamilyI_inv m)

/-- The `Φ₂`-quotient polynomial `Q_m(q) = ∑_{j=0}^{2m+4} q^{2j} + q * [m+2]_{q²} * [m+3]_{q²}`. -/
public noncomputable def polyQ (m : ℕ) : Polynomial ℤ :=
  (∑ j ∈ Finset.range (2 * m + 5), Polynomial.X ^ (2 * j)) +
    Polynomial.X * (∑ i ∈ Finset.range (m + 2), Polynomial.X ^ (2 * i)) *
      (∑ j ∈ Finset.range (m + 3), Polynomial.X ^ (2 * j))

/-- Exact evaluation `Q_m(-1) = -(m² + 3m + 1) < 0`. -/
public lemma eval_neg_one_polyQ (m : ℕ) :
    (polyQ m).eval (-1) = -((m ^ 2 + 3 * m + 1 : ℕ) : ℤ) := by
  have heven : ∀ k : ℕ, (∑ j ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ (2 * j)).eval (-1) =
      (k : ℤ) := by
    intro k
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ j ∈ Finset.range k, ((Polynomial.X : Polynomial ℤ) ^ (2 * j)).eval (-1) = 1 := by
      intro j _
      rw [Polynomial.eval_pow, Polynomial.eval_X, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [polyQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
    heven, heven, heven]
  push_cast
  ring

private lemma invFamilyI_entry_lt {m : ℕ} (i : Fin (m + 4)) (hi : i.val ≤ m) :
    (invFamilyI m).entry i = (i.val + 1 : ℤ) := by
  have h1 : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have h3 : i ≠ ⟨m + 3, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [invFamilyI, PermB.entry, Equiv.swap_apply_of_ne_of_ne h1 h3, show i.val ≠ m + 1 by omega,
    show i.val ≠ m + 3 by omega]

private lemma invFamilyI_entry_a (m : ℕ) :
    (invFamilyI m).entry ⟨m + 1, by omega⟩ = -(m + 4 : ℤ) := by
  simp [invFamilyI, PermB.entry]; omega

private lemma invFamilyI_entry_c (m : ℕ) :
    (invFamilyI m).entry ⟨m + 2, by omega⟩ = (m + 3 : ℤ) := by
  have h1 : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨m + 1, by omega⟩ := by intro h; simp at h
  have h3 : (⟨m + 2, by omega⟩ : Fin (m + 4)) ≠ ⟨m + 3, by omega⟩ := by intro h; simp at h
  simp [invFamilyI, PermB.entry, Equiv.swap_apply_of_ne_of_ne h1 h3]; omega

private lemma invFamilyI_entry_b (m : ℕ) :
    (invFamilyI m).entry ⟨m + 3, by omega⟩ = -(m + 2 : ℤ) := by
  simp [invFamilyI, PermB.entry]; omega

/-- Exact characterization of `u ≤ᴮ invFamilyI m` in terms of `u⁻¹.entry`. -/
private lemma weakLEB_invFamilyI_iff {m : ℕ} {u : PermB (m + 4)} :
    u ≤ᴮ invFamilyI m ↔
      (∀ i : Fin (m + 4), i.val ≠ m + 1 → i.val ≠ m + 3 → 0 < u⁻¹.entry i) ∧
      (∀ i j : Fin (m + 4), i < j →
        i.val ≠ m + 1 → i.val ≠ m + 3 → j.val ≠ m + 1 → j.val ≠ m + 3 →
        u⁻¹.entry i < u⁻¹.entry j) ∧
      u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 2, by omega⟩ ∧
      u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 3, by omega⟩ ∧
      0 < u⁻¹.entry ⟨m + 2, by omega⟩ + u⁻¹.entry ⟨m + 3, by omega⟩ := by
  rw [weakLEB_iff_rootInvSetB]
  have hinv := invFamilyI_inv m
  have hentry_ne : ∀ i j : Fin (m + 4), i ≠ j →
      u⁻¹.entry i ≠ u⁻¹.entry j ∧ u⁻¹.entry i + u⁻¹.entry j ≠ 0 := by
    intro i j hij
    constructor
    · intro h
      have h1 := congrArg Int.natAbs h
      rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
      exact hij (u⁻¹.absPerm.injective (Fin.ext (by omega)))
    · intro h
      have h1 : (u⁻¹.entry i).natAbs = (u⁻¹.entry j).natAbs := by omega
      rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
      exact hij (u⁻¹.absPerm.injective (Fin.ext (by omega)))
  constructor
  · rintro ⟨hs, hd, hsum⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 h3
      by_contra hle
      have hne := u⁻¹.entry_ne_zero i
      have hlt : u⁻¹.entry i < 0 := by omega
      have hm := mem_shortInvSetB.mp (hs (mem_shortInvSetB.mpr hlt))
      rw [hinv] at hm
      by_cases hi : i.val ≤ m
      · rw [invFamilyI_entry_lt i hi] at hm; omega
      · have hieq : i = ⟨m + 2, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hieq, invFamilyI_entry_c] at hm; omega
    · intro i j hij hi1 hi3 hj1 hj3
      by_contra hle
      have hne := (hentry_ne i j (ne_of_lt hij)).1
      have hgt : u⁻¹.entry j < u⁻¹.entry i := by omega
      have hm := (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr ⟨hij, hgt⟩))).2
      rw [hinv] at hm
      have hile : i.val ≤ m := by have : i.val < j.val := hij; have := j.isLt; omega
      rw [invFamilyI_entry_lt i hile] at hm
      by_cases hjle : j.val ≤ m
      · rw [invFamilyI_entry_lt j hjle] at hm; have : i.val < j.val := hij; omega
      · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hjeq, invFamilyI_entry_c] at hm; omega
    · by_contra hle
      have hne := (hentry_ne ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ (by intro h; simp at h)).1
      have hgt : u⁻¹.entry ⟨m + 2, by omega⟩ < u⁻¹.entry ⟨m + 1, by omega⟩ := by omega
      have hm := (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr
        ⟨by rw [Fin.lt_def]; simp, hgt⟩))).2
      rw [hinv, invFamilyI_entry_a, invFamilyI_entry_c] at hm; omega
    · by_contra hle
      have hne := (hentry_ne ⟨m + 1, by omega⟩ ⟨m + 3, by omega⟩ (by intro h; simp at h)).1
      have hgt : u⁻¹.entry ⟨m + 3, by omega⟩ < u⁻¹.entry ⟨m + 1, by omega⟩ := by omega
      have hm := (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr
        ⟨by rw [Fin.lt_def]; simp, hgt⟩))).2
      rw [hinv, invFamilyI_entry_a, invFamilyI_entry_b] at hm; omega
    · by_contra hle
      have hne := (hentry_ne ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ (by intro h; simp at h)).2
      have hlt : u⁻¹.entry ⟨m + 2, by omega⟩ + u⁻¹.entry ⟨m + 3, by omega⟩ < 0 := by omega
      have hm := (mem_sumInvSetB_mk.mp (hsum (mem_sumInvSetB_mk.mpr
        ⟨by rw [Fin.lt_def]; simp, hlt⟩))).2
      rw [hinv, invFamilyI_entry_c, invFamilyI_entry_b] at hm; omega
  · rintro ⟨hpos, hinc, hac, hab, hcb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hlt := mem_shortInvSetB.mp hi
      rw [mem_shortInvSetB, hinv]
      by_cases h1 : i.val = m + 1
      · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h1, invFamilyI_entry_a]; omega
      · by_cases h3 : i.val = m + 3
        · rw [show i = ⟨m + 3, by omega⟩ from Fin.ext h3, invFamilyI_entry_b]; omega
        · have := hpos i h1 h3; omega
    · intro ⟨i, j⟩ hij
      rcases mem_diffInvSetB_mk.mp hij with ⟨hlt, hgt⟩
      have hltv : i.val < j.val := hlt
      rw [mem_diffInvSetB_mk, hinv]
      refine ⟨hlt, ?_⟩
      by_cases hj1 : j.val = m + 1
      · have hile : i.val ≤ m := by omega
        rw [show j = ⟨m + 1, by omega⟩ from Fin.ext hj1, invFamilyI_entry_a,
          invFamilyI_entry_lt i hile]
        omega
      · by_cases hj3 : j.val = m + 3
        · rw [show j = ⟨m + 3, by omega⟩ from Fin.ext hj3, invFamilyI_entry_b]
          by_cases hi1 : i.val = m + 1
          · exfalso
            rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1,
              show j = ⟨m + 3, by omega⟩ from Fin.ext hj3] at hgt
            omega
          · by_cases hile : i.val ≤ m
            · rw [invFamilyI_entry_lt i hile]; omega
            · have hieq : i = ⟨m + 2, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
              rw [hieq, invFamilyI_entry_c]; omega
        · -- `j` is in `S_pos` (`j ≤ m` or `j = m + 2`)
          by_cases hi1 : i.val = m + 1
          · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1, hjeq] at hgt
            omega
          · have hi3 : i.val ≠ m + 3 := by have := j.isLt; omega
            have := hinc i j hlt hi1 hi3 hj1 hj3
            omega
    · intro ⟨i, j⟩ hij
      rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hadd⟩
      have hltv : i.val < j.val := hlt
      rw [mem_sumInvSetB_mk, hinv]
      refine ⟨hlt, ?_⟩
      by_cases hi1 : i.val = m + 1
      · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1, invFamilyI_entry_a]
        by_cases hj3 : j.val = m + 3
        · rw [show j = ⟨m + 3, by omega⟩ from Fin.ext hj3, invFamilyI_entry_b]; omega
        · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [hjeq, invFamilyI_entry_c]; omega
      · have hi3 : i.val ≠ m + 3 := by have := j.isLt; omega
        have hipos := hpos i hi1 hi3
        by_cases hj1 : j.val = m + 1
        · have hile : i.val ≤ m := by omega
          rw [show j = ⟨m + 1, by omega⟩ from Fin.ext hj1, invFamilyI_entry_a,
            invFamilyI_entry_lt i hile]
          omega
        · by_cases hj3 : j.val = m + 3
          · by_cases hile : i.val ≤ m
            · rw [show j = ⟨m + 3, by omega⟩ from Fin.ext hj3, invFamilyI_entry_b,
                invFamilyI_entry_lt i hile]
              omega
            · have hieq : i = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hieq, show j = ⟨m + 3, by omega⟩ from Fin.ext hj3] at hadd
              omega
          · have hjpos := hpos j hj1 hj3; omega

/-- Helper: given distinct `p, q : Fin (m + 4)` and sign `negA : Bool`, construct the unique
element `u ∈ B_{m+4}` with `u⁻¹(m+1) = ±(p+1)` (negative iff `negA`), `u⁻¹(m+3) = +(q+1)`,
and `u⁻¹` positive strictly increasing on `{0, …, m, m+2}`. -/
private noncomputable def invFamilyElem (m : ℕ) (p q : Fin (m + 4)) (hpq : p ≠ q)
    (negA : Bool) : PermB (m + 4) :=
  let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
  have hSc : S.card = m + 2 := by
    have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
    rw [Finset.card_pair hpq, Fintype.card_fin] at h1
    change 2 + S.card = m + 4 at h1
    omega
  let fS : Fin (m + 2) ≃o ↥S := S.orderIsoOfFin hSc
  let toAbs : Fin (m + 4) → Fin (m + 4) := fun i ↦
    if h1 : i.val = m + 1 then p
    else if h3 : i.val = m + 3 then q
    else if hle : i.val ≤ m then (fS ⟨i.val, by omega⟩).1
    else (fS ⟨m + 1, by omega⟩).1
  have hbij : Function.Bijective toAbs := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j hEq
    dsimp only [toAbs] at hEq
    have hfS_mem : ∀ k : Fin (m + 2), (fS k).1 ≠ p ∧ (fS k).1 ≠ q := fun k ↦ by
      have hm := Finset.mem_compl.mp (fS k).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hm
    split_ifs at hEq with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    · exact Fin.ext (by omega)
    · exact absurd hEq hpq
    · exact absurd hEq.symm (hfS_mem _).1
    · exact absurd hEq.symm (hfS_mem _).1
    · exact absurd hEq.symm hpq
    · exact Fin.ext (by omega)
    · exact absurd hEq.symm (hfS_mem _).2
    · exact absurd hEq.symm (hfS_mem _).2
    · exact absurd hEq (hfS_mem _).1
    · exact absurd hEq (hfS_mem _).2
    · have := congrArg Fin.val (fS.injective (Subtype.ext hEq)); dsimp at this; exact Fin.ext this
    · have := congrArg Fin.val (fS.injective (Subtype.ext hEq)); dsimp at this; omega
    · exact absurd hEq (hfS_mem _).1
    · exact absurd hEq (hfS_mem _).2
    · have := congrArg Fin.val (fS.injective (Subtype.ext hEq)); dsimp at this; omega
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  (⟨Equiv.ofBijective toAbs hbij, fun i ↦ if i.val = m + 1 then negA else false⟩ : PermB (m + 4))⁻¹

/-- Exact length of `invFamilyElem` in Piece 1 (`negA = false`, `p < q`, `p ≤ m + 1`) and
Piece 2 (`negA = true`, `p ≠ q`). -/
private lemma lengthB_invFamilyElem_piece1 {m : ℕ} {p q : Fin (m + 4)} (hpq : p < q)
    (hp : p.val ≤ m + 1) :
    lengthB (invFamilyElem m p q (ne_of_lt hpq) false) = (m + 1 - p.val) + (m + 3 - q.val) := by
  let u := invFamilyElem m p q (ne_of_lt hpq) false
  let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
  have hSc : S.card = m + 2 := by
    have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
    rw [Finset.card_pair (ne_of_lt hpq), Fintype.card_fin] at h1
    change 2 + S.card = m + 4 at h1; omega
  let fS : Fin (m + 2) ≃o ↥S := S.orderIsoOfFin hSc
  have hu_pos : ∀ i : Fin (m + 4), u⁻¹.isNeg i = false := fun i ↦ by
    simp [u, invFamilyElem]
  have hshort : shortInvSetB u = ∅ := by
    ext i; simp [mem_shortInvSetB, PermB.entry_lt_zero_iff, hu_pos]
  have hsum : sumInvSetB u = ∅ := by
    ext ⟨i, j⟩; simp only [mem_sumInvSetB_mk, Finset.notMem_empty, iff_false, not_and]
    intro _
    have h1 := (PermB.entry_pos_iff u⁻¹ i).mpr (hu_pos i)
    have h2 := (PermB.entry_pos_iff u⁻¹ j).mpr (hu_pos j)
    omega
  have hu_a : u⁻¹.entry ⟨m + 1, by omega⟩ = (p.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry]
  have hu_b : u⁻¹.entry ⟨m + 3, by omega⟩ = (q.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry]
  have hu_c : u⁻¹.entry ⟨m + 2, by omega⟩ = ((fS ⟨m + 1, by omega⟩).1.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry, fS, S]
  have hu_lt : ∀ (i : Fin (m + 4)) (hi : i.val ≤ m),
      u⁻¹.entry i = ((fS ⟨i.val, by omega⟩).1.val + 1 : ℤ) := by
    intro i hi
    have h1 : i.val ≠ m + 1 := by omega
    have h3 : i.val ≠ m + 3 := by omega
    simp [u, invFamilyElem, PermB.entry, h1, h3, hi, fS, S]
  have hfS_max_gt_p : p < (fS ⟨m + 1, by omega⟩).1 := by
    -- Since `p.val ≤ m + 1`, at least one element of `{m+2, m+3}` is in `S` and `> p`.
    have hex : ∃ z ∈ S, p < z := by
      by_cases hq : q.val = m + 3
      · refine ⟨⟨m + 2, by omega⟩, ?_, by rw [Fin.lt_def]; dsimp; omega⟩
        simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
               fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · refine ⟨⟨m + 3, by omega⟩, ?_, by rw [Fin.lt_def]; dsimp; omega⟩
        simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
               fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    rcases hex with ⟨z, hz, hpz⟩
    have hle : z ≤ (fS ⟨m + 1, by omega⟩).1 := by
      have hkle : fS.symm ⟨z, hz⟩ ≤ ⟨m + 1, by omega⟩ := by
        rw [Fin.le_def]; have := (fS.symm ⟨z, hz⟩).isLt; dsimp; omega
      have hmon : (fS (fS.symm ⟨z, hz⟩)).1 ≤ (fS ⟨m + 1, by omega⟩).1 := fS.monotone hkle
      simpa using hmon
    exact lt_of_lt_of_le hpz hle
  -- Split `diffInvSetB u` into `(i, m+1)` (`i ≤ m`) and `(i, m+3)` (`i ∈ {0..m, m+2}`)
  let Da := (diffInvSetB u).filter fun r ↦ r.2.val = m + 1
  let Db := (diffInvSetB u).filter fun r ↦ r.2.val = m + 3
  have hU : diffInvSetB u = Da ∪ Db := by
    ext ⟨i, j⟩
    simp only [Da, Db, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases mem_diffInvSetB_mk.mp h with ⟨hlt, hgt⟩
      have hltv : i.val < j.val := hlt
      by_cases hj1 : j.val = m + 1
      · exact Or.inl ⟨h, hj1⟩
      · by_cases hj3 : j.val = m + 3
        · exact Or.inr ⟨h, hj3⟩
        · exfalso
          by_cases hi1 : i.val = m + 1
          · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1, hjeq, hu_a, hu_c] at hgt
            have : p.val < (fS ⟨m + 1, by omega⟩).1.val := hfS_max_gt_p
            omega
          · have hile : i.val ≤ m := by have := j.isLt; omega
            rw [hu_lt i hile] at hgt
            by_cases hjle : j.val ≤ m
            · rw [hu_lt j hjle] at hgt
              have : (fS ⟨i.val, by omega⟩).1 < (fS ⟨j.val, by omega⟩).1 :=
                fS.strictMono (by rw [Fin.lt_def]; exact hltv)
              have : (fS ⟨i.val, by omega⟩).1.val < (fS ⟨j.val, by omega⟩).1.val := this
              omega
            · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
              rw [hjeq, hu_c] at hgt
              have : (fS ⟨i.val, by omega⟩).1 < (fS ⟨m + 1, by omega⟩).1 :=
                fS.strictMono (by rw [Fin.lt_def]; dsimp; omega)
              have : (fS ⟨i.val, by omega⟩).1.val < (fS ⟨m + 1, by omega⟩).1.val := this
              omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Da Db := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hDa : Da.card = m + 1 - p.val := by
    -- Bijection with `(S.filter (p < ·)).erase (fS ⟨m+1, _⟩)`
    have hcardS : (S.filter fun z ↦ p < z).card = m + 2 - p.val := by
      have hEq : S.filter (fun z ↦ p < z) = (Finset.univ.filter fun z : Fin (m + 4) ↦ p < z).erase q := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_univ, true_and, not_or]
        constructor
        · rintro ⟨⟨_, hzq⟩, hpz⟩; exact ⟨hzq, hpz⟩
        · rintro ⟨hzq, hpz⟩; exact ⟨⟨ne_of_gt hpz, hzq⟩, hpz⟩
      have hqmem : q ∈ (Finset.univ.filter fun z : Fin (m + 4) ↦ p < z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
      have htot : (Finset.univ.filter fun z : Fin (m + 4) ↦ p < z).card = m + 3 - p.val := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        have himg : (Finset.univ.filter fun z : Fin (m + 4) ↦ p < z).image Fin.val =
            Finset.Ico (p.val + 1) (m + 4) := by
          ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by have : p.val < z.val := hz; omega, hzt ▸ z.isLt⟩,
            fun ht ↦ ⟨⟨t, ht.2⟩, by rw [Fin.lt_def]; dsimp; omega, rfl⟩⟩
        rw [himg, Nat.card_Ico]; omega
      rw [hEq, Finset.card_erase_of_mem hqmem, htot]; omega
    have hmax_mem : (fS ⟨m + 1, by omega⟩).1 ∈ S.filter fun z ↦ p < z :=
      Finset.mem_filter.mpr ⟨(fS ⟨m + 1, by omega⟩).2, hfS_max_gt_p⟩
    have hcard_er : ((S.filter fun z ↦ p < z).erase (fS ⟨m + 1, by omega⟩).1).card = m + 1 - p.val := by
      rw [Finset.card_erase_of_mem hmax_mem, hcardS]; omega
    rw [← hcard_er]
    refine Finset.card_bij (fun r _ ↦ u⁻¹.absPerm r.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hr
      rcases Finset.mem_filter.mp hr with ⟨hdiff, hj⟩
      rcases mem_diffInvSetB_mk.mp hdiff with ⟨hlt, hgt⟩
      have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext hj
      have hile : i.val ≤ m := by have : i.val < j.val := hlt; rw [hjeq] at this; dsimp at this; omega
      rw [hu_lt i hile, hjeq, hu_a] at hgt
      have habs : u⁻¹.absPerm i = (fS ⟨i.val, by omega⟩).1 := by
        have h1 : i.val ≠ m + 1 := by omega
        have h3 : i.val ≠ m + 3 := by omega
        simp [u, invFamilyElem, h1, h3, hile, fS, S]
      rw [habs, Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun hEq ↦ ?_, (fS ⟨i.val, by omega⟩).2, by rw [Fin.lt_def]; omega⟩
      have := congrArg Fin.val (fS.injective (Subtype.ext hEq)); dsimp at this; omega
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      exact Prod.ext (u⁻¹.absPerm.injective hEq)
        (Fin.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzne, hzf⟩
      rcases Finset.mem_filter.mp hzf with ⟨hzS, hpz⟩
      let k := fS.symm ⟨z, hzS⟩
      have hkne : k.val ≠ m + 1 := fun hk ↦ hzne (by
        have hkeq : k = ⟨m + 1, by omega⟩ := Fin.ext hk
        have : fS k = ⟨z, hzS⟩ := fS.apply_symm_apply _
        rw [hkeq] at this; exact (congrArg Subtype.val this).symm)
      have hkle : k.val ≤ m := by have := k.isLt; omega
      let i : Fin (m + 4) := ⟨k.val, by omega⟩
      have hile : i.val ≤ m := hkle
      have habs : u⁻¹.absPerm i = z := by
        have h1 : i.val ≠ m + 1 := by dsimp [i]; omega
        have h3 : i.val ≠ m + 3 := by dsimp [i]; omega
        simp only [u, invFamilyElem, inv_inv, Equiv.ofBijective_apply, h1, h3, hile, ↓reduceDIte]
        change (fS ⟨k.val, by omega⟩).1 = z
        have hk_eq : (⟨k.val, by omega⟩ : Fin (m + 2)) = k := Fin.ext rfl
        rw [hk_eq]
        exact congrArg Subtype.val (fS.apply_symm_apply _)
      refine ⟨(i, ⟨m + 1, by omega⟩), ?_, habs⟩
      refine Finset.mem_filter.mpr ⟨mem_diffInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; dsimp [i]; omega, ?_⟩, rfl⟩
      rw [hu_lt i hile, hu_a]
      have hz_eq : (fS ⟨i.val, by dsimp [i]; omega⟩).1 = z := by
        have hk_eq : (⟨i.val, by dsimp [i]; omega⟩ : Fin (m + 2)) = k := Fin.ext rfl
        rw [hk_eq]
        exact congrArg Subtype.val (fS.apply_symm_apply _)
      rw [hz_eq]
      have : p.val < z.val := hpz; omega
  have hDb : Db.card = m + 3 - q.val := by
    have htot : (Finset.univ.filter fun z : Fin (m + 4) ↦ q < z).card = m + 3 - q.val := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have himg : (Finset.univ.filter fun z : Fin (m + 4) ↦ q < z).image Fin.val =
          Finset.Ico (q.val + 1) (m + 4) := by
        ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by have : q.val < z.val := hz; omega, hzt ▸ z.isLt⟩,
          fun ht ↦ ⟨⟨t, ht.2⟩, by rw [Fin.lt_def]; dsimp; omega, rfl⟩⟩
      rw [himg, Nat.card_Ico]; omega
    rw [← htot]
    refine Finset.card_bij (fun r _ ↦ u⁻¹.absPerm r.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hr
      rcases Finset.mem_filter.mp hr with ⟨hdiff, hj⟩
      rcases mem_diffInvSetB_mk.mp hdiff with ⟨_, hgt⟩
      have hjeq : j = ⟨m + 3, by omega⟩ := Fin.ext hj
      rw [hjeq, hu_b] at hgt
      have hi_e : u⁻¹.entry i = ((u⁻¹.absPerm i).val + 1 : ℤ) := by
        simp only [PermB.entry, hu_pos i, Bool.false_eq_true, ↓reduceIte]
      rw [hi_e] at hgt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp only; omega⟩
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      exact Prod.ext (u⁻¹.absPerm.injective hEq)
        (Fin.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    · intro z hz
      have hqz : q < z := (Finset.mem_filter.mp hz).2
      let i := u⁻¹.absPerm.symm z
      have hi_ne_b : i ≠ ⟨m + 3, by omega⟩ := fun h ↦ by
        have := congrArg u⁻¹.absPerm h
        simp only [i, Equiv.apply_symm_apply] at this
        have hb : u⁻¹.absPerm ⟨m + 3, by omega⟩ = q := by simp [u, invFamilyElem]
        rw [hb] at this; exact ne_of_gt hqz this
      have hi_lt : i < ⟨m + 3, by omega⟩ := by
        rw [Fin.lt_def]; have := i.isLt
        have hne : i.val ≠ m + 3 := fun h ↦ hi_ne_b (Fin.ext h); dsimp; omega
      refine ⟨(i, ⟨m + 3, by omega⟩), ?_, by simp [i]⟩
      refine Finset.mem_filter.mpr ⟨mem_diffInvSetB_mk.mpr ⟨hi_lt, ?_⟩, rfl⟩
      have hi_e : u⁻¹.entry i = (z.val + 1 : ℤ) := by
        simp only [PermB.entry, hu_pos i, Bool.false_eq_true, ↓reduceIte, i, Equiv.apply_symm_apply]
      rw [hi_e, hu_b]; have : q.val < z.val := hqz; omega
  change (shortInvSetB u).card + (diffInvSetB u).card + (sumInvSetB u).card = _
  simp only [hshort, hsum, hU, Finset.card_union_of_disjoint hdisj, hDa, hDb, Finset.card_empty]
  omega

private lemma lengthB_invFamilyElem_piece2 {m : ℕ} {p q : Fin (m + 4)} (hpq : p ≠ q) :
    lengthB (invFamilyElem m p q hpq true) =
      (m + 2) + (if q.val < p.val then p.val - 1 else p.val) + (m + 3 - q.val) := by
  let u := invFamilyElem m p q hpq true
  let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
  have hSc : S.card = m + 2 := by
    have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
    rw [Finset.card_pair hpq, Fintype.card_fin] at h1
    change 2 + S.card = m + 4 at h1; omega
  let fS : Fin (m + 2) ≃o ↥S := S.orderIsoOfFin hSc
  have hu_a : u⁻¹.entry ⟨m + 1, by omega⟩ = -(p.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry]
  have hu_b : u⁻¹.entry ⟨m + 3, by omega⟩ = (q.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry]
  have hu_c : u⁻¹.entry ⟨m + 2, by omega⟩ = ((fS ⟨m + 1, by omega⟩).1.val + 1 : ℤ) := by
    simp [u, invFamilyElem, PermB.entry, fS, S]
  have hu_lt : ∀ (i : Fin (m + 4)) (hi : i.val ≤ m),
      u⁻¹.entry i = ((fS ⟨i.val, by omega⟩).1.val + 1 : ℤ) := by
    intro i hi
    have h1 : i.val ≠ m + 1 := by omega
    have h3 : i.val ≠ m + 3 := by omega
    simp [u, invFamilyElem, PermB.entry, h1, h3, hi, fS, S]
  have hu_pos : ∀ i : Fin (m + 4), i.val ≠ m + 1 → 0 < u⁻¹.entry i := by
    intro i hi
    by_cases h3 : i.val = m + 3
    · rw [show i = ⟨m + 3, by omega⟩ from Fin.ext h3, hu_b]; omega
    · by_cases hle : i.val ≤ m
      · rw [hu_lt i hle]; omega
      · rw [show i = ⟨m + 2, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega), hu_c]; omega
  -- 1. `shortInvSetB u = {⟨m+1, _⟩}`
  have hshort : shortInvSetB u = {⟨m + 1, by omega⟩} := by
    ext i; simp only [mem_shortInvSetB, Finset.mem_singleton]
    by_cases h1 : i.val = m + 1
    · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h1, hu_a]; simp; omega
    · have := hu_pos i h1
      have hne : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp only [hne, iff_false]; omega
  -- 2. `diffInvSetB u`: `(i, m+1)` for ALL `i ≤ m` (count `m+1`), plus `(i, m+3)` for `i ∈ S_pos` with `u⁻¹(i) > q+1`
  let Da := (diffInvSetB u).filter fun r ↦ r.2.val = m + 1
  let Db := (diffInvSetB u).filter fun r ↦ r.2.val = m + 3
  have hDU : diffInvSetB u = Da ∪ Db := by
    ext ⟨i, j⟩; simp only [Da, Db, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases mem_diffInvSetB_mk.mp h with ⟨hlt, hgt⟩
      have hltv : i.val < j.val := hlt
      by_cases hj1 : j.val = m + 1
      · exact Or.inl ⟨h, hj1⟩
      · by_cases hj3 : j.val = m + 3
        · exact Or.inr ⟨h, hj3⟩
        · exfalso
          by_cases hi1 : i.val = m + 1
          · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1, hu_a] at hgt
            have := hu_pos j hj1; omega
          · have hile : i.val ≤ m := by have := j.isLt; omega
            rw [hu_lt i hile] at hgt
            by_cases hjle : j.val ≤ m
            · rw [hu_lt j hjle] at hgt
              have : (fS ⟨i.val, by omega⟩).1.val < (fS ⟨j.val, by omega⟩).1.val :=
                fS.strictMono (by rw [Fin.lt_def]; exact hltv)
              omega
            · rw [show j = ⟨m + 2, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega), hu_c] at hgt
              have : (fS ⟨i.val, by omega⟩).1.val < (fS ⟨m + 1, by omega⟩).1.val :=
                fS.strictMono (by rw [Fin.lt_def]; dsimp; omega)
              omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hDdisj : Disjoint Da Db := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hDa : Da.card = m + 1 := by
    refine (Finset.card_bij (fun r _ ↦ r.1.val) ?_ ?_ ?_).trans (Finset.card_range (m + 1))
    · intro ⟨i, j⟩ hr
      rcases Finset.mem_filter.mp hr with ⟨hd, hj⟩
      dsimp only at hj
      have : i.val < j.val := (mem_diffInvSetB_mk.mp hd).1
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      exact Prod.ext (Fin.ext hEq)
        (Fin.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      refine ⟨(⟨t, by omega⟩, ⟨m + 1, by omega⟩), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_diffInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; dsimp; omega, ?_⟩, rfl⟩
      rw [hu_lt ⟨t, by omega⟩ (by dsimp; omega), hu_a]; omega
  have hDb : Db.card = (S.filter fun z ↦ q < z).card := by
    refine Finset.card_bij (fun r _ ↦ u⁻¹.absPerm r.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hr
      rcases Finset.mem_filter.mp hr with ⟨hd, hj⟩
      rcases mem_diffInvSetB_mk.mp hd with ⟨hlt, hgt⟩
      have hjeq : j = ⟨m + 3, by omega⟩ := Fin.ext hj
      rw [hjeq, hu_b] at hgt
      have hi1 : i.val ≠ m + 1 := fun h ↦ by
        rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h, hu_a] at hgt; omega
      have hi3 : i.val ≠ m + 3 := by have : i.val < j.val := hlt; rw [hjeq] at this; dsimp at this; omega
      have hf : u⁻¹.isNeg i = false := (PermB.entry_pos_iff u⁻¹ i).mp (hu_pos i hi1)
      have hi_e : u⁻¹.entry i = ((u⁻¹.absPerm i).val + 1 : ℤ) := by
        simp only [PermB.entry, hf, Bool.false_eq_true, ↓reduceIte]
      rw [hi_e] at hgt
      have hmemS : u⁻¹.absPerm i ∈ S := by
        simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        have ha : u⁻¹.absPerm ⟨m + 1, by omega⟩ = p := by simp [u, invFamilyElem]
        have hb : u⁻¹.absPerm ⟨m + 3, by omega⟩ = q := by simp [u, invFamilyElem]
        exact ⟨fun h ↦ hi1 (congrArg Fin.val (u⁻¹.absPerm.injective (h.trans ha.symm))),
               fun h ↦ hi3 (congrArg Fin.val (u⁻¹.absPerm.injective (h.trans hb.symm)))⟩
      exact Finset.mem_filter.mpr ⟨hmemS, by rw [Fin.lt_def]; dsimp only; omega⟩
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      exact Prod.ext (u⁻¹.absPerm.injective hEq)
        (Fin.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hqz⟩
      let i := u⁻¹.absPerm.symm z
      have ha : u⁻¹.absPerm ⟨m + 1, by omega⟩ = p := by simp [u, invFamilyElem]
      have hb : u⁻¹.absPerm ⟨m + 3, by omega⟩ = q := by simp [u, invFamilyElem]
      have hzpq := Finset.mem_compl.mp hzS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzpq
      have hi1 : i.val ≠ m + 1 := fun h ↦ hzpq.1 (by
        have heq : i = ⟨m + 1, by omega⟩ := Fin.ext h
        rw [← ha, ← heq]; exact (Equiv.apply_symm_apply _ _).symm)
      have hi3 : i.val ≠ m + 3 := fun h ↦ hzpq.2 (by
        have heq : i = ⟨m + 3, by omega⟩ := Fin.ext h
        rw [← hb, ← heq]; exact (Equiv.apply_symm_apply _ _).symm)
      refine ⟨(i, ⟨m + 3, by omega⟩), ?_, by simp [i]⟩
      refine Finset.mem_filter.mpr ⟨mem_diffInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; have := i.isLt; dsimp; omega, ?_⟩, rfl⟩
      have hf : u⁻¹.isNeg i = false := (PermB.entry_pos_iff u⁻¹ i).mp (hu_pos i hi1)
      have hi_e : u⁻¹.entry i = (z.val + 1 : ℤ) := by
        simp only [PermB.entry, hf, Bool.false_eq_true, ↓reduceIte, i, Equiv.apply_symm_apply]
      rw [hi_e, hu_b]; have : q.val < z.val := hqz; omega
  -- 3. `sumInvSetB u`: pairs involving `a = m+1` with `u⁻¹(other) < p+1` (count = `(S.filter (· < p)).card + [q < p]`)
  have hsum : (sumInvSetB u).card =
      (Finset.univ.filter fun z : Fin (m + 4) ↦ z < p).card := by
    -- Bijection: each pair `{a, i}` in `sumInvSetB u` maps to `u⁻¹.absPerm i`!
    refine Finset.card_bij (fun r _ ↦ if r.1.val = m + 1 then u⁻¹.absPerm r.2 else u⁻¹.absPerm r.1)
      ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hadd⟩
      have hltv : i.val < j.val := hlt
      by_cases hi1 : i.val = m + 1
      · simp only [hi1, ↓reduceIte]
        have hj1 : j.val ≠ m + 1 := by omega
        have hf := (PermB.entry_pos_iff u⁻¹ j).mp (hu_pos j hj1)
        have hje : u⁻¹.entry j = ((u⁻¹.absPerm j).val + 1 : ℤ) := by
          simp only [PermB.entry, hf, Bool.false_eq_true, ↓reduceIte]
        rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1, hu_a, hje] at hadd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; omega⟩
      · have hj1 : j.val = m + 1 := by
          by_contra hj1
          have := hu_pos i hi1; have := hu_pos j hj1; omega
        simp only [hi1, ↓reduceIte]
        have hf := (PermB.entry_pos_iff u⁻¹ i).mp (hu_pos i hi1)
        have hie : u⁻¹.entry i = ((u⁻¹.absPerm i).val + 1 : ℤ) := by
          simp only [PermB.entry, hf, Bool.false_eq_true, ↓reduceIte]
        rw [show j = ⟨m + 1, by omega⟩ from Fin.ext hj1, hu_a, hie] at hadd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; omega⟩
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      have h1' := mem_sumInvSetB_mk.mp h1
      have h2' := mem_sumInvSetB_mk.mp h2
      have h1a : i₁.val = m + 1 ∨ j₁.val = m + 1 := by
        by_contra hc; push Not at hc
        have := hu_pos i₁ hc.1; have := hu_pos j₁ hc.2; omega
      have h2a : i₂.val = m + 1 ∨ j₂.val = m + 1 := by
        by_contra hc; push Not at hc
        have := hu_pos i₂ hc.1; have := hu_pos j₂ hc.2; omega
      have hlt1 : i₁.val < j₁.val := h1'.1
      have hlt2 : i₂.val < j₂.val := h2'.1
      dsimp only at hEq
      split_ifs at hEq with c1 c2 c2
      · exact Prod.ext (Fin.ext (by dsimp only at *; omega)) (u⁻¹.absPerm.injective hEq)
      · have hjeq := u⁻¹.absPerm.injective hEq
        have hj2 : j₂.val = m + 1 := h2a.resolve_left c2
        have : j₁.val = i₂.val := congrArg Fin.val hjeq
        omega
      · have hjeq := u⁻¹.absPerm.injective hEq
        have hj1 : j₁.val = m + 1 := h1a.resolve_left c1
        have : i₁.val = j₂.val := congrArg Fin.val hjeq
        omega
      · have hj1 : j₁.val = m + 1 := h1a.resolve_left c1
        have hj2 : j₂.val = m + 1 := h2a.resolve_left c2
        exact Prod.ext (u⁻¹.absPerm.injective hEq) (Fin.ext (by dsimp only; omega))
    · intro z hz
      have hzp : z < p := (Finset.mem_filter.mp hz).2
      let i := u⁻¹.absPerm.symm z
      have ha : u⁻¹.absPerm ⟨m + 1, by omega⟩ = p := by simp [u, invFamilyElem]
      have hi1 : i.val ≠ m + 1 := fun h ↦ ne_of_lt hzp (by
        have heq : i = ⟨m + 1, by omega⟩ := Fin.ext h
        rw [← ha, ← heq]; exact (Equiv.apply_symm_apply _ _).symm)
      have hf := (PermB.entry_pos_iff u⁻¹ i).mp (hu_pos i hi1)
      have hie : u⁻¹.entry i = (z.val + 1 : ℤ) := by
        simp only [PermB.entry, hf, Bool.false_eq_true, ↓reduceIte, i, Equiv.apply_symm_apply]
      by_cases hilt : i.val < m + 1
      · refine ⟨(i, ⟨m + 1, by omega⟩), ?_, by simp only [hi1, ↓reduceIte, i, Equiv.apply_symm_apply]⟩
        rw [mem_sumInvSetB_mk, hie, hu_a]
        exact ⟨by rw [Fin.lt_def]; exact hilt, by have : z.val < p.val := hzp; omega⟩
      · refine ⟨(⟨m + 1, by omega⟩, i), ?_, by simp only [↓reduceIte, i, Equiv.apply_symm_apply]⟩
        rw [mem_sumInvSetB_mk, hie, hu_a]
        exact ⟨by rw [Fin.lt_def]; dsimp; omega, by have : z.val < p.val := hzp; omega⟩
  have hsum_card : (Finset.univ.filter fun z : Fin (m + 4) ↦ z < p).card = p.val := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    have himg : (Finset.univ.filter fun z : Fin (m + 4) ↦ z < p).image Fin.val = Finset.range p.val := by
      ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨z, hz, hzt⟩ ↦ hzt ▸ hz, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
    rw [himg, Finset.card_range]
  have hS_gt_q : (S.filter fun z ↦ q < z).card =
      if q.val < p.val then m + 3 - q.val - 1 else m + 3 - q.val := by
    have htot : (Finset.univ.filter fun z : Fin (m + 4) ↦ q < z).card = m + 3 - q.val := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have himg : (Finset.univ.filter fun z : Fin (m + 4) ↦ q < z).image Fin.val =
          Finset.Ico (q.val + 1) (m + 4) := by
        ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by have : q.val < z.val := hz; omega, hzt ▸ z.isLt⟩,
          fun ht ↦ ⟨⟨t, ht.2⟩, by rw [Fin.lt_def]; dsimp; omega, rfl⟩⟩
      rw [himg, Nat.card_Ico]; omega
    by_cases hqp : q.val < p.val
    · have hEq : S.filter (fun z ↦ q < z) =
          (Finset.univ.filter fun z : Fin (m + 4) ↦ q < z).erase p := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, Finset.mem_univ, true_and, not_or]
        exact ⟨fun ⟨⟨hzp, _⟩, hqz⟩ ↦ ⟨hzp, hqz⟩, fun ⟨hzp, hqz⟩ ↦ ⟨⟨hzp, ne_of_gt hqz⟩, hqz⟩⟩
      have hpmem : p ∈ Finset.univ.filter fun z : Fin (m + 4) ↦ q < z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩
      rw [hEq, Finset.card_erase_of_mem hpmem, htot]
      simp only [hqp, ↓reduceIte]
    · have hEq : S.filter (fun z ↦ q < z) = Finset.univ.filter fun z : Fin (m + 4) ↦ q < z := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_univ, true_and, not_or]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun hqz ↦ ⟨⟨fun hzp ↦ ?_, ne_of_gt hqz⟩, hqz⟩⟩
        rw [hzp] at hqz; exact hqp hqz
      rw [hEq, htot]
      simp only [hqp, ↓reduceIte]
  rw [lengthB, hshort, Finset.card_singleton, hDU, Finset.card_union_of_disjoint hDdisj,
    hDa, hDb, hS_gt_q, hsum, hsum_card]
  split_ifs with hqp <;> omega

private lemma lengthB_invFamilyI (m : ℕ) : lengthB (invFamilyI m) = 4 * m + 9 := by
  have hinv := invFamilyI_inv m
  have hsh : (shortInvSetB (invFamilyI m)).card = 2 := by
    have hEq : shortInvSetB (invFamilyI m) = {⟨m + 1, by omega⟩, ⟨m + 3, by omega⟩} := by
      ext i; simp only [mem_shortInvSetB, hinv, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : i.val = m + 1
      · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h1, invFamilyI_entry_a]; simp; omega
      · by_cases h3 : i.val = m + 3
        · rw [show i = ⟨m + 3, by omega⟩ from Fin.ext h3, invFamilyI_entry_b]; simp; omega
        · have hne1 : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
          have hne3 : i ≠ ⟨m + 3, by omega⟩ := fun h ↦ h3 (congrArg Fin.val h)
          simp only [hne1, hne3, or_self, iff_false]
          by_cases hle : i.val ≤ m
          · rw [invFamilyI_entry_lt i hle]; omega
          · rw [show i = ⟨m + 2, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega),
              invFamilyI_entry_c]; omega
    rw [hEq, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hdi : (diffInvSetB (invFamilyI m)).card = 2 * m + 3 := by
    let A1 := (Finset.univ : Finset (Fin (m + 1))).image fun t ↦
      ((⟨t.val, by omega⟩ : Fin (m + 4)), (⟨m + 1, by omega⟩ : Fin (m + 4)))
    let A2 := (Finset.univ : Finset (Fin (m + 1))).image fun t ↦
      ((⟨t.val, by omega⟩ : Fin (m + 4)), (⟨m + 3, by omega⟩ : Fin (m + 4)))
    let A3 : Finset (Fin (m + 4) × Fin (m + 4)) := {(⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩)}
    have hEq : diffInvSetB (invFamilyI m) = A1 ∪ A2 ∪ A3 := by
      ext ⟨i, j⟩
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, mem_diffInvSetB_mk, hinv]
      constructor
      · rintro ⟨hlt, hgt⟩
        have hltv : i.val < j.val := hlt
        by_cases hj1 : j.val = m + 1
        · left; left
          exact ⟨⟨i.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext hj1.symm)⟩
        · by_cases hj3 : j.val = m + 3
          · by_cases hi : i.val ≤ m
            · left; right
              exact ⟨⟨i.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext hj3.symm)⟩
            · by_cases hi1 : i.val = m + 1
              · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1,
                  show j = ⟨m + 3, by omega⟩ from Fin.ext hj3,
                  invFamilyI_entry_a, invFamilyI_entry_b] at hgt; omega
              · right; exact Prod.ext (Fin.ext (by have := i.isLt; dsimp; omega)) (Fin.ext hj3)
          · exfalso
            by_cases hi1 : i.val = m + 1
            · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi1,
                show j = ⟨m + 2, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega),
                invFamilyI_entry_a, invFamilyI_entry_c] at hgt; omega
            · have hile : i.val ≤ m := by have := j.isLt; omega
              rw [invFamilyI_entry_lt i hile] at hgt
              by_cases hjle : j.val ≤ m
              · rw [invFamilyI_entry_lt j hjle] at hgt; omega
              · rw [show j = ⟨m + 2, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega),
                  invFamilyI_entry_c] at hgt; omega
      · rintro ((⟨t, hEq⟩ | ⟨t, hEq⟩) | hEq)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_lt ⟨t.val, by omega⟩ (by dsimp; omega), invFamilyI_entry_a]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by omega⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_lt ⟨t.val, by omega⟩ (by dsimp; omega), invFamilyI_entry_b]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by omega⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_c, invFamilyI_entry_b]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by omega⟩
    have hd1 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have := congrArg Fin.val (Prod.mk.inj hEq).2; dsimp at this; omega
    have hd2 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [Finset.mem_singleton.mp h2] at h1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hEq⟩
        have := congrArg Fin.val (Prod.mk.inj hEq).2; dsimp at this; omega
      · rcases Finset.mem_image.mp h1 with ⟨t, _, hEq⟩
        have := congrArg Fin.val (Prod.mk.inj hEq).1; dsimp at this; omega
    have hc1 : A1.card = m + 1 := by
      dsimp only [A1]
      rw [Finset.card_image_of_injective _ (fun (a b : Fin (m + 1)) h ↦
        Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h).1; dsimp at this; exact this)),
        Finset.card_univ, Fintype.card_fin]
    have hc2 : A2.card = m + 1 := by
      dsimp only [A2]
      rw [Finset.card_image_of_injective _ (fun (a b : Fin (m + 1)) h ↦
        Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h).1; dsimp at this; exact this)),
        Finset.card_univ, Fintype.card_fin]
    rw [hEq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc1, hc2,
      Finset.card_singleton]; omega
  have hsu : (sumInvSetB (invFamilyI m)).card = 2 * m + 4 := by
    let B1 := (Finset.univ : Finset (Fin (m + 1))).image fun t ↦
      ((⟨t.val, by omega⟩ : Fin (m + 4)), (⟨m + 1, by omega⟩ : Fin (m + 4)))
    let B2 := (Finset.univ : Finset (Fin (m + 1))).image fun t ↦
      ((⟨t.val, by omega⟩ : Fin (m + 4)), (⟨m + 3, by omega⟩ : Fin (m + 4)))
    let B3 : Finset (Fin (m + 4) × Fin (m + 4)) :=
      {(⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩), (⟨m + 1, by omega⟩, ⟨m + 3, by omega⟩)}
    have hEq : sumInvSetB (invFamilyI m) = B1 ∪ B2 ∪ B3 := by
      ext ⟨i, j⟩
      simp only [B1, B2, B3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, mem_sumInvSetB_mk, hinv]
      constructor
      · rintro ⟨hlt, hadd⟩
        have hltv : i.val < j.val := hlt
        by_cases hj1 : j.val = m + 1
        · left; left; exact ⟨⟨i.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext hj1.symm)⟩
        · by_cases hi1 : i.val = m + 1
          · right
            by_cases hj2 : j.val = m + 2
            · left; exact Prod.ext (Fin.ext hi1) (Fin.ext hj2)
            · right; exact Prod.ext (Fin.ext hi1) (Fin.ext (by have := j.isLt; dsimp; omega))
          · by_cases hj3 : j.val = m + 3
            · by_cases hile : i.val ≤ m
              · left; right; exact ⟨⟨i.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext hj3.symm)⟩
              · rw [show i = ⟨m + 2, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega),
                  show j = ⟨m + 3, by omega⟩ from Fin.ext hj3,
                  invFamilyI_entry_c, invFamilyI_entry_b] at hadd; omega
            · exfalso
              have hile : i.val ≤ m := by have := j.isLt; omega
              rw [invFamilyI_entry_lt i hile] at hadd
              by_cases hjle : j.val ≤ m
              · rw [invFamilyI_entry_lt j hjle] at hadd; omega
              · rw [show j = ⟨m + 2, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega),
                  invFamilyI_entry_c] at hadd; omega
      · rintro ((⟨t, hEq⟩ | ⟨t, hEq⟩) | (hEq | hEq))
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_lt ⟨t.val, by omega⟩ (by dsimp; omega), invFamilyI_entry_a]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by dsimp; omega⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_lt ⟨t.val, by omega⟩ (by dsimp; omega), invFamilyI_entry_b]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by dsimp; omega⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_a, invFamilyI_entry_c]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by omega⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rw [invFamilyI_entry_a, invFamilyI_entry_b]
          exact ⟨by rw [Fin.lt_def]; dsimp; omega, by omega⟩
    have hd1 : Disjoint B1 B2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have := congrArg Fin.val (Prod.mk.inj hEq).2; dsimp at this; omega
    have hd2 : Disjoint (B1 ∪ B2) B3 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have hp1 : p.1.val = m + 1 := by
        rcases Finset.mem_insert.mp h2 with rfl | h2
        · rfl
        · rw [Finset.mem_singleton.mp h2]
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        dsimp at hp1; omega
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        dsimp at hp1; omega
    have hc1 : B1.card = m + 1 := by
      dsimp only [B1]
      rw [Finset.card_image_of_injective _ (fun (a b : Fin (m + 1)) h ↦
        Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h).1; dsimp at this; exact this)),
        Finset.card_univ, Fintype.card_fin]
    have hc2 : B2.card = m + 1 := by
      dsimp only [B2]
      rw [Finset.card_image_of_injective _ (fun (a b : Fin (m + 1)) h ↦
        Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h).1; dsimp at this; exact this)),
        Finset.card_univ, Fintype.card_fin]
    have hc3 : B3.card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega)
    rw [hEq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc1, hc2, hc3]
    omega
  rw [lengthB, hsh, hdi, hsu]
  omega

/-- Exact 3-piece sum polynomial for `I_m`:
`S₁(m) = ∑_{r=0}^{m+1} q^r [r+2]_q`, `S₂(m) = q^{m+2} [m+3]_q [m+4]_q`,
`S₃(m) = ∑_{r=0}^{m+1} ∑_{s=0}^{r+1} q^{(4m+9) - (r+s)}`. -/
private noncomputable def piece1Poly (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 2), Polynomial.X ^ r * qInt (r + 2)

private noncomputable def piece3Poly (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 2), ∑ s ∈ Finset.range (r + 2), Polynomial.X ^ (4 * m + 9 - (r + s))

/-- Pure algebraic identity: `S₁(m) + q^{m+2}[m+3]_q[m+4]_q + S₃(m) = [2]_q * Q_m(q)`. -/
private lemma three_pieces_eq_qInt_two_mul_polyQ (m : ℕ) :
    piece1Poly m + Polynomial.X ^ (m + 2) * qInt (m + 3) * qInt (m + 4) + piece3Poly m =
      qInt 2 * polyQ m := by
  have hq2_even : ∀ k : ℕ,
      qInt 2 * (∑ j ∈ Finset.range k, Polynomial.X ^ (2 * j)) = qInt (2 * k) := by
    intro k
    induction k with
    | zero => simp [qInt]
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 2 * (r + 1) = 2 * r + 2 by omega, qInt_add]
      ring
  induction m with
  | zero =>
    simp only [piece1Poly, piece3Poly, polyQ, qInt, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    ring
  | succ k ih =>
    -- Compare `(m = k + 1) - X^2 * (m = k)` on both sides!
    have hP1 : piece1Poly (k + 1) =
        qInt 2 + Polynomial.X * qInt (k + 2) + Polynomial.X ^ 2 * piece1Poly k := by
      rw [piece1Poly, Finset.sum_range_succ', piece1Poly, Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.range (k + 2),
          Polynomial.X ^ (r + 1) * qInt (r + 1 + 2) =
            Polynomial.X ^ (r + 1) + Polynomial.X ^ 2 * (Polynomial.X ^ r * qInt (r + 2)) := by
        intro r _
        have hq : qInt (r + 1 + 2) = 1 + Polynomial.X * qInt (r + 2) := by
          have := qInt_add 1 (r + 2)
          rw [show 1 + (r + 2) = r + 1 + 2 by omega] at this
          simpa [qInt] using this
        rw [hq]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hXsum : ∑ r ∈ Finset.range (k + 2), (Polynomial.X : Polynomial ℤ) ^ (r + 1) =
          Polynomial.X * qInt (k + 2) := by
        rw [qInt, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hXsum]; simp; ring
    have hP3 : piece3Poly (k + 1) =
        Polynomial.X ^ (4 * k + 12) * qInt 2 + Polynomial.X ^ (3 * k + 11) * qInt (k + 2) +
          Polynomial.X ^ 2 * piece3Poly k := by
      rw [piece3Poly, Finset.sum_range_succ', piece3Poly, Finset.mul_sum]
      have h0 : ∑ s ∈ Finset.range (0 + 2), (Polynomial.X : Polynomial ℤ) ^ (4 * (k + 1) + 9 - (0 + s)) =
          Polynomial.X ^ (4 * k + 12) * qInt 2 := by
        have h00 : 4 * (k + 1) + 9 - (0 + 0) = 4 * k + 13 := by omega
        have h01 : 4 * (k + 1) + 9 - (0 + 1) = 4 * k + 12 := by omega
        simp only [qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h00, h01]
        ring
      have hterm : ∀ r ∈ Finset.range (k + 2),
          (∑ s ∈ Finset.range (r + 1 + 2), (Polynomial.X : Polynomial ℤ) ^ (4 * (k + 1) + 9 - (r + 1 + s))) =
            Polynomial.X ^ (4 * k + 12 - r) +
              Polynomial.X ^ 2 * ∑ s ∈ Finset.range (r + 2), Polynomial.X ^ (4 * k + 9 - (r + s)) := by
        intro r hr
        have hrlt := Finset.mem_range.mp hr
        rw [Finset.sum_range_succ', Finset.mul_sum]
        have hlast : 4 * (k + 1) + 9 - (r + 1 + 0) = 4 * k + 12 - r := by omega
        rw [hlast, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        have hslt := Finset.mem_range.mp hs
        rw [← pow_add]
        congr 1; omega
      rw [h0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hrev : ∑ r ∈ Finset.range (k + 2), (Polynomial.X : Polynomial ℤ) ^ (4 * k + 12 - r) =
          Polynomial.X ^ (3 * k + 11) * qInt (k + 2) := by
        rw [qInt, Finset.mul_sum, ← Finset.sum_range_reflect (fun r ↦ (Polynomial.X : Polynomial ℤ) ^ (4 * k + 12 - r)) (k + 2)]
        apply Finset.sum_congr rfl
        intro r hr
        have hrlt := Finset.mem_range.mp hr
        rw [← pow_add]; congr 1; omega
      rw [hrev]; ring
    have hP2 : Polynomial.X ^ (k + 1 + 2) * qInt (k + 1 + 3) * qInt (k + 1 + 4) =
        Polynomial.X ^ 2 * (Polynomial.X ^ (k + 2) * qInt (k + 3) * qInt (k + 4)) +
          Polynomial.X ^ (k + 3) * qInt (k + 4) * (1 + Polynomial.X ^ (k + 4)) := by
      have hq : qInt (k + 1 + 4) = 1 + Polynomial.X * qInt (k + 3) + Polynomial.X ^ (k + 4) := by
        have h1 := qInt_add 1 (k + 3)
        have h2 := qInt_add (k + 4) 1
        have hq1 : qInt 1 = 1 := by simp [qInt]
        rw [show 1 + (k + 3) = k + 4 by omega, hq1, pow_one] at h1
        rw [show (k + 4) + 1 = k + 1 + 4 by omega, hq1, mul_one] at h2
        rw [h2, h1]
      rw [hq, show k + 1 + 3 = k + 4 by omega]; ring
    have hQstep : qInt 2 * polyQ (k + 1) =
        Polynomial.X ^ 2 * (qInt 2 * polyQ k) +
          qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
          Polynomial.X * qInt (2 * k + 6) * (1 + Polynomial.X ^ (2 * k + 6)) := by
      have he1 : ∑ j ∈ Finset.range (2 * (k + 1) + 5), (Polynomial.X : Polynomial ℤ) ^ (2 * j) =
          1 + Polynomial.X ^ (4 * k + 12) +
            Polynomial.X ^ 2 * ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j) := by
        rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ', Finset.mul_sum]
        have hshift : ∑ j ∈ Finset.range (2 * k + 5), (Polynomial.X : Polynomial ℤ) ^ (2 * (j + 1)) =
            ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ 2 * Polynomial.X ^ (2 * j) := by
          apply Finset.sum_congr rfl; intro j _; rw [← pow_add]; congr 1; omega
        rw [hshift]; simp [show 2 * (2 * k + 6) = 4 * k + 12 by omega]; ring
      have he2 : ∑ j ∈ Finset.range (k + 1 + 3), (Polynomial.X : Polynomial ℤ) ^ (2 * j) =
          1 + Polynomial.X ^ (2 * k + 6) +
            Polynomial.X ^ 2 * ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (2 * j) := by
        rw [show k + 1 + 3 = (k + 2) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ', Finset.mul_sum]
        have hshift : ∑ j ∈ Finset.range (k + 2), (Polynomial.X : Polynomial ℤ) ^ (2 * (j + 1)) =
            ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ 2 * Polynomial.X ^ (2 * j) := by
          apply Finset.sum_congr rfl; intro j _; rw [← pow_add]; congr 1; omega
        rw [hshift]; simp [show 2 * (k + 3) = 2 * k + 6 by omega]; ring
      have hmid := hq2_even (k + 3)
      rw [show 2 * (k + 3) = 2 * k + 6 by omega] at hmid
      rw [polyQ, polyQ, he1, he2, show k + 1 + 2 = k + 3 by omega]
      calc qInt 2 *
            (1 + Polynomial.X ^ (4 * k + 12) +
              Polynomial.X ^ 2 * ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j) +
              Polynomial.X * (∑ i ∈ Finset.range (k + 3), Polynomial.X ^ (2 * i)) *
                (1 + Polynomial.X ^ (2 * k + 6) +
                  Polynomial.X ^ 2 * ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (2 * j)))
          = Polynomial.X ^ 2 * (qInt 2 *
              ((∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j)) +
                Polynomial.X * (∑ i ∈ Finset.range (k + 2), Polynomial.X ^ (2 * i)) *
                  (∑ j ∈ Finset.range (k + 3), Polynomial.X ^ (2 * j)))) +
            qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
            Polynomial.X * (qInt 2 * ∑ i ∈ Finset.range (k + 3), Polynomial.X ^ (2 * i)) *
              (1 + Polynomial.X ^ (2 * k + 6)) := by ring
        _ = _ := by rw [hmid]
    have hsplit1 : qInt (2 * k + 6) = qInt (k + 2) + Polynomial.X ^ (k + 2) * qInt (k + 4) := by
      have := qInt_add (k + 2) (k + 4); rwa [show (k + 2) + (k + 4) = 2 * k + 6 by omega] at this
    have hsplit2 : qInt (2 * k + 6) = qInt (k + 4) + Polynomial.X ^ (k + 4) * qInt (k + 2) := by
      have := qInt_add (k + 4) (k + 2); rwa [show (k + 4) + (k + 2) = 2 * k + 6 by omega] at this
    rw [hP1, hP2, hP3, hQstep, ← ih]
    calc (qInt 2 + Polynomial.X * qInt (k + 2) + Polynomial.X ^ 2 * piece1Poly k) +
          (Polynomial.X ^ 2 * (Polynomial.X ^ (k + 2) * qInt (k + 3) * qInt (k + 4)) +
            Polynomial.X ^ (k + 3) * qInt (k + 4) * (1 + Polynomial.X ^ (k + 4))) +
          (Polynomial.X ^ (4 * k + 12) * qInt 2 + Polynomial.X ^ (3 * k + 11) * qInt (k + 2) +
            Polynomial.X ^ 2 * piece3Poly k)
        = Polynomial.X ^ 2 * (piece1Poly k + Polynomial.X ^ (k + 2) * qInt (k + 3) * qInt (k + 4) +
            piece3Poly k) +
          qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
          Polynomial.X * (qInt (k + 2) + Polynomial.X ^ (k + 2) * qInt (k + 4)) +
          Polynomial.X ^ (2 * k + 7) * (qInt (k + 4) + Polynomial.X ^ (k + 4) * qInt (k + 2)) := by
            ring
      _ = Polynomial.X ^ 2 * (piece1Poly k + Polynomial.X ^ (k + 2) * qInt (k + 3) * qInt (k + 4) +
            piece3Poly k) +
          qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
          Polynomial.X * qInt (2 * k + 6) +
          Polynomial.X ^ (2 * k + 7) * qInt (2 * k + 6) := by rw [← hsplit1, ← hsplit2]
      _ = _ := by ring

/-- **Exact closed-form rank generating function of `invFamilyI m`**:
`F(Λ_{I_m}, q) = [2]_q * Q_m(q)`. -/
public theorem rankGenLowerB_invFamilyI (m : ℕ) :
    rankGenLowerB (invFamilyI m) = qInt 2 * polyQ m := by
  let L := lowerIntervalB (invFamilyI m)
  let P1 := L.filter fun u ↦ 0 < u⁻¹.entry ⟨m + 1, by omega⟩ ∧ 0 < u⁻¹.entry ⟨m + 3, by omega⟩
  let P2 := L.filter fun u ↦ u⁻¹.entry ⟨m + 1, by omega⟩ < 0 ∧ 0 < u⁻¹.entry ⟨m + 3, by omega⟩
  let P3 := L.filter fun u ↦ u⁻¹.entry ⟨m + 1, by omega⟩ < 0 ∧ u⁻¹.entry ⟨m + 3, by omega⟩ < 0
  have hpart : L = P1 ∪ P2 ∪ P3 := by
    ext u
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hchar := weakLEB_invFamilyI_iff.mp (mem_lowerIntervalB.mp hu)
      have hneA := u⁻¹.entry_ne_zero ⟨m + 1, by omega⟩
      have hneB := u⁻¹.entry_ne_zero ⟨m + 3, by omega⟩
      have hab := hchar.2.2.2.1
      by_cases hA : 0 < u⁻¹.entry ⟨m + 1, by omega⟩
      · exact Or.inl (Or.inl ⟨hu, hA, by omega⟩)
      · by_cases hB : 0 < u⁻¹.entry ⟨m + 3, by omega⟩
        · exact Or.inl (Or.inr ⟨hu, by omega, hB⟩)
        · exact Or.inr ⟨hu, by omega, by omega⟩
    · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := (Finset.mem_filter.mp h1).2.2; omega
    · have := (Finset.mem_filter.mp h1).2.2; omega
  -- Helper: any `u ∈ L` with `u⁻¹(m+3) > 0` equals `invFamilyElem m p q hpq (u⁻¹.isNeg a)`!
  have hu_eq_elem : ∀ u ∈ L, 0 < u⁻¹.entry ⟨m + 3, by omega⟩ →
      ∃ (p q : Fin (m + 4)) (hpq : p ≠ q),
        p = u⁻¹.absPerm ⟨m + 1, by omega⟩ ∧
        q = u⁻¹.absPerm ⟨m + 3, by omega⟩ ∧
        u = invFamilyElem m p q hpq (u⁻¹.isNeg ⟨m + 1, by omega⟩) := by
    intro u hu hBpos
    have hchar := weakLEB_invFamilyI_iff.mp (mem_lowerIntervalB.mp hu)
    let p := u⁻¹.absPerm ⟨m + 1, by omega⟩
    let q := u⁻¹.absPerm ⟨m + 3, by omega⟩
    have hpq : p ≠ q := u⁻¹.absPerm.injective.ne (by intro h; simp at h)
    refine ⟨p, q, hpq, rfl, rfl, ?_⟩
    suffices h : u⁻¹ = (invFamilyElem m p q hpq (u⁻¹.isNeg ⟨m + 1, by omega⟩))⁻¹ from inv_injective h
    let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
    have hSc : S.card = m + 2 := by
      have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
      rw [Finset.card_pair hpq, Fintype.card_fin] at h1
      change 2 + S.card = m + 4 at h1; omega
    let fS : Fin (m + 2) ≃o ↥S := S.orderIsoOfFin hSc
    -- `u⁻¹.absPerm` maps `{0..m, m+2}` strictly monotonically into `S` (both of size `m + 2`),
    -- so by uniqueness of order isomorphisms it agrees with `fS`!
    let idxS : Fin (m + 2) → Fin (m + 4) := fun k ↦
      if k.val ≤ m then ⟨k.val, by omega⟩ else ⟨m + 2, by omega⟩
    have hidx_ne : ∀ k : Fin (m + 2), (idxS k).val ≠ m + 1 ∧ (idxS k).val ≠ m + 3 := fun k ↦ by
      dsimp only [idxS]; split_ifs <;> dsimp <;> omega
    have hidx_memS : ∀ k : Fin (m + 2), u⁻¹.absPerm (idxS k) ∈ S := fun k ↦ by
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ (hidx_ne k).1 (congrArg Fin.val (u⁻¹.absPerm.injective h)),
             fun h ↦ (hidx_ne k).2 (congrArg Fin.val (u⁻¹.absPerm.injective h))⟩
    have hmono : StrictMono (fun k : Fin (m + 2) ↦ (⟨u⁻¹.absPerm (idxS k), hidx_memS k⟩ : ↥S)) := by
      intro k₁ k₂ hk
      have hidx_lt : idxS k₁ < idxS k₂ := by
        rw [Fin.lt_def]; dsimp only [idxS]; have : k₁.val < k₂.val := hk; split_ifs <;> dsimp <;> omega
      have hlt := hchar.2.1 (idxS k₁) (idxS k₂) hidx_lt (hidx_ne k₁).1 (hidx_ne k₁).2
        (hidx_ne k₂).1 (hidx_ne k₂).2
      have h1f := (PermB.entry_pos_iff u⁻¹ (idxS k₁)).mp (hchar.1 (idxS k₁) (hidx_ne k₁).1 (hidx_ne k₁).2)
      have h2f := (PermB.entry_pos_iff u⁻¹ (idxS k₂)).mp (hchar.1 (idxS k₂) (hidx_ne k₂).1 (hidx_ne k₂).2)
      simp only [PermB.entry, h1f, h2f, Bool.false_eq_true, ↓reduceIte] at hlt
      exact show (u⁻¹.absPerm (idxS k₁)).val < (u⁻¹.absPerm (idxS k₂)).val by omega
    have hfS_eq : ∀ k : Fin (m + 2), u⁻¹.absPerm (idxS k) = (fS k).1 := by
      let φ : Fin (m + 2) ↪o Fin (m + 2) :=
        OrderEmbedding.ofStrictMono (fun k ↦ fS.symm ⟨u⁻¹.absPerm (idxS k), hidx_memS k⟩)
          fun k₁ k₂ hk ↦ fS.symm.strictMono (hmono hk)
      have hφid : ∀ k : Fin (m + 2), φ k = k := by
        have hge : ∀ k : Fin (m + 2), k.val ≤ (φ k).val := by
          intro k
          induction k using Fin.induction with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hlt : (φ k.castSucc).val < (φ k.succ).val := φ.strictMono Fin.castSucc_lt_succ
            simp only [Fin.val_castSucc] at ih
            show k.val + 1 ≤ (φ k.succ).val; omega
        have hle : ∀ k : Fin (m + 2), (φ k).val ≤ k.val := by
          intro k
          induction k using Fin.reverseInduction with
          | last => have := (φ (Fin.last (m + 1))).isLt; show (φ (Fin.last (m + 1))).val ≤ m + 1; omega
          | cast k ih =>
            have hlt : (φ k.castSucc).val < (φ k.succ).val := φ.strictMono Fin.castSucc_lt_succ
            simp only [Fin.val_succ] at ih
            show (φ k.castSucc).val ≤ k.val; omega
        intro k; exact Fin.ext (le_antisymm (hle k) (hge k))
      intro k
      have hk := congrArg (fun z ↦ (fS z).1) (hφid k)
      simpa [φ] using hk
    apply PermB.ext
    · apply Equiv.ext; intro i
      simp only [invFamilyElem, inv_inv, Equiv.ofBijective_apply]
      by_cases h1 : i.val = m + 1
      · simp only [h1, ↓reduceDIte]; rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h1]
      · by_cases h3 : i.val = m + 3
        · simp only [h1, ↓reduceDIte]
          simp only [h3, ↓reduceDIte]
          rw [show i = ⟨m + 3, by omega⟩ from Fin.ext h3]
        · by_cases hle : i.val ≤ m
          · simp only [h1, h3, hle, ↓reduceDIte]
            have h := hfS_eq ⟨i.val, by omega⟩
            simp only [idxS, hle, ↓reduceIte, fS] at h
            exact h
          · simp only [h1, h3, hle, ↓reduceDIte]
            have h := hfS_eq ⟨m + 1, by omega⟩
            have hnot : ¬ ((⟨m + 1, by omega⟩ : Fin (m + 2)).val ≤ m) := by dsimp; omega
            simp only [idxS, hnot, ↓reduceIte, fS] at h
            have hieq : i = ⟨m + 2, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            rw [hieq]; exact h
    · funext i
      simp only [invFamilyElem, inv_inv]
      by_cases h1 : i.val = m + 1
      · simp only [h1, ↓reduceIte]; rw [show i = ⟨m + 1, by omega⟩ from Fin.ext h1]
      · simp only [h1, ↓reduceIte]
        by_cases h3 : i.val = m + 3
        · rw [show i = ⟨m + 3, by omega⟩ from Fin.ext h3]
          exact (PermB.entry_pos_iff u⁻¹ _).mp hBpos
        · exact (PermB.entry_pos_iff u⁻¹ i).mp (hchar.1 i h1 h3)
  -- Piece 1 sum = `piece1Poly m`
  have hS1 : ∑ u ∈ P1, Polynomial.X ^ lengthB u = piece1Poly m := by
    rw [piece1Poly]
    have hP1_expand : ∑ r ∈ Finset.range (m + 2), Polynomial.X ^ r * qInt (r + 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter
          (fun p ↦ p.1 < p.2 ∧ p.1.val ≤ m + 1),
          Polynomial.X ^ ((m + 1 - p.1.val) + (m + 3 - p.2.val)) := by
      have hbi : ((Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter
          fun p ↦ p.1 < p.2 ∧ p.1.val ≤ m + 1) =
          (Finset.range (m + 2)).biUnion fun r ↦
            (Finset.range (r + 2)).image fun s ↦
              ((⟨m + 1 - r, by omega⟩ : Fin (m + 4)), (⟨m + 3 - s, by omega⟩ : Fin (m + 4))) := by
        ext ⟨p, q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨hpq, hp⟩
          have hltv : p.val < q.val := hpq
          have hqlt := q.isLt
          refine ⟨m + 1 - p.val, by omega, m + 3 - q.val, by omega, by omega, by omega⟩
        · rintro ⟨r, hr, s, hs, hp, hq⟩
          exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
      rw [hbi, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [Finset.sum_image, qInt, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro s hs
          have hs' := Finset.mem_range.mp hs
          rw [← pow_add]; congr 1; dsimp; omega
        · intro s₁ hs₁ s₂ hs₂ hEq
          have hs1 := Finset.mem_range.mp hs₁; have hs2 := Finset.mem_range.mp hs₂
          have h2 := congrArg Fin.val (Prod.mk.inj hEq).2; dsimp at h2; omega
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        have h1' := Finset.mem_range.mp hr₁; have h2' := Finset.mem_range.mp hr₂
        have hfst := congrArg Fin.val (Prod.mk.inj hEq).1; dsimp at hfst; omega
    rw [hP1_expand]
    symm
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter
      fun p ↦ p.1 < p.2 ∧ p.1.val ≤ m + 1)]
    refine Finset.sum_bij (fun t _ ↦ invFamilyElem m t.1.1 t.1.2
        (ne_of_lt (Finset.mem_filter.mp t.2).2.1) false) ?_ ?_ ?_ ?_
    · intro ⟨⟨p, q⟩, ht⟩ _
      rcases (Finset.mem_filter.mp ht).2 with ⟨hpq, hp⟩
      dsimp only at hpq hp
      let u := invFamilyElem m p q (ne_of_lt hpq) false
      have hu_pos : ∀ i : Fin (m + 4), u⁻¹.isNeg i = false := fun i ↦ by simp [u, invFamilyElem]
      have hu_a : u⁻¹.entry ⟨m + 1, by omega⟩ = (p.val + 1 : ℤ) := by simp [u, invFamilyElem, PermB.entry]
      have hu_b : u⁻¹.entry ⟨m + 3, by omega⟩ = (q.val + 1 : ℤ) := by simp [u, invFamilyElem, PermB.entry]
      have hS_max : p < u⁻¹.absPerm ⟨m + 2, by omega⟩ := by
        let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
        have hSc : S.card = m + 2 := by
          have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
          rw [Finset.card_pair (ne_of_lt hpq), Fintype.card_fin] at h1
          change 2 + S.card = m + 4 at h1; omega
        have hex : ∃ z ∈ S, p < z := by
          by_cases hq : q.val = m + 3
          · refine ⟨⟨m + 2, by omega⟩, ?_, by rw [Fin.lt_def]; dsimp; omega⟩
            simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                   fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
          · refine ⟨⟨m + 3, by omega⟩, ?_, by rw [Fin.lt_def]; dsimp; omega⟩
            simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                   fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        rcases hex with ⟨z, hz, hpz⟩
        have hle : z ≤ (S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1 := by
          have hkle : (S.orderIsoOfFin hSc).symm ⟨z, hz⟩ ≤ ⟨m + 1, by omega⟩ := by
            rw [Fin.le_def]; have := ((S.orderIsoOfFin hSc).symm ⟨z, hz⟩).isLt; dsimp; omega
          have hmon : (S.orderIsoOfFin hSc ((S.orderIsoOfFin hSc).symm ⟨z, hz⟩)).1 ≤
              (S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1 := (S.orderIsoOfFin hSc).monotone hkle
          simpa using hmon
        have hc_eq : u⁻¹.absPerm ⟨m + 2, by omega⟩ = (S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1 := by
          simp [u, invFamilyElem, S]
        rw [hc_eq]; exact lt_of_lt_of_le hpz hle
      refine Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr (weakLEB_invFamilyI_iff.mpr ?_), ?_, ?_⟩
      · refine ⟨fun i _ _ ↦ (PermB.entry_pos_iff u⁻¹ i).mpr (hu_pos i), ?_, ?_, ?_, ?_⟩
        · intro i j hij hi1 hi3 hj1 hj3
          have hltv : i.val < j.val := hij
          have hile : i.val ≤ m := by have := j.isLt; omega
          let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
          have hSc : S.card = m + 2 := by
            have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
            rw [Finset.card_pair (ne_of_lt hpq), Fintype.card_fin] at h1
            change 2 + S.card = m + 4 at h1; omega
          have hi_e : u⁻¹.entry i = ((S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val + 1 : ℤ) := by
            simp [u, invFamilyElem, PermB.entry, hi1, hi3, hile, S]
          change u⁻¹.entry i < u⁻¹.entry j
          rw [hi_e]
          by_cases hjle : j.val ≤ m
          · have hj_e : u⁻¹.entry j = ((S.orderIsoOfFin hSc ⟨j.val, by omega⟩).1.val + 1 : ℤ) := by
              simp [u, invFamilyElem, PermB.entry, hj1, hj3, hjle, S]
            rw [hj_e]
            have : (S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val <
                (S.orderIsoOfFin hSc ⟨j.val, by omega⟩).1.val :=
              (S.orderIsoOfFin hSc).strictMono (by rw [Fin.lt_def]; exact hltv)
            omega
          · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            have hj_e : u⁻¹.entry j = ((S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1.val + 1 : ℤ) := by
              rw [hjeq]; simp [u, invFamilyElem, PermB.entry, S]
            rw [hj_e]
            have : (S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val <
                (S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1.val :=
              (S.orderIsoOfFin hSc).strictMono (by rw [Fin.lt_def]; dsimp; omega)
            omega
        · change u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 2, by omega⟩
          rw [hu_a]
          have hc_e : u⁻¹.entry ⟨m + 2, by omega⟩ = ((u⁻¹.absPerm ⟨m + 2, by omega⟩).val + 1 : ℤ) := by
            simp only [PermB.entry, hu_pos, Bool.false_eq_true, ↓reduceIte]
          rw [hc_e]; have : p.val < (u⁻¹.absPerm ⟨m + 2, by omega⟩).val := hS_max; omega
        · change u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 3, by omega⟩
          rw [hu_a, hu_b]; have : p.val < q.val := hpq; omega
        · change 0 < u⁻¹.entry ⟨m + 2, by omega⟩ + u⁻¹.entry ⟨m + 3, by omega⟩
          have h1 := (PermB.entry_pos_iff u⁻¹ ⟨m + 2, by omega⟩).mpr (hu_pos _)
          have h2 := (PermB.entry_pos_iff u⁻¹ ⟨m + 3, by omega⟩).mpr (hu_pos _)
          omega
      · rw [hu_a]; omega
      · rw [hu_b]; omega
    · intro ⟨⟨p₁, q₁⟩, h1⟩ _ ⟨⟨p₂, q₂⟩, h2⟩ _ hEq
      have hinv := congrArg Inv.inv hEq
      have hp : p₁ = p₂ := by
        have := congrArg (fun w : PermB (m + 4) ↦ w.absPerm ⟨m + 1, by omega⟩) hinv
        simpa [invFamilyElem] using this
      have hq : q₁ = q₂ := by
        have := congrArg (fun w : PermB (m + 4) ↦ w.absPerm ⟨m + 3, by omega⟩) hinv
        simpa [invFamilyElem] using this
      exact Subtype.ext (Prod.ext hp hq)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huL, hApos, hBpos⟩
      rcases hu_eq_elem u huL hBpos with ⟨p, q, hpq, hp_eq, hq_eq, hu_eq⟩
      have hchar := weakLEB_invFamilyI_iff.mp (mem_lowerIntervalB.mp huL)
      have hAf : u⁻¹.isNeg ⟨m + 1, by omega⟩ = false := (PermB.entry_pos_iff u⁻¹ _).mp hApos
      have hBf : u⁻¹.isNeg ⟨m + 3, by omega⟩ = false := (PermB.entry_pos_iff u⁻¹ _).mp hBpos
      have hpq_lt : p < q := by
        have hab := hchar.2.2.2.1
        simp only [PermB.entry, hAf, hBf, Bool.false_eq_true, ↓reduceIte] at hab
        rw [hp_eq, hq_eq, Fin.lt_def]; omega
      have hp_le : p.val ≤ m + 1 := by
        by_contra hgt
        have hpv : p.val = m + 2 := by have : p.val < q.val := hpq_lt; have := q.isLt; omega
        have hqv : q.val = m + 3 := by have : p.val < q.val := hpq_lt; have := q.isLt; omega
        have hne_c1 : u⁻¹.absPerm ⟨m + 2, by omega⟩ ≠ p := by
          rw [hp_eq]; exact u⁻¹.absPerm.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hne_c2 : u⁻¹.absPerm ⟨m + 2, by omega⟩ ≠ q := by
          rw [hq_eq]; exact u⁻¹.absPerm.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hcf : u⁻¹.isNeg ⟨m + 2, by omega⟩ = false :=
          (PermB.entry_pos_iff u⁻¹ _).mp (hchar.1 ⟨m + 2, by omega⟩ (by simp) (by simp))
        have hac := hchar.2.2.1
        simp only [PermB.entry, hAf, hcf, Bool.false_eq_true, ↓reduceIte] at hac
        have hcv : (u⁻¹.absPerm ⟨m + 2, by omega⟩).val < m + 4 := (u⁻¹.absPerm ⟨m + 2, by omega⟩).isLt
        have h1 : (u⁻¹.absPerm ⟨m + 2, by omega⟩).val ≠ m + 2 := fun h ↦ hne_c1 (Fin.ext (by omega))
        have h2 : (u⁻¹.absPerm ⟨m + 2, by omega⟩).val ≠ m + 3 := fun h ↦ hne_c2 (Fin.ext (by omega))
        rw [← hp_eq] at hac; omega
      have hmem : (p, q) ∈ (Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter
          fun r ↦ r.1 < r.2 ∧ r.1.val ≤ m + 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq_lt, hp_le⟩
      exact ⟨⟨(p, q), hmem⟩, Finset.mem_attach _ _, by rw [hAf] at hu_eq; exact hu_eq.symm⟩
    · intro ⟨⟨p, q⟩, ht⟩ _
      rcases (Finset.mem_filter.mp ht).2 with ⟨hpq, hp⟩
      dsimp only at hpq hp
      rw [lengthB_invFamilyElem_piece1 hpq hp]
  -- Piece 3 sum = `piece3Poly m` via the involution `u ↦ invFamilyI m * u` sending `P1 ≃ P3`!
  have hS3 : ∑ u ∈ P3, Polynomial.X ^ lengthB u = piece3Poly m := by
    have hP3_bij : ∑ u ∈ P3, (Polynomial.X : Polynomial ℤ) ^ lengthB u =
        ∑ u ∈ P1, (Polynomial.X : Polynomial ℤ) ^ (4 * m + 9 - lengthB u) := by
      symm
      refine Finset.sum_bij (fun u _ ↦ invFamilyI m * u) ?_ ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huL, hApos, hBpos⟩
        have hle : u ≤ᴮ invFamilyI m := mem_lowerIntervalB.mp huL
        have hwle : invFamilyI m * u ≤ᴮ invFamilyI m := by
          have := inv_mul_weakLEB_inv hle; rwa [invFamilyI_inv] at this
        have hinv_e : ∀ i : Fin (m + 4),
            (invFamilyI m * u)⁻¹.entry ⟨m + 1, by omega⟩ = -u⁻¹.entry ⟨m + 3, by omega⟩ ∧
            (invFamilyI m * u)⁻¹.entry ⟨m + 3, by omega⟩ = -u⁻¹.entry ⟨m + 1, by omega⟩ := by
          intro _
          have ha : (invFamilyI m * u)⁻¹ = u⁻¹ * invFamilyI m := by
            rw [mul_inv_rev, invFamilyI_inv]
          rw [ha]
          have h1 : (u⁻¹ * invFamilyI m).absPerm ⟨m + 1, by omega⟩ = u⁻¹.absPerm ⟨m + 3, by omega⟩ := by
            simp [invFamilyI, Perm.mul_apply]
          have h2 : (u⁻¹ * invFamilyI m).absPerm ⟨m + 3, by omega⟩ = u⁻¹.absPerm ⟨m + 1, by omega⟩ := by
            simp [invFamilyI, Perm.mul_apply]
          have h1n : (u⁻¹ * invFamilyI m).isNeg ⟨m + 1, by omega⟩ = !u⁻¹.isNeg ⟨m + 3, by omega⟩ := by
            simp [invFamilyI]
          have h2n : (u⁻¹ * invFamilyI m).isNeg ⟨m + 3, by omega⟩ = !u⁻¹.isNeg ⟨m + 1, by omega⟩ := by
            simp [invFamilyI]
          constructor
          · unfold PermB.entry; rw [h1, h1n]; cases u⁻¹.isNeg ⟨m + 3, by omega⟩ <;> simp
          · unfold PermB.entry; rw [h2, h2n]; cases u⁻¹.isNeg ⟨m + 1, by omega⟩ <;> simp
        have he := hinv_e ⟨0, by omega⟩
        exact Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr hwle, by omega, by omega⟩
      · intro u₁ _ u₂ _ hEq; exact mul_left_cancel hEq
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvL, hAneg, hBneg⟩
        have hle : v ≤ᴮ invFamilyI m := mem_lowerIntervalB.mp hvL
        have hwle : invFamilyI m * v ≤ᴮ invFamilyI m := by
          have := inv_mul_weakLEB_inv hle; rwa [invFamilyI_inv] at this
        have ha : (invFamilyI m * v)⁻¹ = v⁻¹ * invFamilyI m := by
          rw [mul_inv_rev, invFamilyI_inv]
        have heA : (invFamilyI m * v)⁻¹.entry ⟨m + 1, by omega⟩ = -v⁻¹.entry ⟨m + 3, by omega⟩ := by
          rw [ha]; unfold PermB.entry
          have h1 : (v⁻¹ * invFamilyI m).absPerm ⟨m + 1, by omega⟩ = v⁻¹.absPerm ⟨m + 3, by omega⟩ := by
            simp [invFamilyI, Perm.mul_apply]
          have h1n : (v⁻¹ * invFamilyI m).isNeg ⟨m + 1, by omega⟩ = !v⁻¹.isNeg ⟨m + 3, by omega⟩ := by
            simp [invFamilyI]
          rw [h1, h1n]; cases v⁻¹.isNeg ⟨m + 3, by omega⟩ <;> simp
        have heB : (invFamilyI m * v)⁻¹.entry ⟨m + 3, by omega⟩ = -v⁻¹.entry ⟨m + 1, by omega⟩ := by
          rw [ha]; unfold PermB.entry
          have h2 : (v⁻¹ * invFamilyI m).absPerm ⟨m + 3, by omega⟩ = v⁻¹.absPerm ⟨m + 1, by omega⟩ := by
            simp [invFamilyI, Perm.mul_apply]
          have h2n : (v⁻¹ * invFamilyI m).isNeg ⟨m + 3, by omega⟩ = !v⁻¹.isNeg ⟨m + 1, by omega⟩ := by
            simp [invFamilyI]
          rw [h2, h2n]; cases v⁻¹.isNeg ⟨m + 1, by omega⟩ <;> simp
        refine ⟨invFamilyI m * v, Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr hwle, by omega, by omega⟩, ?_⟩
        rw [← mul_assoc]
        nth_rw 2 [← invFamilyI_inv m]
        rw [mul_inv_cancel, one_mul]
      · intro u hu
        have hle := mem_lowerIntervalB.mp (Finset.mem_filter.mp hu).1
        have hlen := lengthB_inv_mul_of_weakLEB hle
        rw [invFamilyI_inv, lengthB_invFamilyI] at hlen
        rw [hlen]
    rw [hP3_bij]
    -- Reverse `hS1`: `∑_{u ∈ P1} X^{4m+9 - lengthB u} = piece3Poly m` by comparing coefficients!
    have hP1_le : ∀ u ∈ P1, lengthB u ≤ 4 * m + 9 := fun u hu ↦ by
      rw [← lengthB_invFamilyI m]
      exact lengthB_mono (mem_lowerIntervalB.mp (Finset.mem_filter.mp hu).1)
    have hcoeff_eq : ∀ k : ℕ,
        (∑ u ∈ P1, (Polynomial.X : Polynomial ℤ) ^ (4 * m + 9 - lengthB u)).coeff k =
          (piece3Poly m).coeff k := by
      intro k
      by_cases hk : k ≤ 4 * m + 9
      · have hL : (∑ u ∈ P1, (Polynomial.X : Polynomial ℤ) ^ (4 * m + 9 - lengthB u)).coeff k =
            (∑ u ∈ P1, (Polynomial.X : Polynomial ℤ) ^ lengthB u).coeff (4 * m + 9 - k) := by
          simp only [finsetSum_coeff, coeff_X_pow]
          apply Finset.sum_congr rfl
          intro u hu
          have hu_le := hP1_le u hu
          have hiff : k = 4 * m + 9 - lengthB u ↔ 4 * m + 9 - k = lengthB u := by omega
          simp [hiff]
        have hR : (piece3Poly m).coeff k = (piece1Poly m).coeff (4 * m + 9 - k) := by
          rw [piece3Poly, piece1Poly]
          simp only [qInt, Finset.mul_sum, finsetSum_coeff, coeff_X_pow]
          apply Finset.sum_congr rfl; intro r hr
          have hr' := Finset.mem_range.mp hr
          apply Finset.sum_congr rfl; intro s hs
          have hs' := Finset.mem_range.mp hs
          rw [← pow_add, coeff_X_pow]
          have hiff : k = 4 * m + 9 - (r + s) ↔ 4 * m + 9 - k = r + s := by omega
          simp [hiff]
        rw [hL, hR, hS1]
      · have hL : (∑ u ∈ P1, (Polynomial.X : Polynomial ℤ) ^ (4 * m + 9 - lengthB u)).coeff k = 0 := by
          simp only [finsetSum_coeff, coeff_X_pow]
          apply Finset.sum_eq_zero; intro u _
          have : k ≠ 4 * m + 9 - lengthB u := by omega
          simp [this]
        have hR : (piece3Poly m).coeff k = 0 := by
          rw [piece3Poly]; simp only [finsetSum_coeff, coeff_X_pow]
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro s _
          have : k ≠ 4 * m + 9 - (r + s) := by omega
          simp [this]
        rw [hL, hR]
    ext k; exact hcoeff_eq k
  -- Piece 2 sum = `q^{m+2} * [m+3]_q * [m+4]_q`
  have hS2 : ∑ u ∈ P2, Polynomial.X ^ lengthB u =
      Polynomial.X ^ (m + 2) * qInt (m + 3) * qInt (m + 4) := by
    have hP2_expand : Polynomial.X ^ (m + 2) * qInt (m + 3) * qInt (m + 4) =
        ∑ r ∈ (Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter (fun r ↦ r.1 ≠ r.2),
          Polynomial.X ^ ((m + 2) + (if r.2.val < r.1.val then r.1.val - 1 else r.1.val) +
            (m + 3 - r.2.val)) := by
      rw [mul_assoc, qInt, qInt, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product' (s := Finset.range (m + 3)) (t := Finset.range (m + 4))]
      refine Finset.sum_bij (fun a ha ↦
          let qv := m + 3 - a.2
          let pv := if a.1 < qv then a.1 else a.1 + 1
          ((⟨pv, by have := Finset.mem_range.mp (Finset.mem_product.mp ha).1; dsimp [pv]; split_ifs <;> omega⟩ : Fin (m + 4)),
           (⟨qv, by omega⟩ : Fin (m + 4)))) ?_ ?_ ?_ ?_
      · intro ⟨a1, a2⟩ ha
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp ha).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hEq
        have hv := congrArg Fin.val hEq; dsimp at hv
        split_ifs at hv <;> omega
      · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hEq
        have ha1 := Finset.mem_range.mp (Finset.mem_product.mp ha).1
        have ha2 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
        have hb1 := Finset.mem_range.mp (Finset.mem_product.mp hb).1
        have hb2 := Finset.mem_range.mp (Finset.mem_product.mp hb).2
        have hfst := congrArg Fin.val (Prod.mk.inj hEq).1
        have hsnd := congrArg Fin.val (Prod.mk.inj hEq).2
        dsimp at hfst hsnd
        have h2 : a2 = b2 := by omega
        subst h2
        split_ifs at hfst <;> exact Prod.ext (by omega) rfl
      · intro ⟨p, q⟩ hpq
        have hne : p.val ≠ q.val := fun h ↦ (Finset.mem_filter.mp hpq).2 (Fin.ext h)
        let a1 := if q.val < p.val then p.val - 1 else p.val
        let a2 := m + 3 - q.val
        have ha1 : a1 ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by
          dsimp [a1]; have := p.isLt; split_ifs <;> omega)
        have ha2 : a2 ∈ Finset.range (m + 4) := Finset.mem_range.mpr (by dsimp [a2]; omega)
        refine ⟨(a1, a2), Finset.mem_product.mpr ⟨ha1, ha2⟩, ?_⟩
        have hqv : m + 3 - a2 = q.val := by dsimp [a2]; have := q.isLt; omega
        refine Prod.ext (Fin.ext ?_) (Fin.ext hqv)
        dsimp [a1]
        rw [hqv]
        split_ifs <;> omega
      · intro ⟨a1, a2⟩ ha
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp ha).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
        rw [← pow_add, ← pow_add]
        congr 1; dsimp; split_ifs <;> omega
    rw [hP2_expand]
    symm
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter
      fun r ↦ r.1 ≠ r.2)]
    refine Finset.sum_bij (fun t _ ↦ invFamilyElem m t.1.1 t.1.2
        (Finset.mem_filter.mp t.2).2 true) ?_ ?_ ?_ ?_
    · intro ⟨⟨p, q⟩, ht⟩ _
      have hpq : p ≠ q := (Finset.mem_filter.mp ht).2
      let u := invFamilyElem m p q hpq true
      have hu_a : u⁻¹.entry ⟨m + 1, by omega⟩ = -(p.val + 1 : ℤ) := by
        simp [u, invFamilyElem, PermB.entry]
      have hu_b : u⁻¹.entry ⟨m + 3, by omega⟩ = (q.val + 1 : ℤ) := by
        simp [u, invFamilyElem, PermB.entry]
      have hu_pos : ∀ i : Fin (m + 4), i.val ≠ m + 1 → 0 < u⁻¹.entry i := fun i hi ↦ by
        have hf : u⁻¹.isNeg i = false := by simp [u, invFamilyElem, hi]
        exact (PermB.entry_pos_iff u⁻¹ i).mpr hf
      refine Finset.mem_filter.mpr ⟨mem_lowerIntervalB.mpr (weakLEB_invFamilyI_iff.mpr ?_), ?_, ?_⟩
      · refine ⟨fun i hi1 _ ↦ hu_pos i hi1, ?_, ?_, ?_, ?_⟩
        · intro i j hij hi1 hi3 hj1 hj3
          have hltv : i.val < j.val := hij
          have hile : i.val ≤ m := by have := j.isLt; omega
          let S : Finset (Fin (m + 4)) := ({p, q} : Finset (Fin (m + 4)))ᶜ
          have hSc : S.card = m + 2 := by
            have h1 := Finset.card_add_card_compl ({p, q} : Finset (Fin (m + 4)))
            rw [Finset.card_pair hpq, Fintype.card_fin] at h1
            change 2 + S.card = m + 4 at h1; omega
          have hi_e : u⁻¹.entry i = ((S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val + 1 : ℤ) := by
            simp [u, invFamilyElem, PermB.entry, hi1, hi3, hile, S]
          change u⁻¹.entry i < u⁻¹.entry j
          rw [hi_e]
          by_cases hjle : j.val ≤ m
          · have hj_e : u⁻¹.entry j = ((S.orderIsoOfFin hSc ⟨j.val, by omega⟩).1.val + 1 : ℤ) := by
              simp [u, invFamilyElem, PermB.entry, hj1, hj3, hjle, S]
            rw [hj_e]
            have : (S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val <
                (S.orderIsoOfFin hSc ⟨j.val, by omega⟩).1.val :=
              (S.orderIsoOfFin hSc).strictMono (by rw [Fin.lt_def]; exact hltv)
            omega
          · have hjeq : j = ⟨m + 2, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            have hj_e : u⁻¹.entry j = ((S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1.val + 1 : ℤ) := by
              rw [hjeq]; simp [u, invFamilyElem, PermB.entry, S]
            rw [hj_e]
            have : (S.orderIsoOfFin hSc ⟨i.val, by omega⟩).1.val <
                (S.orderIsoOfFin hSc ⟨m + 1, by omega⟩).1.val :=
              (S.orderIsoOfFin hSc).strictMono (by rw [Fin.lt_def]; dsimp; omega)
            omega
        · change u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 2, by omega⟩
          have hc := hu_pos ⟨m + 2, by omega⟩ (by simp); rw [hu_a]; omega
        · change u⁻¹.entry ⟨m + 1, by omega⟩ < u⁻¹.entry ⟨m + 3, by omega⟩
          rw [hu_a, hu_b]; omega
        · change 0 < u⁻¹.entry ⟨m + 2, by omega⟩ + u⁻¹.entry ⟨m + 3, by omega⟩
          have hc := hu_pos ⟨m + 2, by omega⟩ (by simp); rw [hu_b]; omega
      · rw [hu_a]; omega
      · rw [hu_b]; omega
    · intro ⟨⟨p₁, q₁⟩, _⟩ _ ⟨⟨p₂, q₂⟩, _⟩ _ hEq
      have hinv := congrArg Inv.inv hEq
      have hp : p₁ = p₂ := by
        have := congrArg (fun w : PermB (m + 4) ↦ w.absPerm ⟨m + 1, by omega⟩) hinv
        simpa [invFamilyElem] using this
      have hq : q₁ = q₂ := by
        have := congrArg (fun w : PermB (m + 4) ↦ w.absPerm ⟨m + 3, by omega⟩) hinv
        simpa [invFamilyElem] using this
      exact Subtype.ext (Prod.ext hp hq)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huL, hAneg, hBpos⟩
      rcases hu_eq_elem u huL hBpos with ⟨p, q, hpq, _, _, hu_eq⟩
      have hAt : u⁻¹.isNeg ⟨m + 1, by omega⟩ = true := (PermB.entry_lt_zero_iff u⁻¹ _).mp hAneg
      have hmem : (p, q) ∈ (Finset.univ : Finset (Fin (m + 4) × Fin (m + 4))).filter fun r ↦ r.1 ≠ r.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
      exact ⟨⟨(p, q), hmem⟩, Finset.mem_attach _ _, by rw [hAt] at hu_eq; exact hu_eq.symm⟩
    · intro ⟨⟨p, q⟩, ht⟩ _
      rw [lengthB_invFamilyElem_piece2 (Finset.mem_filter.mp ht).2]
  rw [rankGenLowerB, show lowerIntervalB (invFamilyI m) = L from rfl, hpart,
    Finset.sum_union hd123, Finset.sum_union hd12, hS1, hS2, hS3, three_pieces_eq_qInt_two_mul_polyQ]

/-- `F(Λ_{I_m}, -1) = 0` for every `m : ℕ` — completely evading the naive `P(-1) ≥ 0` obstruction! -/
public theorem eval_neg_one_rankGenLowerB_invFamilyI (m : ℕ) :
    (rankGenLowerB (invFamilyI m)).eval (-1) = 0 := by
  rw [rankGenLowerB_invFamilyI, Polynomial.eval_mul]
  have h2 : (qInt 2).eval (-1) = 0 := by
    simp [qInt, Finset.sum_range_succ]
  rw [h2, zero_mul]

/-- **Non-cyclotomicity of `I_m` for EVERY `m : ℕ`** via the universal `Φ₂`-quotient obstruction! -/
public theorem not_isCyclotomicProduct_invFamilyI (m : ℕ) :
    ¬ IsCyclotomicProduct (rankGenLowerB (invFamilyI m)) := by
  rw [rankGenLowerB_invFamilyI]
  intro h
  have hnn := eval_neg_one_nonneg_of_isCyclotomicProduct_qInt_two_mul h
  rw [eval_neg_one_polyQ] at hnn
  have hpos : (0 : ℤ) < ((m ^ 2 + 3 * m + 1 : ℕ) : ℤ) := by positivity
  omega

/-- Exact centered staircase decomposition proving `IsRankSymmetricUnimodalB (invFamilyI m)`
for EVERY `m : ℕ`! -/
public theorem isRankSymmetricUnimodalB_invFamilyI (m : ℕ) :
    IsRankSymmetricUnimodalB (invFamilyI m) := by
  -- Express `qInt 2 * polyQ m = [4m+10]_q + ∑_{k=0}^{m+1} X^{2k+1} * [4m+8-4k]_q`
  let L : ℕ → Polynomial ℤ := fun m ↦
    qInt (4 * m + 10) + ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ (2 * k + 1) * qInt (4 * m + 8 - 4 * k)
  have hEq : ∀ r : ℕ, qInt 2 * polyQ r = L r := by
    intro r
    have hq2_even : ∀ k : ℕ,
        qInt 2 * (∑ j ∈ Finset.range k, Polynomial.X ^ (2 * j)) = qInt (2 * k) := by
      intro k
      induction k with
      | zero => simp [qInt]
      | succ s ih =>
        rw [Finset.sum_range_succ, mul_add, ih, show 2 * (s + 1) = 2 * s + 2 by omega, qInt_add]
        ring
    induction r with
    | zero =>
      simp only [L, polyQ, qInt, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    | succ k ih =>
      have hLstep : L (k + 1) =
          Polynomial.X ^ 2 * L k + qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
            Polynomial.X * qInt (4 * k + 12) := by
        dsimp only [L]
        rw [Finset.sum_range_succ', mul_add (Polynomial.X ^ 2), Finset.mul_sum]
        have hshift : ∑ x ∈ Finset.range (k + 2),
            (Polynomial.X : Polynomial ℤ) ^ (2 * (x + 1) + 1) * qInt (4 * (k + 1) + 8 - 4 * (x + 1)) =
            ∑ x ∈ Finset.range (k + 2),
              Polynomial.X ^ 2 * (Polynomial.X ^ (2 * x + 1) * qInt (4 * k + 8 - 4 * x)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show 4 * (k + 1) + 8 - 4 * (x + 1) = 4 * k + 8 - 4 * x by omega,
            show 2 * (x + 1) + 1 = 2 + (2 * x + 1) by omega, pow_add, mul_assoc]
        rw [hshift]
        have hqstep : qInt (4 * (k + 1) + 10) =
            qInt 2 + Polynomial.X ^ 2 * qInt (4 * k + 10) + Polynomial.X ^ (4 * k + 12) * qInt 2 := by
          have h1 := qInt_add 2 (4 * k + 10)
          have h2 := qInt_add (4 * k + 12) 2
          rw [show 2 + (4 * k + 10) = 4 * k + 12 by omega] at h1
          rw [show (4 * k + 12) + 2 = 4 * (k + 1) + 10 by omega] at h2
          rw [h2, h1]
        rw [hqstep, show 4 * (k + 1) + 8 - 4 * 0 = 4 * k + 12 by omega]
        simp only [mul_zero, zero_add, pow_one]
        ring
      -- Reuse the same `Q`-recurrence from `three_pieces_eq_qInt_two_mul_polyQ`
      have hQstep : qInt 2 * polyQ (k + 1) =
          Polynomial.X ^ 2 * (qInt 2 * polyQ k) +
            qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
            Polynomial.X * qInt (4 * k + 12) := by
        have he1 : ∑ j ∈ Finset.range (2 * (k + 1) + 5), (Polynomial.X : Polynomial ℤ) ^ (2 * j) =
            1 + Polynomial.X ^ (4 * k + 12) +
              Polynomial.X ^ 2 * ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j) := by
          rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ', Finset.mul_sum]
          have hshift : ∑ j ∈ Finset.range (2 * k + 5), (Polynomial.X : Polynomial ℤ) ^ (2 * (j + 1)) =
              ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ 2 * Polynomial.X ^ (2 * j) := by
            apply Finset.sum_congr rfl; intro j _; rw [← pow_add]; congr 1; omega
          rw [hshift]; simp [show 2 * (2 * k + 6) = 4 * k + 12 by omega]; ring
        have he2 : ∑ j ∈ Finset.range (k + 1 + 3), (Polynomial.X : Polynomial ℤ) ^ (2 * j) =
            1 + Polynomial.X ^ (2 * k + 6) +
              Polynomial.X ^ 2 * ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (2 * j) := by
          rw [show k + 1 + 3 = (k + 2) + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ', Finset.mul_sum]
          have hshift : ∑ j ∈ Finset.range (k + 2), (Polynomial.X : Polynomial ℤ) ^ (2 * (j + 1)) =
              ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ 2 * Polynomial.X ^ (2 * j) := by
            apply Finset.sum_congr rfl; intro j _; rw [← pow_add]; congr 1; omega
          rw [hshift]; simp [show 2 * (k + 3) = 2 * k + 6 by omega]; ring
        have hmid := hq2_even (k + 3)
        rw [show 2 * (k + 3) = 2 * k + 6 by omega] at hmid
        have h4k : qInt (4 * k + 12) = qInt (2 * k + 6) * (1 + Polynomial.X ^ (2 * k + 6)) := by
          have := qInt_two_mul (2 * k + 6); rwa [show 2 * (2 * k + 6) = 4 * k + 12 by omega] at this
        rw [polyQ, polyQ, he1, he2, show k + 1 + 2 = k + 3 by omega, h4k]
        calc qInt 2 *
              (1 + Polynomial.X ^ (4 * k + 12) +
                Polynomial.X ^ 2 * ∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j) +
                Polynomial.X * (∑ i ∈ Finset.range (k + 3), Polynomial.X ^ (2 * i)) *
                  (1 + Polynomial.X ^ (2 * k + 6) +
                    Polynomial.X ^ 2 * ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (2 * j)))
            = Polynomial.X ^ 2 * (qInt 2 *
                ((∑ j ∈ Finset.range (2 * k + 5), Polynomial.X ^ (2 * j)) +
                  Polynomial.X * (∑ i ∈ Finset.range (k + 2), Polynomial.X ^ (2 * i)) *
                    (∑ j ∈ Finset.range (k + 3), Polynomial.X ^ (2 * j)))) +
              qInt 2 * (1 + Polynomial.X ^ (4 * k + 12)) +
              Polynomial.X * (qInt 2 * ∑ i ∈ Finset.range (k + 3), Polynomial.X ^ (2 * i)) *
                (1 + Polynomial.X ^ (2 * k + 6)) := by ring
          _ = _ := by rw [hmid]; ring
      rw [hQstep, ih, ← hLstep]
  -- Every summand `X^s * qInt (d + 1 - 2 * s)` is `CenteredSymUni d`!
  have hshift_qInt : ∀ (s t : ℕ), CenteredSymUni (2 * s + t) (Polynomial.X ^ s * qInt (t + 1)) := by
    intro s t
    have hbase : CenteredSymUni t (qInt (t + 1)) :=
      { support := fun i hi ↦ by
          rw [qInt, finsetSum_coeff]; apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj; rw [coeff_X_pow]; simp [show i ≠ j by omega]
        nonneg := fun i ↦ by
          rw [qInt, finsetSum_coeff]; apply Finset.sum_nonneg; intro j _
          rw [coeff_X_pow]; split_ifs <;> omega
        symm := fun i hi ↦ by
          have h1 : ∀ a ≤ t, (qInt (t + 1)).coeff a = 1 := fun a ha ↦ by
            rw [qInt, finsetSum_coeff]; simp only [coeff_X_pow]
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [h1 i hi, h1 (t - i) (by omega)]
        step_mono := fun i hi ↦ by
          have h1 : ∀ a ≤ t, (qInt (t + 1)).coeff a = 1 := fun a ha ↦ by
            rw [qInt, finsetSum_coeff]; simp only [coeff_X_pow]
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [h1 i (by omega), h1 (i + 1) (by omega)] }
    induction s with
    | zero => simpa using hbase
    | succ s' ih =>
      have hX : CenteredSymUni ((2 * s' + t) + 2) (Polynomial.X * (Polynomial.X ^ s' * qInt (t + 1))) :=
        { support := fun i hi ↦ by
            cases i with
            | zero => simp
            | succ k => rw [coeff_X_mul]; exact ih.support k (by omega)
          nonneg := fun i ↦ by
            cases i with
            | zero => simp
            | succ k => rw [coeff_X_mul]; exact ih.nonneg k
          symm := fun i hi ↦ by
            cases i with
            | zero =>
              simp only [coeff_X_mul_zero, Nat.sub_zero]
              rw [show (2 * s' + t) + 2 = (2 * s' + t + 1) + 1 by omega, coeff_X_mul]
              exact (ih.support (2 * s' + t + 1) (by omega)).symm
            | succ k =>
              by_cases hk : k ≤ 2 * s' + t
              · rw [show (2 * s' + t) + 2 - (k + 1) = (2 * s' + t - k) + 1 by omega,
                  coeff_X_mul, coeff_X_mul]
                exact ih.symm k hk
              · have hkeq : k = 2 * s' + t + 1 := by omega
                subst hkeq; simp [ih.support (2 * s' + t + 1) (by omega)]
          step_mono := fun i hi ↦ by
            cases i with
            | zero => simp only [coeff_X_mul_zero, zero_add, coeff_X_mul]; exact ih.nonneg 0
            | succ k => rw [coeff_X_mul, coeff_X_mul]; exact ih.step_mono k (by omega) }
      have hdeg_eq : (2 * s' + t) + 2 = 2 * (s' + 1) + t := by omega
      have hpoly_eq : Polynomial.X * (Polynomial.X ^ s' * qInt (t + 1)) =
          Polynomial.X ^ (s' + 1) * qInt (t + 1) := by ring
      rw [← hdeg_eq, ← hpoly_eq]
      exact hX
  have hc_add : ∀ {d : ℕ} {p q : Polynomial ℤ},
      CenteredSymUni d p → CenteredSymUni d q → CenteredSymUni d (p + q) := fun hp hq ↦
    { support := fun i hi ↦ by simp [hp.support i hi, hq.support i hi]
      nonneg := fun i ↦ by rw [coeff_add]; exact add_nonneg (hp.nonneg i) (hq.nonneg i)
      symm := fun i hi ↦ by rw [coeff_add, coeff_add, hp.symm i hi, hq.symm i hi]
      step_mono := fun i hi ↦ by rw [coeff_add, coeff_add]; exact add_le_add (hp.step_mono i hi) (hq.step_mono i hi) }
  have hc_sum : CenteredSymUni (4 * m + 9) (L m) := by
    dsimp only [L]
    refine hc_add (by simpa using hshift_qInt 0 (4 * m + 9)) ?_
    have hzero : CenteredSymUni (4 * m + 9) (0 : Polynomial ℤ) :=
      { support := fun _ _ ↦ by simp
        nonneg := fun _ ↦ by simp
        symm := fun _ _ ↦ by simp
        step_mono := fun _ _ ↦ by simp }
    have hterm : ∀ k ∈ Finset.range (m + 2),
        CenteredSymUni (4 * m + 9) (Polynomial.X ^ (2 * k + 1) * qInt (4 * m + 8 - 4 * k)) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h := hshift_qInt (2 * k + 1) (4 * m + 7 - 4 * k)
      rw [show 2 * (2 * k + 1) + (4 * m + 7 - 4 * k) = 4 * m + 9 by omega,
        show (4 * m + 7 - 4 * k) + 1 = 4 * m + 8 - 4 * k by omega] at h
      exact h
    have hsum_aux : ∀ s : Finset ℕ,
        (∀ k ∈ s, CenteredSymUni (4 * m + 9) (Polynomial.X ^ (2 * k + 1) * qInt (4 * m + 8 - 4 * k))) →
        CenteredSymUni (4 * m + 9) (∑ k ∈ s, Polynomial.X ^ (2 * k + 1) * qInt (4 * m + 8 - 4 * k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hzero
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact hc_add (hs a (Finset.mem_insert_self a s))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hsum_aux _ hterm
  have hc_F : CenteredSymUni (4 * m + 9) (rankGenLowerB (invFamilyI m)) := by
    rw [rankGenLowerB_invFamilyI, hEq m]; exact hc_sum
  have hdeg_F : (rankGenLowerB (invFamilyI m)).natDegree = 4 * m + 9 := by
    rw [natDegree_rankGenLowerB, lengthB_invFamilyI]
  rw [IsRankSymmetricUnimodalB]
  apply FlagMajor.symmetricUnimodal_of_palindromic_increasing
  · intro i hi; rw [hdeg_F] at hi ⊢; exact hc_F.symm i hi
  · intro i j hij hj
    rw [hdeg_F] at hj
    induction hij with
    | refl => exact le_rfl
    | @step r _ ih => exact le_trans (ih (by omega)) (hc_F.step_mono r hj)

/-- **Sharp Infinite Separation `26_B(c) ⊊ 26_B(a)` for ALL `n ≥ 4`** (even among `F(-1) = 0`,
rank-unimodal involutions!). -/
public theorem exists_rankSymmetricUnimodalB_not_isCyclotomicProduct {n : ℕ} (hn : 4 ≤ n) :
    ∃ w : PermB n, IsRankSymmetricUnimodalB w ∧
      (rankGenLowerB w).eval (-1) = 0 ∧ ¬ IsCyclotomicProduct (rankGenLowerB w) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  exact ⟨invFamilyI m, isRankSymmetricUnimodalB_invFamilyI m,
    eval_neg_one_rankGenLowerB_invFamilyI m, not_isCyclotomicProduct_invFamilyI m⟩

/-! ## Section 5: Collapse at `n = 1` and Unified Flagship Theorem `strict_hierarchy_26B` -/

/-- Every element of `B₁` is Type-`B` tree-separable, so all five hierarchy classes collapse at `n = 1`. -/
public theorem hierarchyB_collapse_one (w : PermB 1) :
    IsTreeSeparableB w ∧ SplitsB w ∧ DividesPoincareB w ∧
      IsCyclotomicProduct (rankGenLowerB w) ∧ IsRankSymmetricB w := by
  have hsep : IsTreeSeparableB w := by
    have h1sep : IsSeparable (1 : Perm (Fin 1)) := by
      exact ⟨fun ⟨φ, _⟩ ↦ by
          have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
          have h1 := (φ 1).isLt; omega,
        fun ⟨φ, _⟩ ↦ by
          have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
          have h1 := (φ 1).isLt; omega⟩
    cases hneg : w.isNeg 0
    · refine ⟨SeparatingTreeB.direct SeparatingTreeB.empty (1 : Perm (Fin 1)) h1sep, ?_⟩
      apply PermB.ext
      · apply Equiv.ext; intro i; fin_cases i; exact Subsingleton.elim _ _
      · funext i; fin_cases i
        change (directSumB (1 : PermB 0) (1 : Perm (Fin 1))).isNeg (Fin.natAdd 0 0) = w.isNeg 0
        rw [directSumB]; dsimp only; rw [Fin.addCases_right, hneg]
    · refine ⟨SeparatingTreeB.skew SeparatingTreeB.empty (1 : Perm (Fin 1)) h1sep, ?_⟩
      apply PermB.ext
      · apply Equiv.ext; intro i; fin_cases i; exact Subsingleton.elim _ _
      · funext i; fin_cases i
        change (skewSumB (1 : PermB 0) (1 : Perm (Fin 1))).isNeg (Fin.natAdd 0 0) = w.isNeg 0
        rw [skewSumB]; dsimp only; rw [Fin.addCases_right, hneg]
  exact ⟨hsep, splitsB_of_isTreeSeparableB hsep, dividesPoincareB_of_isTreeSeparableB hsep,
    isCyclotomicProduct_of_isTreeSeparableB hsep, isRankSymmetricB_of_isTreeSeparableB hsep⟩

/-- **Unified Flagship Theorem — Complete Strict Hierarchy in Type `B_n`**:
1. Universal inclusion chain for ALL `n` and `w ∈ B_n`:
   `IsTreeSeparableB w → SplitsB w → DividesPoincareB w → IsCyclotomicProduct (rankGenLowerB w) → IsRankSymmetricB w`.
2. Sharp collapse at `n = 1`.
3. Sharp infinite separation `26_B(b) ⊊ 26_B(c)` for ALL `n ≥ 2`.
4. Sharp infinite separation `SplitsB ⊊ 26_B(b)` for ALL `n ≥ 3` (plus `B₃` polynomial-set separation).
5. Sharp infinite separation `26_B(c) ⊊ 26_B(a)` for ALL `n ≥ 4` (even for `F(-1) = 0` unimodal involutions). -/
public theorem strict_hierarchy_26B :
    (∀ (n : ℕ) (w : PermB n),
      (IsTreeSeparableB w → SplitsB w) ∧
      (SplitsB w → DividesPoincareB w) ∧
      (DividesPoincareB w → IsCyclotomicProduct (rankGenLowerB w)) ∧
      (IsCyclotomicProduct (rankGenLowerB w) → IsRankSymmetricB w)) ∧
    (∀ w : PermB 1, IsTreeSeparableB w ∧ SplitsB w ∧ DividesPoincareB w ∧
      IsCyclotomicProduct (rankGenLowerB w) ∧ IsRankSymmetricB w) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ w : PermB n, IsCyclotomicProduct (rankGenLowerB w) ∧ ¬ DividesPoincareB w) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ w : PermB n, DividesPoincareB w ∧ ¬ SplitsB w) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ w : PermB n, IsRankSymmetricUnimodalB w ∧
      (rankGenLowerB w).eval (-1) = 0 ∧ ¬ IsCyclotomicProduct (rankGenLowerB w)) :=
  ⟨fun _ w ↦ ⟨splitsB_of_isTreeSeparableB, (hierarchyB_inclusions w).1,
      (hierarchyB_inclusions w).2.1, (hierarchyB_inclusions w).2.2⟩,
   hierarchyB_collapse_one,
   fun _ hn ↦ exists_isCyclotomicProductB_not_dividesPoincareB hn,
   fun _ hn ↦ exists_dividesPoincareB_not_splitsB hn,
   fun _ hn ↦ exists_rankSymmetricUnimodalB_not_isCyclotomicProduct hn⟩

/-- Every element of `B₀` is Type-`B` tree-separable, so all five hierarchy classes collapse at `n = 0`. -/
public theorem hierarchyB_collapse_zero (w : PermB 0) :
    IsTreeSeparableB w ∧ SplitsB w ∧ DividesPoincareB w ∧
      IsCyclotomicProduct (rankGenLowerB w) ∧ IsRankSymmetricB w := by
  have hsep : IsTreeSeparableB w :=
    ⟨SeparatingTreeB.empty, PermB.ext (Equiv.ext fun x ↦ Fin.elim0 x) (funext fun x ↦ Fin.elim0 x)⟩
  exact ⟨hsep, splitsB_of_isTreeSeparableB hsep, dividesPoincareB_of_isTreeSeparableB hsep,
    isCyclotomicProduct_of_isTreeSeparableB hsep, isRankSymmetricB_of_isTreeSeparableB hsep⟩

private lemma isSeparable_of_le_two {k : ℕ} (hk : k ≤ 2) (σ : Perm (Fin k)) : IsSeparable σ :=
  ⟨fun ⟨φ, _⟩ ↦ by
      have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
      have h12 : (φ 1).val < (φ 2).val := φ.strictMono (by decide)
      have h23 : (φ 2).val < (φ 3).val := φ.strictMono (by decide)
      have h3 := (φ 3).isLt
      omega,
   fun ⟨φ, _⟩ ↦ by
      have h01 : (φ 0).val < (φ 1).val := φ.strictMono (by decide)
      have h12 : (φ 1).val < (φ 2).val := φ.strictMono (by decide)
      have h23 : (φ 2).val < (φ 3).val := φ.strictMono (by decide)
      have h3 := (φ 3).isLt
      omega⟩

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> decide

private lemma perm_fin_two_cases (σ : Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left
    apply Equiv.ext; intro x
    rcases fin2_cases x with rfl | rfl
    · exact h0
    · have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
      have := (σ 1).isLt
      have hne : (σ 1).val ≠ 0 := fun hv ↦ h1 (Fin.ext hv)
      exact Fin.ext (by change (σ 1).val = 1; omega)
  · right
    apply Equiv.ext; intro x
    rcases fin2_cases x with rfl | rfl
    · have := (σ 0).isLt
      have hne : (σ 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      have hsw : (Equiv.swap (0 : Fin 2) 1 0).val = 1 := by decide
      exact Fin.ext (by rw [hsw]; omega)
    · have := (σ 0).isLt
      have hne0 : (σ 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
      have hv0 : (σ 0).val = 1 := by omega
      have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      have hne1 : (σ 1).val ≠ (σ 0).val := fun hv ↦ h1 (Fin.ext hv)
      have := (σ 1).isLt
      have hsw : (Equiv.swap (0 : Fin 2) 1 1).val = 0 := by decide
      exact Fin.ext (by rw [hsw]; omega)

private lemma permB2_entry_cases (v : PermB 2) :
    ((v.absPerm = 1 ∧ v.isNeg 0 = false ∧ v.isNeg 1 = false) ∨
     (v.absPerm = 1 ∧ v.isNeg 0 = true ∧ v.isNeg 1 = false) ∨
     (v.absPerm = Equiv.swap 0 1 ∧ v.isNeg 0 = true ∧ v.isNeg 1 = false)) ∨
    (v.entry 1 < 0 ∨ v.entry 1 < v.entry 0) := by
  have habs := perm_fin_two_cases v.absPerm
  rcases habs with habs | habs <;> cases hb0 : v.isNeg 0 <;> cases hb1 : v.isNeg 1
  · left; exact Or.inl ⟨habs, rfl, rfl⟩
  · right; left; simp [PermB.entry, habs, hb1]
  · left; exact Or.inr (Or.inl ⟨habs, rfl, rfl⟩)
  · right; left; simp [PermB.entry, habs, hb1]
  · right; right; simp [PermB.entry, habs, hb0, hb1, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · right; left; simp [PermB.entry, habs, hb1, Equiv.swap_apply_right]
  · left; exact Or.inr (Or.inr ⟨habs, rfl, rfl⟩)
  · right; left; simp [PermB.entry, habs, hb1, Equiv.swap_apply_right]

private lemma chainZ0_entry0 : (chainZ 0).entry 0 = -2 := by
  have hsw : (Equiv.swap (0 : Fin 2) 1 0).val = 1 := by decide
  change (if (chainZ 0).isNeg 0 then -(((chainZ 0).absPerm 0).val + 1 : ℤ)
    else (((chainZ 0).absPerm 0).val + 1 : ℤ)) = -2
  have hneg : (chainZ 0).isNeg 0 = true := rfl
  have hval : ((chainZ 0).absPerm 0).val = 1 := hsw
  rw [hneg, hval]; norm_num

private lemma chainZ0_entry1 : (chainZ 0).entry 1 = 1 := by
  have hsw : (Equiv.swap (0 : Fin 2) 1 1).val = 0 := by decide
  change (if (chainZ 0).isNeg 1 then -(((chainZ 0).absPerm 1).val + 1 : ℤ)
    else (((chainZ 0).absPerm 1).val + 1 : ℤ)) = 1
  have hneg : (chainZ 0).isNeg 1 = false := rfl
  have hval : ((chainZ 0).absPerm 1).val = 0 := hsw
  rw [hneg, hval]; norm_num

private lemma lengthB_chainZ0_inv : lengthB (chainZ 0)⁻¹ = 2 := by
  have hs : shortInvSetB (chainZ 0)⁻¹ = {0} := by
    ext i
    rcases fin2_cases i with rfl | rfl <;>
      simp [mem_shortInvSetB, chainZ0_entry0, chainZ0_entry1]
  have hd : diffInvSetB (chainZ 0)⁻¹ = ∅ := by
    ext ⟨i, j⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [chainZ0_entry0, chainZ0_entry1]
  have hsum : sumInvSetB (chainZ 0)⁻¹ = {(0, 1)} := by
    ext ⟨i, j⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [chainZ0_entry0, chainZ0_entry1]
  rw [lengthB, hs, hd, hsum, Finset.card_singleton, Finset.card_empty, Finset.card_singleton]

private lemma rankGenLowerB_chainZ_zero_inv :
    rankGenLowerB (chainZ 0)⁻¹ = rankGenLowerB (chainZ 0) := by
  have hlo : lowerIntervalB (chainZ 0)⁻¹ = {1, s0B (by omega : 0 < 2), (chainZ 0)⁻¹} := by
    ext u
    rw [mem_lowerIntervalB]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      have hsub := weakLEB_iff_rootInvSetB.mp hu
      have hnot1 : ¬ u⁻¹.entry 1 < 0 := by
        intro hlt
        have hm := hsub.1 (mem_shortInvSetB.mpr hlt)
        rw [mem_shortInvSetB, inv_inv, chainZ0_entry1] at hm
        omega
      have hnot01 : ¬ u⁻¹.entry 1 < u⁻¹.entry 0 := by
        intro hlt
        have hm := hsub.2.1 (mem_diffInvSetB_mk.mpr ⟨by decide, hlt⟩)
        rw [mem_diffInvSetB_mk, inv_inv, chainZ0_entry0, chainZ0_entry1] at hm
        omega
      rcases permB2_entry_cases u⁻¹ with (⟨ha, hb0, hb1⟩ | ⟨ha, hb0, hb1⟩ | ⟨ha, hb0, hb1⟩) | (hbad | hbad)
      · left
        rw [← inv_inj, inv_one]
        exact PermB.ext ha (funext fun x ↦ by rcases fin2_cases x with rfl | rfl <;> [exact hb0; exact hb1])
      · right; left
        rw [← inv_inj, s0B_inv]
        exact PermB.ext ha (funext fun x ↦ by
          rcases fin2_cases x with rfl | rfl
          · exact hb0
          · exact hb1)
      · right; right
        rw [← inv_inj, inv_inv]
        apply PermB.ext ha
        funext x
        rcases fin2_cases x with rfl | rfl
        · exact hb0
        · exact hb1
      · exact absurd hbad hnot1
      · exact absurd hbad hnot01
    · rintro (rfl | rfl | rfl)
      · have hs1 : shortInvSetB (1 : PermB 2) = ∅ := by
          ext i; rcases fin2_cases i with rfl | rfl <;> simp [mem_shortInvSetB, PermB.entry_one]
        have hd1 : diffInvSetB (1 : PermB 2) = ∅ := by
          ext ⟨i, j⟩; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp [PermB.entry_one]
        have hsum1 : sumInvSetB (1 : PermB 2) = ∅ := by
          ext ⟨i, j⟩; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp [PermB.entry_one]
        rw [weakLEB_iff_rootInvSetB, hs1, hd1, hsum1]
        exact ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩
      · rw [weakLEB_iff_rootInvSetB, shortInvSetB_s0B, diffInvSetB_s0B, sumInvSetB_s0B]
        refine ⟨Finset.singleton_subset_iff.mpr ?_, Finset.empty_subset _, Finset.empty_subset _⟩
        rw [mem_shortInvSetB, inv_inv, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, chainZ0_entry0]
        norm_num
      · rw [weakLEB_iff_rootInvSetB]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
  have h1s : (1 : PermB 2) ≠ s0B (by omega : 0 < 2) := fun h ↦ by
    have := congrArg lengthB h; rw [lengthB_one, lengthB_s0B] at this; omega
  have h1c : (1 : PermB 2) ≠ (chainZ 0)⁻¹ := fun h ↦ by
    have := congrArg lengthB h; rw [lengthB_one, lengthB_chainZ0_inv] at this; omega
  have hsc : s0B (by omega : 0 < 2) ≠ (chainZ 0)⁻¹ := fun h ↦ by
    have := congrArg lengthB h; rw [lengthB_s0B, lengthB_chainZ0_inv] at this; omega
  rw [rankGenLowerB, hlo, Finset.sum_insert (by simp [h1s, h1c]), Finset.sum_insert (by simp [hsc]),
    Finset.sum_singleton, lengthB_one, lengthB_s0B, lengthB_chainZ0_inv, rankGenLowerB_chainZ, qInt]
  simp [Finset.sum_range_succ]
  ring

private lemma isTreeSeparableB_pos {n : ℕ} {w : PermB n} (h : IsTreeSeparableB w) :
    IsTreeSeparableB w ∧ SplitsB w ∧ DividesPoincareB w ∧
      IsCyclotomicProduct (rankGenLowerB w) ∧ IsRankSymmetricB w :=
  ⟨h, splitsB_of_isTreeSeparableB h, dividesPoincareB_of_isTreeSeparableB h,
    isCyclotomicProduct_of_isTreeSeparableB h, isRankSymmetricB_of_isTreeSeparableB h⟩

/-- **Exact Type-`B₂` Classification**: all 8 elements of `B₂` satisfy `26(a)` and `26(c)`;
the 6 tree-separable elements satisfy `SplitsB` and `DividesPoincareB`, whereas the remaining 2
elements (`chainZ 0` and `(chainZ 0)⁻¹`, with `rankGenLowerB = [3]_q`) fail both. -/
public theorem hierarchyB_two_exact (w : PermB 2) :
    IsCyclotomicProduct (rankGenLowerB w) ∧ IsRankSymmetricB w ∧
      (DividesPoincareB w ↔ IsTreeSeparableB w) ∧
      (SplitsB w ↔ IsTreeSeparableB w) ∧
      (IsTreeSeparableB w ↔ w ≠ chainZ 0 ∧ w ≠ (chainZ 0)⁻¹) := by
  have hne_ch : chainZ 0 ≠ (chainZ 0)⁻¹ := fun h ↦ by
    have := congrArg (fun x : PermB 2 ↦ x.isNeg ⟨0, by omega⟩) h
    have hz : (chainZ 0).isNeg ⟨0, by omega⟩ = true := rfl
    have hi : (chainZ 0)⁻¹.isNeg ⟨0, by omega⟩ = false := by
      rw [PermB.inv_isNeg]
      have hsw : (chainZ 0).absPerm⁻¹ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        change (Equiv.swap (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩).symm ⟨0, by omega⟩ = _
        rw [Equiv.symm_swap, Equiv.swap_apply_left]
      rw [hsw]; rfl
    rw [hz, hi] at this; exact Bool.false_ne_true this.symm
  have hfromSep : ∀ h : IsTreeSeparableB w,
      w ≠ chainZ 0 ∧ w ≠ (chainZ 0)⁻¹ := by
    intro hsep
    have hdiv := dividesPoincareB_of_isTreeSeparableB hsep
    refine ⟨?_, ?_⟩
    · rintro rfl; exact not_dividesPoincareB_chainZ 0 hdiv
    · rintro rfl
      apply not_dividesPoincareB_chainZ 0
      rwa [DividesPoincareB, ← rankGenLowerB_chainZ_zero_inv]
  have hw_cases : (IsTreeSeparableB w) ∨ (w = chainZ 0) ∨ (w = (chainZ 0)⁻¹) := by
    rcases perm_fin_two_cases w.absPerm with habs | habs <;>
      cases hb0 : w.isNeg 0 <;> cases hb1 : w.isNeg 1
    · left
      refine ⟨.direct .empty 1 (isSeparable_of_le_two (k := 2) (by omega) _), PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
    · left
      refine ⟨.skew (.direct .empty 1 (isSeparable_of_le_two (k := 1) (by omega) _))
          1 (isSeparable_of_le_two (k := 1) (by omega) _), PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
    · left
      refine ⟨.direct (.skew .empty 1 (isSeparable_of_le_two (k := 1) (by omega) _))
          1 (isSeparable_of_le_two (k := 1) (by omega) _), PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
    · left
      refine ⟨.skew .empty (Equiv.swap 0 1) (isSeparable_of_le_two (k := 2) (by omega) _),
        PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
    · left
      refine ⟨.direct .empty (Equiv.swap 0 1) (isSeparable_of_le_two (k := 2) (by omega) _),
        PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
    · right; right
      rw [← inv_inj, inv_inv]
      apply PermB.ext
      · apply Equiv.ext; intro x
        rcases fin2_cases x with rfl | rfl <;>
          (rw [PermB.inv_absPerm]; change w.absPerm.symm _ = _; rw [habs]; decide)
      · funext x
        rcases fin2_cases x with rfl | rfl
        · rw [PermB.inv_isNeg]
          have : w.absPerm⁻¹ 0 = 1 := by rw [habs]; decide
          rw [this, hb1]; rfl
        · rw [PermB.inv_isNeg]
          have : w.absPerm⁻¹ 1 = 0 := by rw [habs]; decide
          rw [this, hb0]; rfl
    · right; left
      apply PermB.ext
      · exact habs
      · funext x
        rcases fin2_cases x with rfl | rfl <;> simp [chainZ, hb0, hb1]
    · left
      refine ⟨.skew .empty 1 (isSeparable_of_le_two (k := 2) (by omega) _), PermB.ext ?_ (funext fun x ↦ ?_)⟩
      · apply Equiv.ext; intro x; rw [habs]; rcases fin2_cases x with rfl | rfl <;> decide
      · rcases fin2_cases x with rfl | rfl <;> [rw [hb0]; rw [hb1]] <;> decide
  rcases hw_cases with hsep | rfl | rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isTreeSeparableB_pos hsep
    exact ⟨h4, h5, ⟨fun _ ↦ h1, fun _ ↦ h3⟩, ⟨fun _ ↦ h1, fun _ ↦ h2⟩,
      ⟨fun _ ↦ hfromSep h1, fun _ ↦ h1⟩⟩
  · have hcyc : IsCyclotomicProduct (rankGenLowerB (chainZ 0)) := by
      rw [rankGenLowerB_chainZ]; exact isCyclotomicProduct_qInt (k := 3) (by omega)
    have hsym := isRankSymmetricB_of_isCyclotomicProduct hcyc
    have hndiv := not_dividesPoincareB_chainZ 0
    have hnsplit : ¬ SplitsB (chainZ 0) := fun hs ↦ hndiv (dividesPoincareB_of_splitsB hs)
    have hnsep : ¬ IsTreeSeparableB (chainZ 0) := fun hs ↦ hndiv (dividesPoincareB_of_isTreeSeparableB hs)
    exact ⟨hcyc, hsym, ⟨fun h ↦ absurd h hndiv, fun h ↦ absurd h hnsep⟩,
      ⟨fun h ↦ absurd h hnsplit, fun h ↦ absurd h hnsep⟩,
      ⟨fun h ↦ absurd h hnsep, fun h ↦ absurd rfl h.1⟩⟩
  · have hcyc : IsCyclotomicProduct (rankGenLowerB (chainZ 0)⁻¹) := by
      rw [rankGenLowerB_chainZ_zero_inv, rankGenLowerB_chainZ]
      exact isCyclotomicProduct_qInt (k := 3) (by omega)
    have hsym := isRankSymmetricB_of_isCyclotomicProduct hcyc
    have hndiv : ¬ DividesPoincareB (chainZ 0)⁻¹ := by
      rw [DividesPoincareB, rankGenLowerB_chainZ_zero_inv]
      exact not_dividesPoincareB_chainZ 0
    have hnsplit : ¬ SplitsB (chainZ 0)⁻¹ := fun hs ↦ hndiv (dividesPoincareB_of_splitsB hs)
    have hnsep : ¬ IsTreeSeparableB (chainZ 0)⁻¹ := fun hs ↦ hndiv (dividesPoincareB_of_isTreeSeparableB hs)
    exact ⟨hcyc, hsym, ⟨fun h ↦ absurd h hndiv, fun h ↦ absurd h hnsep⟩,
      ⟨fun h ↦ absurd h hnsplit, fun h ↦ absurd h hnsep⟩,
      ⟨fun h ↦ absurd h hnsep, fun h ↦ absurd rfl h.2⟩⟩

end WeakBruhat
