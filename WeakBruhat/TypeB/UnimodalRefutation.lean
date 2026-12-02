/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.Basic

/-!
# Certified refutation of `AllLowerIntervalUnimodalConjectureB` at `n = 9`

This file formally disproves `AllLowerIntervalUnimodalConjectureB 9` (zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) using the
Type-`B₉` shifted-Young witness discovered by Tier-2 subspace collapse in our RP-ACG
exploration:
$$w_9^{-1} = (-9, -7, -5, -3, 1, 2, 4, 6, 8) \in B_9.$$

Its lower right-weak Bruhat interval `Λ_{w_9}` has `210` elements and length `24 = 9 + 7 + 5 + 3`,
and is in exact rank-preserving bijection with the `210` strict partitions `μ ⊆ (9, 7, 5, 3)`
(represented as 4-tuples `(a, b, c, d)` with `0 ≤ a ≤ 9`, `0 ≤ b ≤ 7`, `0 ≤ c ≤ 5`, `0 ≤ d ≤ 3`,
strictly decreasing among positive parts, weighted by `a + b + c + d`).
Kernel-verified counting on these 210 tuples gives:
* `[q^{16}] F(Λ_{w_9}, q) = 17`
* `[q^{17}] F(Λ_{w_9}, q) = 16`
* `[q^{18}] F(Λ_{w_9}, q) = 17`
exhibiting a strict valley `17 > 16 < 17` that refutes Type-`B` lower-interval unimodality at
rank `n = 9` (compare with `n = 12` in Type `A_n`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Statement of `AllLowerIntervalUnimodalConjectureB` and witness `permB9 ∈ B_9` -/

/-- Conjecture that every lower weak Bruhat interval in Coxeter Type `B_n` has a unimodal rank
generating polynomial. Disproved at `n = 9` below. -/
public def AllLowerIntervalUnimodalConjectureB (n : ℕ) : Prop :=
  ∀ w : PermB n, UnimodalPoly (rankGenLowerB w)

/-- Explicit absolute permutation `![8, 6, 4, 2, 0, 1, 3, 5, 7]` on `Fin 9`, giving
`permB9Inv = (-9, -7, -5, -3, 1, 2, 4, 6, 8)`. -/
public def permB9InvAbs : Perm (Fin 9) where
  toFun := ![8, 6, 4, 2, 0, 1, 3, 5, 7]
  invFun := ![4, 5, 3, 6, 2, 7, 1, 8, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The inverse of `permB9`: `(-9, -7, -5, -3, 1, 2, 4, 6, 8) ∈ B_9`. -/
public def permB9Inv : PermB 9 where
  absPerm := permB9InvAbs
  isNeg i := decide (i.val < 4)

/-- The Type-`B₉` non-unimodal witness `w_9` whose inverse is `(-9, -7, -5, -3, 1, 2, 4, 6, 8)`. -/
public def permB9 : PermB 9 := permB9Inv⁻¹

private lemma permB9_inv : permB9⁻¹ = permB9Inv := inv_inv permB9Inv

private lemma shortInvSetB_permB9 :
    shortInvSetB permB9 = Finset.univ.filter fun i : Fin 9 ↦ i.val < 4 := by
  ext i; rw [mem_shortInvSetB, permB9_inv]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> decide

private lemma diffInvSetB_permB9 : diffInvSetB permB9 = ∅ := by
  ext ⟨i, j⟩; rw [mem_diffInvSetB_mk, permB9_inv]; simp only [Finset.notMem_empty, iff_false]
  fin_cases i <;> fin_cases j <;> decide

private lemma mem_sumInvSetB_permB9 (i j : Fin 9) :
    (i, j) ∈ sumInvSetB permB9 ↔ i.val < j.val ∧ i.val < 4 ∧ j.val ≤ 8 - i.val := by
  rw [mem_sumInvSetB_mk, permB9_inv]
  fin_cases i <;> fin_cases j <;> decide

/-! ## Section 2: General Shifted-Young Map `ofStrictSubset : Finset (Fin 9) → PermB 9` -/

/-- Given a subset `S ⊆ Fin 9` of size `k`, construct the unique `u ∈ B_9` such that `u⁻¹` is
strictly increasing with negative entries `-x - 1` (`x ∈ S`) at positions `0, …, k - 1` and
positive entries `+y + 1` (`y ∈ Sᶜ`) at positions `k, …, 8`. -/
private noncomputable def ofStrictSubset (S : Finset (Fin 9)) : PermB 9 :=
  let k := S.card
  have hSc : Sᶜ.card = 9 - k := by
    have h1 := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h1
    omega
  let fNeg : Fin k ≃o ↥S := S.orderIsoOfFin rfl
  let fPos : Fin (9 - k) ≃o ↥(Sᶜ) := (Sᶜ).orderIsoOfFin hSc
  let toAbs : Fin 9 → Fin 9 := fun i ↦
    if hi : i.val < k then (fNeg ⟨k - 1 - i.val, by omega⟩).1
    else (fPos ⟨i.val - k, by omega⟩).1
  have hbij : Function.Bijective toAbs := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j hEq
    dsimp only [toAbs] at hEq
    split_ifs at hEq with hi hj hj
    · have h1 := congrArg Fin.val (fNeg.injective (Subtype.ext hEq))
      dsimp at h1
      exact Fin.ext (by omega)
    · exfalso
      have h1 := (fNeg ⟨k - 1 - i.val, by omega⟩).2
      have h2 := Finset.mem_compl.mp (fPos ⟨j.val - k, by omega⟩).2
      exact h2 (hEq ▸ h1)
    · exfalso
      have h1 := Finset.mem_compl.mp (fPos ⟨i.val - k, by omega⟩).2
      have h2 := (fNeg ⟨k - 1 - j.val, by omega⟩).2
      exact h1 (hEq ▸ h2)
    · have h1 := congrArg Fin.val (fPos.injective (Subtype.ext hEq))
      dsimp at h1
      exact Fin.ext (by omega)
  (⟨Equiv.ofBijective toAbs hbij, fun i ↦ decide (i.val < k)⟩ : PermB 9)⁻¹

private lemma ofStrictSubset_inv_isNeg (S : Finset (Fin 9)) (i : Fin 9) :
    (ofStrictSubset S)⁻¹.isNeg i = decide (i.val < S.card) := by
  simp [ofStrictSubset]

private lemma ofStrictSubset_inv_absPerm_lt (S : Finset (Fin 9)) (i : Fin 9) (hi : i.val < S.card) :
    (ofStrictSubset S)⁻¹.absPerm i =
      (S.orderIsoOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).1 := by
  simp [ofStrictSubset, hi]

private lemma ofStrictSubset_inv_absPerm_ge (S : Finset (Fin 9)) (i : Fin 9)
    (hi : ¬ i.val < S.card) :
    (ofStrictSubset S)⁻¹.absPerm i =
      ((Sᶜ).orderIsoOfFin (k := 9 - S.card) (by
        have h1 := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at h1; omega) ⟨i.val - S.card, by have := i.isLt; omega⟩).1 := by
  simp [ofStrictSubset, hi]

private lemma ofStrictSubset_inv_entry_strictMono (S : Finset (Fin 9)) :
    StrictMono (ofStrictSubset S)⁻¹.entry := by
  intro i j hij
  have hltv : i.val < j.val := hij
  by_cases hi : i.val < S.card
  · by_cases hj : j.val < S.card
    · have hni : (ofStrictSubset S)⁻¹.isNeg i = true := by
        rw [ofStrictSubset_inv_isNeg]; simp [hi]
      have hnj : (ofStrictSubset S)⁻¹.isNeg j = true := by
        rw [ofStrictSubset_inv_isNeg]; simp [hj]
      simp only [PermB.entry, hni, hnj, ↓reduceIte]
      rw [ofStrictSubset_inv_absPerm_lt S i hi, ofStrictSubset_inv_absPerm_lt S j hj]
      have hord : (S.orderIsoOfFin rfl ⟨S.card - 1 - j.val, by omega⟩).1 <
          (S.orderIsoOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).1 :=
        (S.orderIsoOfFin rfl).strictMono (by rw [Fin.lt_def]; dsimp; omega)
      have hordv : (S.orderIsoOfFin rfl ⟨S.card - 1 - j.val, by omega⟩).1.val <
          (S.orderIsoOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).1.val := hord
      omega
    · have h1 : (ofStrictSubset S)⁻¹.entry i < 0 :=
        (PermB.entry_lt_zero_iff _ _).mpr (by rw [ofStrictSubset_inv_isNeg]; simp [hi])
      have h2 : 0 < (ofStrictSubset S)⁻¹.entry j :=
        (PermB.entry_pos_iff _ _).mpr (by rw [ofStrictSubset_inv_isNeg]; simp [hj])
      omega
  · have hj : ¬ j.val < S.card := by omega
    have hni : (ofStrictSubset S)⁻¹.isNeg i = false := by
      rw [ofStrictSubset_inv_isNeg]; simp [hi]
    have hnj : (ofStrictSubset S)⁻¹.isNeg j = false := by
      rw [ofStrictSubset_inv_isNeg]; simp [hj]
    simp only [PermB.entry, hni, hnj, Bool.false_eq_true, ↓reduceIte]
    rw [ofStrictSubset_inv_absPerm_ge S i hi, ofStrictSubset_inv_absPerm_ge S j hj]
    have hSc : Sᶜ.card = 9 - S.card := by
      have h1 := Finset.card_add_card_compl S; rw [Fintype.card_fin] at h1; omega
    have hord : ((Sᶜ).orderIsoOfFin hSc ⟨i.val - S.card, by omega⟩).1 <
        ((Sᶜ).orderIsoOfFin hSc ⟨j.val - S.card, by omega⟩).1 :=
      ((Sᶜ).orderIsoOfFin hSc).strictMono (by rw [Fin.lt_def]; dsimp; omega)
    have hordv : ((Sᶜ).orderIsoOfFin hSc ⟨i.val - S.card, by omega⟩).1.val <
        ((Sᶜ).orderIsoOfFin hSc ⟨j.val - S.card, by omega⟩).1.val := hord
    omega

private lemma shortInvSetB_ofStrictSubset (S : Finset (Fin 9)) :
    shortInvSetB (ofStrictSubset S) = Finset.univ.filter fun i : Fin 9 ↦ i.val < S.card := by
  ext i
  rw [mem_shortInvSetB, PermB.entry_lt_zero_iff, ofStrictSubset_inv_isNeg]
  simp

private lemma diffInvSetB_ofStrictSubset (S : Finset (Fin 9)) :
    diffInvSetB (ofStrictSubset S) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_diffInvSetB_mk, Finset.notMem_empty, iff_false, not_and]
  intro hij
  have hlt := ofStrictSubset_inv_entry_strictMono S hij
  omega

/-- Key row-interval lemma: for any `u ∈ B_9` with strictly increasing `u⁻¹.entry`, the sum
inversions in row `i` (where `u⁻¹.entry i < 0`, say `u⁻¹.entry i = -(m + 1)`) form the exact
initial interval `{j | i < j ∧ j ≤ i + m}` of cardinality `m`. -/
private lemma mem_sumInvSetB_of_strictMono {u : PermB 9} (hmono : StrictMono u⁻¹.entry)
    (i j : Fin 9) :
    (i, j) ∈ sumInvSetB u ↔
      i.val < j.val ∧ u⁻¹.entry i < 0 ∧ j.val ≤ i.val + (u⁻¹.absPerm i).val := by
  rw [mem_sumInvSetB_mk]
  by_cases hij : i < j
  · have hijv : i.val < j.val := hij
    by_cases hineg : u⁻¹.entry i < 0
    · let m : ℕ := (u⁻¹.absPerm i).val
      have hit : u⁻¹.isNeg i = true := (PermB.entry_lt_zero_iff u⁻¹ i).mp hineg
      have hei : u⁻¹.entry i = -(m + 1 : ℤ) := by
        simp only [PermB.entry, hit, ↓reduceIte, m]
      -- First prove the row fiber `R := {r : Fin 9 | i < r ∧ u⁻¹.entry i + u⁻¹.entry r < 0}`
      -- has cardinality `m` (bijection `r ↦ u⁻¹.absPerm r` onto `{z : Fin 9 | z.val < m}`).
      let R : Finset (Fin 9) := Finset.univ.filter fun r ↦ i < r ∧ u⁻¹.entry i + u⁻¹.entry r < 0
      have hR_card : R.card = m := by
        have hlt_card : (Finset.univ.filter fun z : Fin 9 ↦ z.val < m).card = m := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun z : Fin 9 ↦ z.val < m).image Fin.val =
              Finset.range m := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨z, hz, hzt⟩ ↦ hzt ▸ hz, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
          rw [himg, Finset.card_range]
        rw [← hlt_card]
        refine Finset.card_bij (fun r _ ↦ u⁻¹.absPerm r) ?_ ?_ ?_
        · intro r hr
          rcases (Finset.mem_filter.mp hr).2 with ⟨hir, hadd⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hrn : u⁻¹.isNeg r = true
          · have hlt := hmono hir
            simp only [PermB.entry, hit, hrn, ↓reduceIte] at hlt
            dsimp only [m]; omega
          · have hrf : u⁻¹.isNeg r = false := by cases h' : u⁻¹.isNeg r <;> simp_all
            have her : u⁻¹.entry r = ((u⁻¹.absPerm r).val + 1 : ℤ) := by
              simp only [PermB.entry, hrf, Bool.false_eq_true, ↓reduceIte]
            rw [hei, her] at hadd
            omega
        · intro r₁ _ r₂ _ hEq; exact u⁻¹.absPerm.injective hEq
        · intro z hz
          have hzm : z.val < m := (Finset.mem_filter.mp hz).2
          let r := u⁻¹.absPerm.symm z
          have hrz : u⁻¹.absPerm r = z := Equiv.apply_symm_apply _ _
          have hir : i < r := by
            by_contra hle
            have hri : r ≤ i := not_lt.mp hle
            have hle_e : u⁻¹.entry r ≤ u⁻¹.entry i := hmono.monotone hri
            have hrneg : u⁻¹.entry r < 0 := lt_of_le_of_lt hle_e hineg
            have hrn : u⁻¹.isNeg r = true := (PermB.entry_lt_zero_iff u⁻¹ r).mp hrneg
            simp only [PermB.entry, hrn, hit, ↓reduceIte] at hle_e
            rw [hrz] at hle_e
            dsimp only [m] at hzm; omega
          have hadd : u⁻¹.entry i + u⁻¹.entry r < 0 := by
            rw [hei]
            by_cases hrn : u⁻¹.isNeg r = true
            · have her : u⁻¹.entry r = -(z.val + 1 : ℤ) := by
                simp only [PermB.entry, hrn, ↓reduceIte, hrz]
              omega
            · have hrf : u⁻¹.isNeg r = false := by cases h' : u⁻¹.isNeg r <;> simp_all
              have her : u⁻¹.entry r = (z.val + 1 : ℤ) := by
                simp only [PermB.entry, hrf, Bool.false_eq_true, ↓reduceIte, hrz]
              omega
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, hadd⟩, hrz⟩
      -- Also `i.val + m ≤ 8` because every `r ≤ i` has `(u⁻¹.absPerm r).val ≥ m`.
      have him_le : i.val + m ≤ 8 := by
        have hsub : (Finset.univ.filter fun r : Fin 9 ↦ r.val ≤ i.val).image u⁻¹.absPerm ⊆
            Finset.univ.filter fun z : Fin 9 ↦ m ≤ z.val := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
          have hri : r ≤ i := Finset.mem_filter.mp hr |>.2
          have hle_e : u⁻¹.entry r ≤ u⁻¹.entry i := hmono.monotone hri
          have hrn : u⁻¹.isNeg r = true :=
            (PermB.entry_lt_zero_iff u⁻¹ r).mp (lt_of_le_of_lt hle_e hineg)
          simp only [PermB.entry, hrn, hit, ↓reduceIte] at hle_e
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [m]; omega⟩
        have hc1 : ((Finset.univ.filter fun r : Fin 9 ↦ r.val ≤ i.val).image u⁻¹.absPerm).card =
            i.val + 1 := by
          rw [Finset.card_image_of_injective _ u⁻¹.absPerm.injective,
            ← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun r : Fin 9 ↦ r.val ≤ i.val).image Fin.val =
              Finset.range (i.val + 1) := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨r, hr, hrt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, by dsimp; omega, rfl⟩⟩
          rw [himg, Finset.card_range]
        have hc2 : (Finset.univ.filter fun z : Fin 9 ↦ m ≤ z.val).card = 9 - m := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun z : Fin 9 ↦ m ≤ z.val).image Fin.val =
              Finset.Ico m 9 := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by omega, hzt ▸ z.isLt⟩, fun ht ↦ ⟨⟨t, ht.2⟩, ht.1, rfl⟩⟩
          rw [himg, Nat.card_Ico]
        have hle := Finset.card_le_card hsub
        rw [hc1, hc2] at hle
        omega
      -- And `R` is downward-closed above `i`, so `R = {r | i.val < r.val ∧ r.val ≤ i.val + m}`!
      let I : Finset (Fin 9) := Finset.univ.filter fun r ↦ i.val < r.val ∧ r.val ≤ i.val + m
      have hI_card : I.card = m := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        have himg : I.image Fin.val = Finset.Ico (i.val + 1) (i.val + m + 1) := by
          ext t; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨r, hr, hrt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, by dsimp; omega, rfl⟩⟩
        rw [himg, Nat.card_Ico]; omega
      have hRI : R = I := by
        -- If any `r ∈ R` had `r.val > i.val + m`, then ALL `I ⊆ R` (by downward closure) plus `r`,
        -- giving `R.card ≥ m + 1`, contradicting `R.card = m`!
        have hsub : R ⊆ I := by
          intro r hr
          rcases (Finset.mem_filter.mp hr).2 with ⟨hir, hadd⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, ?_⟩
          by_contra hgt
          have hI_sub : I ⊆ R := by
            intro x hx
            rcases (Finset.mem_filter.mp hx).2 with ⟨hix, hxm⟩
            have hxr : x ≤ r := by rw [Fin.le_def]; omega
            have hle_e := hmono.monotone hxr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix, by omega⟩
          have hr_notI : r ∉ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hlt_c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hI_sub, fun hEq ↦ hr_notI (hEq ▸ hr)⟩)
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem : j ∈ R ↔ j ∈ I := by rw [hRI]
      simp only [R, I, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp only [hij, hijv, hineg, true_and]
      simpa only [hij, hijv, true_and] using hmem
    · have hipos : 0 < u⁻¹.entry i := by
        have hne := u⁻¹.entry_ne_zero i; omega
      have hjpos : 0 < u⁻¹.entry j := lt_trans hipos (hmono hij)
      simp only [hij, hijv, hineg, false_and, iff_false, true_and]; omega
  · have hnot : ¬ i.val < j.val := hij
    simp [hij, hnot]

/-- Exact length formula: `lengthB (ofStrictSubset S) = ∑ x ∈ S, (x.val + 1)`. -/
private lemma lengthB_ofStrictSubset (S : Finset (Fin 9)) :
    lengthB (ofStrictSubset S) = ∑ x ∈ S, (x.val + 1) := by
  let u := ofStrictSubset S
  have hmono : StrictMono u⁻¹.entry := ofStrictSubset_inv_entry_strictMono S
  have hsh : (shortInvSetB u).card = S.card := by
    rw [shortInvSetB_ofStrictSubset, ← Finset.card_image_of_injective _ Fin.val_injective]
    have himg : (Finset.univ.filter fun i : Fin 9 ↦ i.val < S.card).image Fin.val =
        Finset.range S.card := by
      ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      have hle : S.card ≤ 9 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      exact ⟨fun ⟨i, hi, hit⟩ ↦ hit ▸ hi, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
    rw [himg, Finset.card_range]
  have hdi : (diffInvSetB u).card = 0 := by
    rw [diffInvSetB_ofStrictSubset, Finset.card_empty]
  have hsu : (sumInvSetB u).card = ∑ x ∈ S, x.val := by
    -- Fiber `sumInvSetB u` by first coordinate `i ∈ shortInvSetB u`:
    -- each `i` has fiber `{j | i < j ≤ i + (u⁻¹.absPerm i).val}` of size `(u⁻¹.absPerm i).val`.
    have hfib : (sumInvSetB u).card =
        ∑ i ∈ shortInvSetB u, ((sumInvSetB u).filter fun p ↦ p.1 = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, mem_shortInvSetB]
        constructor
        · intro h
          have h' := (mem_sumInvSetB_of_strictMono hmono i j).mp h
          exact ⟨i, h'.2.1, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hrow : ∀ i ∈ shortInvSetB u,
        ((sumInvSetB u).filter fun p ↦ p.1 = i).card = (u⁻¹.absPerm i).val := by
      intro i hi
      have hineg : u⁻¹.entry i < 0 := mem_shortInvSetB.mp hi
      have him_le : i.val + (u⁻¹.absPerm i).val ≤ 8 := by
        -- There are at least `i.val` elements of `Fin 9` strictly greater than `(u⁻¹.absPerm i)`
        have hsub : (Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image u⁻¹.absPerm ⊆
            Finset.univ.filter fun z : Fin 9 ↦ (u⁻¹.absPerm i).val < z.val := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
          have hrlt : r.val < i.val := (Finset.mem_filter.mp hr).2
          have hlt_e := hmono (show r < i from hrlt)
          have hrneg : u⁻¹.entry r < 0 := lt_trans hlt_e hineg
          have hrn := (PermB.entry_lt_zero_iff u⁻¹ r).mp hrneg
          have hin := (PermB.entry_lt_zero_iff u⁻¹ i).mp hineg
          simp only [PermB.entry, hrn, hin, ↓reduceIte] at hlt_e
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hc1 : ((Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image u⁻¹.absPerm).card =
            i.val := by
          rw [Finset.card_image_of_injective _ u⁻¹.absPerm.injective,
            ← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image Fin.val =
              Finset.range i.val := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨r, hr, hrt⟩ ↦ hrt ▸ hr, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
          rw [himg, Finset.card_range]
        have hc2 : (Finset.univ.filter fun z : Fin 9 ↦ (u⁻¹.absPerm i).val < z.val).card =
            8 - (u⁻¹.absPerm i).val := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun z : Fin 9 ↦ (u⁻¹.absPerm i).val < z.val).image Fin.val =
              Finset.Ico ((u⁻¹.absPerm i).val + 1) 9 := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by omega, hzt ▸ z.isLt⟩, fun ht ↦ ⟨⟨t, ht.2⟩, by dsimp only; omega, rfl⟩⟩
          rw [himg, Nat.card_Ico]; omega
        have hle := Finset.card_le_card hsub
        rw [hc1, hc2] at hle; omega
      refine (Finset.card_bij (s := (sumInvSetB u).filter fun p ↦ p.1 = i)
        (t := Finset.Ico (i.val + 1) (i.val + (u⁻¹.absPerm i).val + 1))
        (fun p _ ↦ p.2.val) ?_ ?_ ?_).trans (by rw [Nat.card_Ico]; omega)
      · intro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
        rcases (mem_sumInvSetB_of_strictMono hmono a b).mp hmem with ⟨hlt, _, hle⟩
        exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
        have ha1 : a₁ = i := (Finset.mem_filter.mp h1).2
        have ha2 : a₂ = i := (Finset.mem_filter.mp h2).2
        exact Prod.ext (ha1.trans ha2.symm) (Fin.ext hEq)
      · intro t ht
        rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
        refine ⟨(i, ⟨t, by omega⟩), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
        exact (mem_sumInvSetB_of_strictMono hmono i ⟨t, by omega⟩).mpr
          ⟨by dsimp only; omega, hineg, by dsimp only; omega⟩
    rw [hfib, Finset.sum_congr rfl hrow]
    -- Biject `shortInvSetB u` with `S` via `u⁻¹.absPerm`!
    refine Finset.sum_bij (fun i _ ↦ u⁻¹.absPerm i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have hi' : i.val < S.card := by
        rw [show shortInvSetB u = _ from shortInvSetB_ofStrictSubset S] at hi
        exact (Finset.mem_filter.mp hi).2
      change (ofStrictSubset S)⁻¹.absPerm i ∈ S
      rw [ofStrictSubset_inv_absPerm_lt S i hi']
      exact (S.orderIsoOfFin rfl _).2
    · intro i₁ _ i₂ _ hEq; exact u⁻¹.absPerm.injective hEq
    · intro x hx
      let k := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      let i : Fin 9 := ⟨S.card - 1 - k.val, by
        have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have := k.isLt; omega⟩
      have hilt : i.val < S.card := by dsimp [i]; have := k.isLt; omega
      refine ⟨i, shortInvSetB_ofStrictSubset S ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, ?_⟩
      rw [ofStrictSubset_inv_absPerm_lt S i hilt]
      have hk_eq : (⟨S.card - 1 - i.val, by dsimp [i]; have := k.isLt; omega⟩ : Fin S.card) = k :=
        Fin.ext (by dsimp [i]; have := k.isLt; omega)
      rw [hk_eq]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
  change (shortInvSetB u).card + (diffInvSetB u).card + (sumInvSetB u).card = _
  rw [hsh, hdi, hsu, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Exact characterization of `ofStrictSubset S ≤ᴮ permB9`. -/
private lemma ofStrictSubset_weakLEB_permB9_iff (S : Finset (Fin 9)) :
    ofStrictSubset S ≤ᴮ permB9 ↔
      S.card ≤ 4 ∧
      ∀ (i : Fin 9) (_hi : i.val < S.card),
        ((ofStrictSubset S)⁻¹.absPerm i).val + 2 * i.val ≤ 8 := by
  rw [weakLEB_iff_rootInvSetB]
  have hmono := ofStrictSubset_inv_entry_strictMono S
  constructor
  · rintro ⟨hs, _, hsu⟩
    have hcard : S.card ≤ 4 := by
      have hc := Finset.card_le_card hs
      rw [shortInvSetB_ofStrictSubset, shortInvSetB_permB9] at hc
      have hL : (Finset.univ.filter fun i : Fin 9 ↦ i.val < S.card).card = S.card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        have himg : (Finset.univ.filter fun i : Fin 9 ↦ i.val < S.card).image Fin.val =
            Finset.range S.card := by
          ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          exact ⟨fun ⟨i, hi, hit⟩ ↦ hit ▸ hi, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
        rw [himg, Finset.card_range]
      have hR : (Finset.univ.filter fun i : Fin 9 ↦ i.val < 4).card = 4 := by decide
      omega
    refine ⟨hcard, ?_⟩
    intro i hi
    by_cases hm0 : ((ofStrictSubset S)⁻¹.absPerm i).val = 0
    · omega
    · -- Look at the largest index `j = i + m` in row `i` of `sumInvSetB`!
      have him_le : i.val + ((ofStrictSubset S)⁻¹.absPerm i).val ≤ 8 := by
        have hsub : (Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image (ofStrictSubset S)⁻¹.absPerm ⊆
            Finset.univ.filter fun z : Fin 9 ↦ ((ofStrictSubset S)⁻¹.absPerm i).val < z.val := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
          have hrlt : r.val < i.val := (Finset.mem_filter.mp hr).2
          have hlt_e := hmono (show r < i from hrlt)
          have hineg : (ofStrictSubset S)⁻¹.entry i < 0 :=
            (PermB.entry_lt_zero_iff _ _).mpr (by rw [ofStrictSubset_inv_isNeg]; simp [hi])
          have hrn := (PermB.entry_lt_zero_iff _ r).mp (lt_trans hlt_e hineg)
          have hin := (PermB.entry_lt_zero_iff _ i).mp hineg
          simp only [PermB.entry, hrn, hin, ↓reduceIte] at hlt_e
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hc1 : ((Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image
            (ofStrictSubset S)⁻¹.absPerm).card = i.val := by
          rw [Finset.card_image_of_injective _ (ofStrictSubset S)⁻¹.absPerm.injective,
            ← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun r : Fin 9 ↦ r.val < i.val).image Fin.val =
              Finset.range i.val := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨r, hr, hrt⟩ ↦ hrt ▸ hr, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
          rw [himg, Finset.card_range]
        have hc2 : (Finset.univ.filter fun z : Fin 9 ↦
            ((ofStrictSubset S)⁻¹.absPerm i).val < z.val).card =
            8 - ((ofStrictSubset S)⁻¹.absPerm i).val := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun z : Fin 9 ↦
              ((ofStrictSubset S)⁻¹.absPerm i).val < z.val).image Fin.val =
              Finset.Ico (((ofStrictSubset S)⁻¹.absPerm i).val + 1) 9 := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨by omega, hzt ▸ z.isLt⟩, fun ht ↦ ⟨⟨t, ht.2⟩, by dsimp only; omega, rfl⟩⟩
          rw [himg, Nat.card_Ico]; omega
        have hle := Finset.card_le_card hsub
        rw [hc1, hc2] at hle; omega
      let j : Fin 9 := ⟨i.val + ((ofStrictSubset S)⁻¹.absPerm i).val, by omega⟩
      have hineg : (ofStrictSubset S)⁻¹.entry i < 0 :=
        (PermB.entry_lt_zero_iff _ _).mpr (by rw [ofStrictSubset_inv_isNeg]; simp [hi])
      have hmem : (i, j) ∈ sumInvSetB (ofStrictSubset S) :=
        (mem_sumInvSetB_of_strictMono hmono i j).mpr ⟨by dsimp only [j]; omega, hineg, le_rfl⟩
      have hmemw := (mem_sumInvSetB_permB9 i j).mp (hsu hmem)
      dsimp only [j] at hmemw; omega
  · rintro ⟨hcard, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [shortInvSetB_ofStrictSubset, shortInvSetB_permB9]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · rw [diffInvSetB_ofStrictSubset]; exact Finset.empty_subset _
    · intro ⟨i, j⟩ hij
      rcases (mem_sumInvSetB_of_strictMono hmono i j).mp hij with ⟨hlt, hineg, hle⟩
      have hi : i.val < S.card := by
        have := (PermB.entry_lt_zero_iff _ _).mp hineg
        rw [ofStrictSubset_inv_isNeg] at this
        simpa using this
      have hb := hbound i hi
      exact (mem_sumInvSetB_permB9 i j).mpr ⟨hlt, by omega, by omega⟩

/-- Every order embedding `Fin k ↪o Fin k` is the identity. -/
private lemma orderEmbedding_fin_eq_id {k : ℕ} (φ : Fin k ↪o Fin k) (t : Fin k) : φ t = t := by
  cases k with
  | zero => exact Fin.elim0 t
  | succ m =>
    have hge : ∀ x : Fin (m + 1), x.val ≤ (φ x).val := fun x ↦ by
      induction x using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have hlt : (φ x.castSucc).val < (φ x.succ).val := φ.strictMono Fin.castSucc_lt_succ
        simp only [Fin.val_castSucc] at ih
        show x.val + 1 ≤ (φ x.succ).val; omega
    have hle : ∀ x : Fin (m + 1), (φ x).val ≤ x.val := fun x ↦ by
      induction x using Fin.reverseInduction with
      | last => have := (φ (Fin.last m)).isLt; show (φ (Fin.last m)).val ≤ m; omega
      | cast x ih =>
        have hlt : (φ x.castSucc).val < (φ x.succ).val := φ.strictMono Fin.castSucc_lt_succ
        simp only [Fin.val_succ] at ih
        show (φ x.castSucc).val ≤ x.val; omega
    exact Fin.ext (le_antisymm (hle t) (hge t))

/-- Every element `u ≤ᴮ permB9` is of the form `ofStrictSubset S` for a unique `S : Finset (Fin 9)`. -/
private lemma exists_ofStrictSubset_of_weakLEB_permB9 {u : PermB 9} (hu : u ≤ᴮ permB9) :
    u = ofStrictSubset ((shortInvSetB u).image u⁻¹.absPerm) := by
  have hdiff : diffInvSetB u = ∅ := by
    have hd := (weakLEB_iff_rootInvSetB.mp hu).2.1
    rw [diffInvSetB_permB9] at hd
    exact Finset.subset_empty.mp hd
  have hmono : StrictMono u⁻¹.entry := by
    intro i j hij
    by_contra hle
    have hne : u⁻¹.entry i ≠ u⁻¹.entry j := fun h ↦ by
      have h1 := congrArg Int.natAbs h
      rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
      exact ne_of_lt hij (u⁻¹.absPerm.injective (Fin.ext (by omega)))
    have hmem : (i, j) ∈ diffInvSetB u := mem_diffInvSetB_mk.mpr ⟨hij, by omega⟩
    rw [hdiff] at hmem; exact Finset.notMem_empty _ hmem
  let S : Finset (Fin 9) := (shortInvSetB u).image u⁻¹.absPerm
  have hScard : S.card = (shortInvSetB u).card :=
    Finset.card_image_of_injective _ u⁻¹.absPerm.injective
  -- Since `u⁻¹.entry` is strictly increasing, `shortInvSetB u` is downward-closed, so equals `{i | i < S.card}`.
  have hsh_eq : shortInvSetB u = Finset.univ.filter fun i : Fin 9 ↦ i.val < S.card := by
    let I : Finset (Fin 9) := Finset.univ.filter fun i ↦ i.val < S.card
    have hI_card : I.card = S.card := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have himg : I.image Fin.val = Finset.range S.card := by
        ext t; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        exact ⟨fun ⟨i, hi, hit⟩ ↦ hit ▸ hi, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
      rw [himg, Finset.card_range]
    have hsub : shortInvSetB u ⊆ I := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hI_sub : I ⊆ shortInvSetB u := by
        intro r hr
        have hri : r < i := by
          rw [Fin.lt_def]; have := (Finset.mem_filter.mp hr).2; omega
        exact mem_shortInvSetB.mpr (lt_trans (hmono hri) (mem_shortInvSetB.mp hi))
      have hi_notI : i ∉ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hlt_c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hI_sub, fun hEq ↦ hi_notI (hEq ▸ hi)⟩)
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by change I.card ≤ (shortInvSetB u).card; omega)
  have hSc_card : Sᶜ.card = 9 - S.card := by
    have h1 := Finset.card_add_card_compl S; rw [Fintype.card_fin] at h1; omega
  -- Prove `u⁻¹ = (ofStrictSubset S)⁻¹` by order-isomorphism uniqueness on `S` and `Sᶜ`!
  suffices hinv : u⁻¹ = (ofStrictSubset S)⁻¹ from inv_injective hinv
  have hisNeg : ∀ i : Fin 9, u⁻¹.isNeg i = decide (i.val < S.card) := fun i ↦ by
    have hiff : u⁻¹.isNeg i = true ↔ i.val < S.card := by
      rw [← PermB.entry_lt_zero_iff, ← mem_shortInvSetB, hsh_eq]
      simp
    by_cases hi : i.val < S.card
    · rw [decide_eq_true hi]; exact hiff.mpr hi
    · rw [decide_eq_false hi]
      cases h : u⁻¹.isNeg i
      · rfl
      · exact absurd (hiff.mp h) hi
  -- Uniqueness on negative part: `t ↦ u⁻¹.absPerm ⟨S.card - 1 - t, _⟩` is strictly increasing `Fin S.card → S`
  have hneg_eq : ∀ (t : Fin S.card),
      u⁻¹.absPerm ⟨S.card - 1 - t.val, by
        have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have := t.isLt; omega⟩ = (S.orderIsoOfFin rfl t).1 := by
    have hmem : ∀ t : Fin S.card,
        u⁻¹.absPerm ⟨S.card - 1 - t.val, by
          have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          have := t.isLt; omega⟩ ∈ S := fun t ↦
      Finset.mem_image.mpr ⟨_, hsh_eq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; have := t.isLt; omega⟩, rfl⟩
    let φ : Fin S.card ↪o Fin S.card :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ (S.orderIsoOfFin rfl).symm ⟨u⁻¹.absPerm ⟨S.card - 1 - t.val, by
          have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          have := t.isLt; omega⟩, hmem t⟩)
        (fun t₁ t₂ ht ↦ by
          apply (S.orderIsoOfFin rfl).symm.strictMono
          have hltv : t₁.val < t₂.val := ht
          have hlt_idx : (⟨S.card - 1 - t₂.val, by
              have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
              have := t₂.isLt; omega⟩ : Fin 9) <
              ⟨S.card - 1 - t₁.val, by
                have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
                have := t₁.isLt; omega⟩ := by
            rw [Fin.lt_def]; dsimp; have := t₁.isLt; have := t₂.isLt; omega
          have hlt_e := hmono hlt_idx
          have hn1 : u⁻¹.isNeg ⟨S.card - 1 - t₁.val, by
              have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
              have := t₁.isLt; omega⟩ = true := by
            rw [hisNeg]; simp; have := t₁.isLt; omega
          have hn2 : u⁻¹.isNeg ⟨S.card - 1 - t₂.val, by
              have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
              have := t₂.isLt; omega⟩ = true := by
            rw [hisNeg]; simp; have := t₂.isLt; omega
          simp only [PermB.entry, hn1, hn2, ↓reduceIte] at hlt_e
          exact show (u⁻¹.absPerm _).val < (u⁻¹.absPerm _).val by omega)
    intro t
    have hk := congrArg (fun z ↦ (S.orderIsoOfFin rfl z).1) (orderEmbedding_fin_eq_id φ t)
    simpa [φ] using hk
  -- Uniqueness on positive part: `t ↦ u⁻¹.absPerm ⟨S.card + t, _⟩` is strictly increasing `Fin (9 - S.card) → Sᶜ`
  have hpos_eq : ∀ (t : Fin (9 - S.card)),
      u⁻¹.absPerm ⟨S.card + t.val, by have := t.isLt; omega⟩ =
        ((Sᶜ).orderIsoOfFin hSc_card t).1 := by
    have hmem : ∀ t : Fin (9 - S.card),
        u⁻¹.absPerm ⟨S.card + t.val, by have := t.isLt; omega⟩ ∈ Sᶜ := fun t ↦ by
      rw [Finset.mem_compl]
      intro hIn
      rcases Finset.mem_image.mp hIn with ⟨r, hr, hEq⟩
      have heq := u⁻¹.absPerm.injective hEq
      have hrlt : r.val < S.card := by
        rw [hsh_eq] at hr; exact (Finset.mem_filter.mp hr).2
      have := congrArg Fin.val heq; dsimp at this; omega
    let ψ : Fin (9 - S.card) ↪o Fin (9 - S.card) :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ ((Sᶜ).orderIsoOfFin hSc_card).symm
          ⟨u⁻¹.absPerm ⟨S.card + t.val, by have := t.isLt; omega⟩, hmem t⟩)
        (fun t₁ t₂ ht ↦ by
          apply ((Sᶜ).orderIsoOfFin hSc_card).symm.strictMono
          have hltv : t₁.val < t₂.val := ht
          have hlt_idx : (⟨S.card + t₁.val, by have := t₁.isLt; omega⟩ : Fin 9) <
              ⟨S.card + t₂.val, by have := t₂.isLt; omega⟩ := by
            rw [Fin.lt_def]; dsimp; omega
          have hlt_e := hmono hlt_idx
          have hn1 : u⁻¹.isNeg ⟨S.card + t₁.val, by have := t₁.isLt; omega⟩ = false := by
            rw [hisNeg]; simp
          have hn2 : u⁻¹.isNeg ⟨S.card + t₂.val, by have := t₂.isLt; omega⟩ = false := by
            rw [hisNeg]; simp
          simp only [PermB.entry, hn1, hn2, Bool.false_eq_true, ↓reduceIte] at hlt_e
          exact show (u⁻¹.absPerm _).val < (u⁻¹.absPerm _).val by omega)
    intro t
    have hk := congrArg (fun z ↦ ((Sᶜ).orderIsoOfFin hSc_card z).1) (orderEmbedding_fin_eq_id ψ t)
    simpa [ψ] using hk
  apply PermB.ext
  · apply Equiv.ext; intro i
    by_cases hi : i.val < S.card
    · rw [ofStrictSubset_inv_absPerm_lt S i hi]
      have h := hneg_eq ⟨S.card - 1 - i.val, by omega⟩
      have hieq : (⟨S.card - 1 - (⟨S.card - 1 - i.val, by omega⟩ : Fin S.card).val, by
          have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          omega⟩ : Fin 9) = i := Fin.ext (by dsimp; omega)
      rwa [hieq] at h
    · rw [ofStrictSubset_inv_absPerm_ge S i hi]
      have h := hpos_eq ⟨i.val - S.card, by have := i.isLt; omega⟩
      have hieq : (⟨S.card + (⟨i.val - S.card, by have := i.isLt; omega⟩ : Fin (9 - S.card)).val, by
          have := i.isLt; omega⟩ : Fin 9) = i := Fin.ext (by dsimp; omega)
      rwa [hieq] at h
  · funext i
    rw [ofStrictSubset_inv_isNeg, hisNeg]

private lemma ofStrictSubset_injective : Function.Injective ofStrictSubset := by
  intro S₁ S₂ hEq
  have hsh : shortInvSetB (ofStrictSubset S₁) = shortInvSetB (ofStrictSubset S₂) := by rw [hEq]
  have himg : (shortInvSetB (ofStrictSubset S₁)).image (ofStrictSubset S₁)⁻¹.absPerm =
      (shortInvSetB (ofStrictSubset S₂)).image (ofStrictSubset S₂)⁻¹.absPerm := by rw [hEq]
  have hrecover : ∀ S : Finset (Fin 9),
      (shortInvSetB (ofStrictSubset S)).image (ofStrictSubset S)⁻¹.absPerm = S := by
    intro S
    ext x
    simp only [Finset.mem_image, shortInvSetB_ofStrictSubset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [ofStrictSubset_inv_absPerm_lt S i hi]
      exact (S.orderIsoOfFin rfl _).2
    · intro hx
      let k := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have hle : S.card ≤ 9 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      let i : Fin 9 := ⟨S.card - 1 - k.val, by have := k.isLt; omega⟩
      refine ⟨i, by dsimp [i]; have := k.isLt; omega, ?_⟩
      rw [ofStrictSubset_inv_absPerm_lt S i (by dsimp [i]; have := k.isLt; omega)]
      have hk_eq : (⟨S.card - 1 - i.val, by dsimp [i]; have := k.isLt; omega⟩ : Fin S.card) = k :=
        Fin.ext (by dsimp [i]; have := k.isLt; omega)
      rw [hk_eq]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
  rwa [hrecover S₁, hrecover S₂] at himg

/-! ## Section 3: Exact 210-Element Shifted-Young Tuple List & Rank-Preserving Bijection -/

private def ShiftedTuple := ℕ × ℕ × ℕ × ℕ

/-- The 210 valid strict partitions `μ ⊆ (9, 7, 5, 3)`, encoded as 4-tuples `(a, b, c, d)` with
`0 ≤ a ≤ 9`, `0 ≤ b ≤ 7`, `0 ≤ c ≤ 5`, `0 ≤ d ≤ 3`, strictly decreasing among positive parts. -/
private def validShiftedTupleList : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 10).flatMap fun a ↦
    (List.range (min 8 (if a = 0 then 1 else a))).flatMap fun b ↦
      (List.range (min 6 (if b = 0 then 1 else b))).flatMap fun c ↦
        (List.range (min 4 (if c = 0 then 1 else c))).map fun d ↦
          (a, b, c, d)

private def isValidShiftedTuple (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  t.1 ≤ 9 ∧ t.2.1 ≤ 7 ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2 ≤ 3 ∧
  (t.2.1 = 0 ∨ t.2.1 < t.1) ∧
  (t.2.2.1 = 0 ∨ t.2.2.1 < t.2.1) ∧
  (t.2.2.2 = 0 ∨ t.2.2.2 < t.2.2.1)

private lemma mem_validShiftedTupleList_iff (t : ℕ × ℕ × ℕ × ℕ) :
    t ∈ validShiftedTupleList ↔ isValidShiftedTuple t := by
  rcases t with ⟨a, b, c, d⟩
  simp only [validShiftedTupleList, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq, isValidShiftedTuple]
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', d', hd', rfl, rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · split_ifs at hb' <;> omega
    · split_ifs at hc' <;> omega
    · split_ifs at hd' <;> omega
  · rintro ⟨ha, hb, hc, hd, hab, hbc, hcd⟩
    refine ⟨a, by omega, b, ?_, c, ?_, d, ?_, rfl, rfl, rfl, rfl⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

private lemma nodup_validShiftedTupleList : validShiftedTupleList.Nodup := by
  unfold validShiftedTupleList
  rw [List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ ↦ ?_, ?_⟩
      · exact (List.nodup_range).map (fun d₁ d₂ h ↦ by
          injection h with _ h; injection h with _ h; injection h)
      · exact (List.nodup_range).pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ by
          dsimp only [Function.onFun]; rw [List.disjoint_left]
          intro x h1 h2
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, hEq⟩
          injection hEq with _ hEq; injection hEq with _ hEq; injection hEq with hc _
          exact hne hc.symm
    · exact (List.nodup_range).pairwise_of_forall_ne fun b₁ _ b₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [List.disjoint_left]
        intro x h1 h2
        rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
        rcases List.mem_map.mp h1' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩
        rcases List.mem_map.mp h2' with ⟨_, _, hEq⟩
        injection hEq with _ hEq; injection hEq with hb _
        exact hne hb.symm
  · exact (List.nodup_range).pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro x h1 h2
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
      rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
      rcases List.mem_map.mp h1'' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨_, _, h2''⟩
      rcases List.mem_map.mp h2'' with ⟨_, _, hEq⟩
      injection hEq with ha _
      exact hne ha.symm

/-- Map a valid 4-tuple `(a, b, c, d)` to its subset `S ⊆ Fin 9` of 0-indexed parts. -/
private def tupleToFinset (t : ℕ × ℕ × ℕ × ℕ) : Finset (Fin 9) :=
  (if ha : 0 < t.1 ∧ t.1 ≤ 9 then {⟨t.1 - 1, by omega⟩} else ∅) ∪
  (if hb : 0 < t.2.1 ∧ t.2.1 ≤ 9 then {⟨t.2.1 - 1, by omega⟩} else ∅) ∪
  (if hc : 0 < t.2.2.1 ∧ t.2.2.1 ≤ 9 then {⟨t.2.2.1 - 1, by omega⟩} else ∅) ∪
  (if hd : 0 < t.2.2.2 ∧ t.2.2.2 ≤ 9 then {⟨t.2.2.2 - 1, by omega⟩} else ∅)

private lemma mem_tupleToFinset_iff {t : ℕ × ℕ × ℕ × ℕ} (ht : isValidShiftedTuple t) (x : Fin 9) :
    x ∈ tupleToFinset t ↔
      x.val + 1 = t.1 ∨ x.val + 1 = t.2.1 ∨ x.val + 1 = t.2.2.1 ∨ x.val + 1 = t.2.2.2 := by
  rcases t with ⟨a, b, c, d⟩
  dsimp only [isValidShiftedTuple] at ht
  rcases ht with ⟨ha, hb, hc, hd, _, _, _⟩
  unfold tupleToFinset
  simp only [Finset.mem_union]
  have h1 : ∀ y : ℕ, y ≤ 9 →
      (x ∈ (if h : 0 < y ∧ y ≤ 9 then ({⟨y - 1, by omega⟩} : Finset (Fin 9)) else ∅) ↔
        x.val + 1 = y) := by
    intro y hy
    split_ifs with hcond
    · rw [Finset.mem_singleton, Fin.ext_iff]; dsimp only; omega
    · simp only [Finset.notMem_empty, false_iff]; omega
  rw [h1 a ha, h1 b (by omega), h1 c (by omega), h1 d (by omega)]
  tauto

/-- Sum of 1-indexed parts of `tupleToFinset t` equals `t.1 + t.2.1 + t.2.2.1 + t.2.2.2`. -/
private lemma sum_tupleToFinset {t : ℕ × ℕ × ℕ × ℕ} (ht : isValidShiftedTuple t) :
    ∑ x ∈ tupleToFinset t, (x.val + 1) = t.1 + t.2.1 + t.2.2.1 + t.2.2.2 := by
  rcases t with ⟨a, b, c, d⟩
  dsimp only [isValidShiftedTuple] at ht
  rcases ht with ⟨ha, hb, hc, hd, hab, hbc, hcd⟩
  unfold tupleToFinset
  dsimp only
  have hsum_part : ∀ (y : ℕ) (hy : y ≤ 9),
      (∑ x ∈ (if h : 0 < y ∧ y ≤ 9 then ({⟨y - 1, by omega⟩} : Finset (Fin 9)) else ∅),
        (x.val + 1)) = y := by
    intro y hy
    split_ifs with hcond
    · rw [Finset.sum_singleton]; dsimp only; omega
    · rw [Finset.sum_empty]; omega
  have hdisj : ∀ (y z : ℕ) (hy : y ≤ 9) (hz : z ≤ 9), (z = 0 ∨ z < y) →
      Disjoint
        (if h : 0 < y ∧ y ≤ 9 then ({⟨y - 1, by omega⟩} : Finset (Fin 9)) else ∅)
        (if h : 0 < z ∧ z ≤ 9 then ({⟨z - 1, by omega⟩} : Finset (Fin 9)) else ∅) := by
    intro y z hy hz hlt
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx1 hx2 with h1 h2 h2
    · rw [Finset.mem_singleton] at hx1 hx2
      have := congrArg Fin.val (hx1.symm.trans hx2); dsimp at this
      rcases hlt with h | h <;> omega
    · exact Finset.notMem_empty _ hx2
    · exact Finset.notMem_empty _ hx1
    · exact Finset.notMem_empty _ hx1
  have hac : c = 0 ∨ c < a := by rcases hbc with h | h <;> rcases hab with h' | h' <;> omega
  have had : d = 0 ∨ d < a := by rcases hcd with h | h <;> rcases hac with h' | h' <;> omega
  have hbd : d = 0 ∨ d < b := by rcases hcd with h | h <;> rcases hbc with h' | h' <;> omega
  have hd_ab := hdisj a b ha (by omega) hab
  have hd_ac := hdisj a c ha (by omega) hac
  have hd_ad := hdisj a d ha (by omega) had
  have hd_bc := hdisj b c (by omega) (by omega) hbc
  have hd_bd := hdisj b d (by omega) (by omega) hbd
  have hd_cd := hdisj c d (by omega) (by omega) hcd
  rw [Finset.sum_union (by simp only [Finset.disjoint_union_left, hd_ad, hd_bd, hd_cd, and_self]),
    Finset.sum_union (by simp only [Finset.disjoint_union_left, hd_ac, hd_bc, and_self]),
    Finset.sum_union hd_ab,
    hsum_part a ha, hsum_part b (by omega), hsum_part c (by omega), hsum_part d (by omega)]

/-- Every valid shifted tuple maps under `ofStrictSubset ∘ tupleToFinset` into `lowerIntervalB permB9`. -/
private lemma ofStrictSubset_tupleToFinset_le {t : ℕ × ℕ × ℕ × ℕ} (ht : isValidShiftedTuple t) :
    ofStrictSubset (tupleToFinset t) ≤ᴮ permB9 := by
  rw [ofStrictSubset_weakLEB_permB9_iff]
  rcases t with ⟨a, b, c, d⟩
  have hht := ht
  dsimp only [isValidShiftedTuple] at ht
  rcases ht with ⟨ha, hb, hc, hd, hab, hbc, hcd⟩
  have hac : c = 0 ∨ c < a := by rcases hbc with h | h <;> rcases hab with h' | h' <;> omega
  have had : d = 0 ∨ d < a := by rcases hcd with h | h <;> rcases hac with h' | h' <;> omega
  have hbd : d = 0 ∨ d < b := by rcases hcd with h | h <;> rcases hbc with h' | h' <;> omega
  let S := tupleToFinset (a, b, c, d)
  change S.card ≤ 4 ∧ ∀ (i : Fin 9), i.val < S.card →
    ((ofStrictSubset S)⁻¹.absPerm i).val + 2 * i.val ≤ 8
  have hcard_le1 : ∀ (y : ℕ) (hy : y ≤ 9),
      (if h : 0 < y ∧ y ≤ 9 then ({⟨y - 1, by omega⟩} : Finset (Fin 9)) else ∅).card ≤ 1 := by
    intro y hy; split_ifs <;> simp
  have hSc4 : S.card ≤ 4 := by
    dsimp only [S, tupleToFinset]
    have h1 := Finset.card_union_le
      ((if h : 0 < a ∧ a ≤ 9 then ({⟨a - 1, by omega⟩} : Finset (Fin 9)) else ∅) ∪
       (if h : 0 < b ∧ b ≤ 9 then ({⟨b - 1, by omega⟩} : Finset (Fin 9)) else ∅) ∪
       (if h : 0 < c ∧ c ≤ 9 then ({⟨c - 1, by omega⟩} : Finset (Fin 9)) else ∅))
      (if h : 0 < d ∧ d ≤ 9 then ({⟨d - 1, by omega⟩} : Finset (Fin 9)) else ∅)
    have h2 := Finset.card_union_le
      ((if h : 0 < a ∧ a ≤ 9 then ({⟨a - 1, by omega⟩} : Finset (Fin 9)) else ∅) ∪
       (if h : 0 < b ∧ b ≤ 9 then ({⟨b - 1, by omega⟩} : Finset (Fin 9)) else ∅))
      (if h : 0 < c ∧ c ≤ 9 then ({⟨c - 1, by omega⟩} : Finset (Fin 9)) else ∅)
    have h3 := Finset.card_union_le
      (if h : 0 < a ∧ a ≤ 9 then ({⟨a - 1, by omega⟩} : Finset (Fin 9)) else ∅)
      (if h : 0 < b ∧ b ≤ 9 then ({⟨b - 1, by omega⟩} : Finset (Fin 9)) else ∅)
    have c1 := hcard_le1 a ha
    have c2 := hcard_le1 b (by omega)
    have c3 := hcard_le1 c (by omega)
    have c4 := hcard_le1 d (by omega)
    omega
  refine ⟨hSc4, ?_⟩
  intro i hi
  let x := (ofStrictSubset S)⁻¹.absPerm i
  have hx_mem : x ∈ S := by
    dsimp only [x]; rw [ofStrictSubset_inv_absPerm_lt S i hi]; exact (S.orderIsoOfFin rfl _).2
  have hgt_card : (S.filter fun y ↦ x < y).card = i.val := by
    refine (Finset.card_bij (s := S.filter fun y ↦ x < y) (t := Finset.range i.val)
      (fun y hy ↦ S.card - 1 - ((S.orderIsoOfFin rfl).symm ⟨y, (Finset.mem_filter.mp hy).1⟩).val)
      ?_ ?_ ?_).trans (Finset.card_range i.val)
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hxy⟩
      have hkx : (S.orderIsoOfFin rfl).symm ⟨x, hx_mem⟩ = ⟨S.card - 1 - i.val, by omega⟩ := by
        apply (S.orderIsoOfFin rfl).injective
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]
        exact Subtype.ext (ofStrictSubset_inv_absPerm_lt S i hi)
      have hlt : (S.orderIsoOfFin rfl).symm ⟨x, hx_mem⟩ < (S.orderIsoOfFin rfl).symm ⟨y, hyS⟩ :=
        (S.orderIsoOfFin rfl).symm.strictMono hxy
      rw [hkx, Fin.lt_def] at hlt
      exact Finset.mem_range.mpr (by dsimp only at hlt ⊢; omega)
    · intro y₁ h1 y₂ h2 hEq
      have hy1 := (Finset.mem_filter.mp h1).1
      have hy2 := (Finset.mem_filter.mp h2).1
      have hlt1 := ((S.orderIsoOfFin rfl).symm ⟨y₁, hy1⟩).isLt
      have hlt2 := ((S.orderIsoOfFin rfl).symm ⟨y₂, hy2⟩).isLt
      have hsymm : (S.orderIsoOfFin rfl).symm ⟨y₁, hy1⟩ = (S.orderIsoOfFin rfl).symm ⟨y₂, hy2⟩ :=
        Fin.ext (by omega)
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective hsymm)
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      let y := (S.orderIsoOfFin rfl ⟨S.card - 1 - r, by omega⟩).1
      have hyS : y ∈ S := (S.orderIsoOfFin rfl _).2
      have hxy : x < y := by
        dsimp only [x, y]
        rw [ofStrictSubset_inv_absPerm_lt S i hi]
        exact (S.orderIsoOfFin rfl).strictMono (by rw [Fin.lt_def]; dsimp only; omega)
      refine ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩, ?_⟩
      have hsy : (S.orderIsoOfFin rfl).symm ⟨y, hyS⟩ = ⟨S.card - 1 - r, by omega⟩ := by
        apply (S.orderIsoOfFin rfl).injective
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]
      rw [hsy]; dsimp only; omega
  have hmem_x : x.val + 1 = a ∨ x.val + 1 = b ∨ x.val + 1 = c ∨ x.val + 1 = d :=
    (mem_tupleToFinset_iff hht x).mp hx_mem
  have hmem_S : ∀ y ∈ S, y.val + 1 = a ∨ y.val + 1 = b ∨ y.val + 1 = c ∨ y.val + 1 = d :=
    fun y hy ↦ (mem_tupleToFinset_iff hht y).mp hy
  have hgt_bound : (x.val + 1 = a → i.val = 0) ∧
      (x.val + 1 = b → i.val ≤ 1) ∧
      (x.val + 1 = c → i.val ≤ 2) ∧
      (x.val + 1 = d → i.val ≤ 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hxa
      have hemp : S.filter (fun y ↦ x < y) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hyS hxy
        have hltv : x.val < y.val := hxy
        rcases hmem_S y hyS with h | h | h | h
        · omega
        · rcases hab with h' | h' <;> omega
        · rcases hac with h' | h' <;> omega
        · rcases had with h' | h' <;> omega
      rw [hemp, Finset.card_empty] at hgt_card; omega
    · intro hxb
      have hsub1 : S.filter (fun y ↦ x < y) ⊆ {⟨a - 1, by omega⟩} := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hxy⟩
        have hltv : x.val < y.val := hxy
        rw [Finset.mem_singleton]
        rcases hmem_S y hyS with h | h | h | h
        · exact Fin.ext (by dsimp only; omega)
        · omega
        · rcases hbc with h' | h' <;> omega
        · rcases hbd with h' | h' <;> omega
      have hcc := Finset.card_le_card hsub1
      rw [hgt_card, Finset.card_singleton] at hcc; omega
    · intro hxc
      have hsub2 : S.filter (fun y ↦ x < y) ⊆ {⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩} := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hxy⟩
        have hltv : x.val < y.val := hxy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem_S y hyS with h | h | h | h
        · left; exact Fin.ext (by dsimp only; omega)
        · right; exact Fin.ext (by dsimp only; omega)
        · omega
        · rcases hcd with h' | h' <;> omega
      have hcc := Finset.card_le_card hsub2
      have hle2 : ({⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩} : Finset (Fin 9)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      rw [hgt_card] at hcc; omega
    · intro _; omega
  rcases hmem_x with h | h | h | h
  · have := hgt_bound.1 h; omega
  · have := hgt_bound.2.1 h; omega
  · have := hgt_bound.2.2.1 h; omega
  · have := hgt_bound.2.2.2 h; omega

/-- Injectivity of `tupleToFinset` on valid shifted tuples. -/
private lemma tupleToFinset_injOn {t₁ t₂ : ℕ × ℕ × ℕ × ℕ}
    (h1 : isValidShiftedTuple t₁) (h2 : isValidShiftedTuple t₂)
    (hEq : tupleToFinset t₁ = tupleToFinset t₂) : t₁ = t₂ := by
  have hiff : ∀ y : ℕ, 0 < y → y ≤ 9 →
      ((y = t₁.1 ∨ y = t₁.2.1 ∨ y = t₁.2.2.1 ∨ y = t₁.2.2.2) ↔
       (y = t₂.1 ∨ y = t₂.2.1 ∨ y = t₂.2.2.1 ∨ y = t₂.2.2.2)) := fun y hy0 hy9 ↦ by
    have hm := congrArg (fun s : Finset (Fin 9) ↦ (⟨y - 1, by omega⟩ : Fin 9) ∈ s) hEq
    rw [mem_tupleToFinset_iff h1, mem_tupleToFinset_iff h2] at hm
    have hval : (⟨y - 1, by omega⟩ : Fin 9).val + 1 = y := by dsimp; omega
    simpa [hval] using hm
  rcases t₁ with ⟨a1, b1, c1, d1⟩
  rcases t₂ with ⟨a2, b2, c2, d2⟩
  dsimp only [isValidShiftedTuple] at h1 h2
  rcases h1 with ⟨ha1, hb1, hc1, hd1, hab1, hbc1, hcd1⟩
  rcases h2 with ⟨ha2, hb2, hc2, hd2, hab2, hbc2, hcd2⟩
  have hmax : ∀ x1 y1 z1 w1 x2 y2 z2 w2 : ℕ,
      x1 ≤ 9 → x2 ≤ 9 →
      (y1 = 0 ∨ y1 < x1) → (z1 = 0 ∨ z1 < y1) → (w1 = 0 ∨ w1 < z1) →
      (y2 = 0 ∨ y2 < x2) → (z2 = 0 ∨ z2 < y2) → (w2 = 0 ∨ w2 < z2) →
      (∀ y : ℕ, 0 < y → y ≤ 9 →
        ((y = x1 ∨ y = y1 ∨ y = z1 ∨ y = w1) ↔ (y = x2 ∨ y = y2 ∨ y = z2 ∨ y = w2))) →
      x1 = x2 := by
    intro x1 y1 z1 w1 x2 y2 z2 w2 hx1 hx2 hy1 hz1 hw1 hy2 hz2 hw2 hS
    have hle1 : y1 ≤ x1 ∧ z1 ≤ y1 ∧ w1 ≤ z1 := by
      rcases hy1 with h | h <;> rcases hz1 with h' | h' <;> rcases hw1 with h'' | h'' <;> omega
    have hle2 : y2 ≤ x2 ∧ z2 ≤ y2 ∧ w2 ≤ z2 := by
      rcases hy2 with h | h <;> rcases hz2 with h' | h' <;> rcases hw2 with h'' | h'' <;> omega
    by_cases h01 : x1 = 0
    · by_contra hne
      have := (hS x2 (by omega) hx2).mpr (Or.inl rfl)
      omega
    · by_cases h02 : x2 = 0
      · have := (hS x1 (by omega) hx1).mp (Or.inl rfl)
        omega
      · have hm1 := (hS x1 (by omega) hx1).mp (Or.inl rfl)
        have hm2 := (hS x2 (by omega) hx2).mpr (Or.inl rfl)
        omega
  have ha : a1 = a2 := hmax a1 b1 c1 d1 a2 b2 c2 d2 ha1 ha2 hab1 hbc1 hcd1 hab2 hbc2 hcd2 hiff
  subst ha
  by_cases ha0 : a1 = 0
  · have : b1 = 0 ∧ c1 = 0 ∧ d1 = 0 ∧ b2 = 0 ∧ c2 = 0 ∧ d2 = 0 := by
      rcases hab1 with h | h <;> rcases hbc1 with h' | h' <;> rcases hcd1 with h'' | h'' <;>
      rcases hab2 with g | g <;> rcases hbc2 with g' | g' <;> rcases hcd2 with g'' | g'' <;> omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hlt_a1 : b1 < a1 ∧ c1 < a1 ∧ d1 < a1 := by
    rcases hab1 with h | h <;> rcases hbc1 with h' | h' <;> rcases hcd1 with h'' | h'' <;> omega
  have hlt_a2 : b2 < a1 ∧ c2 < a1 ∧ d2 < a1 := by
    rcases hab2 with h | h <;> rcases hbc2 with h' | h' <;> rcases hcd2 with h'' | h'' <;> omega
  have hiff_b : ∀ y : ℕ, 0 < y → y ≤ 9 →
      ((y = b1 ∨ y = c1 ∨ y = d1 ∨ y = 0) ↔ (y = b2 ∨ y = c2 ∨ y = d2 ∨ y = 0)) := by
    intro y hy0 hy9
    by_cases hya : y = a1
    · subst hya; constructor <;> (rintro (h | h | h | h) <;> omega)
    · have h := hiff y hy0 hy9
      constructor
      · rintro (h' | h' | h' | h')
        · rcases h.mp (Or.inr (Or.inl h')) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · rcases h.mp (Or.inr (Or.inr (Or.inl h'))) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · rcases h.mp (Or.inr (Or.inr (Or.inr h'))) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · omega
      · rintro (h' | h' | h' | h')
        · rcases h.mpr (Or.inr (Or.inl h')) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · rcases h.mpr (Or.inr (Or.inr (Or.inl h'))) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · rcases h.mpr (Or.inr (Or.inr (Or.inr h'))) with g | g | g | g
          · exact absurd g hya
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr (Or.inl g))
        · omega
  have hb : b1 = b2 := hmax b1 c1 d1 0 b2 c2 d2 0 (by omega) (by omega) hbc1 hcd1 (Or.inl rfl)
    hbc2 hcd2 (Or.inl rfl) hiff_b
  subst hb
  by_cases hb0 : b1 = 0
  · have : c1 = 0 ∧ d1 = 0 ∧ c2 = 0 ∧ d2 = 0 := by
      rcases hbc1 with h' | h' <;> rcases hcd1 with h'' | h'' <;>
      rcases hbc2 with g' | g' <;> rcases hcd2 with g'' | g'' <;> omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hlt_b1 : c1 < b1 ∧ d1 < b1 := by rcases hbc1 with h' | h' <;> rcases hcd1 with h'' | h'' <;> omega
  have hlt_b2 : c2 < b1 ∧ d2 < b1 := by rcases hbc2 with h' | h' <;> rcases hcd2 with h'' | h'' <;> omega
  have hiff_c : ∀ y : ℕ, 0 < y → y ≤ 9 →
      ((y = c1 ∨ y = d1 ∨ y = 0 ∨ y = 0) ↔ (y = c2 ∨ y = d2 ∨ y = 0 ∨ y = 0)) := by
    intro y hy0 hy9
    by_cases hyb : y = b1
    · subst hyb; constructor <;> (rintro (h | h | h | h) <;> omega)
    · have h := hiff_b y hy0 hy9
      constructor
      · rintro (h' | h' | h' | h')
        · rcases h.mp (Or.inr (Or.inl h')) with g | g | g | g
          · exact absurd g hyb
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · omega
        · rcases h.mp (Or.inr (Or.inr (Or.inl h'))) with g | g | g | g
          · exact absurd g hyb
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · omega
        · omega
        · omega
      · rintro (h' | h' | h' | h')
        · rcases h.mpr (Or.inr (Or.inl h')) with g | g | g | g
          · exact absurd g hyb
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · omega
        · rcases h.mpr (Or.inr (Or.inr (Or.inl h'))) with g | g | g | g
          · exact absurd g hyb
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · omega
        · omega
        · omega
  have hc : c1 = c2 := hmax c1 d1 0 0 c2 d2 0 0 (by omega) (by omega) hcd1 (Or.inl rfl) (Or.inl rfl)
    hcd2 (Or.inl rfl) (Or.inl rfl) hiff_c
  subst hc
  by_cases hc0 : c1 = 0
  · have : d1 = 0 ∧ d2 = 0 := by rcases hcd1 with h | h <;> rcases hcd2 with g | g <;> omega
    rcases this with ⟨rfl, rfl⟩; rfl
  have hlt_c1 : d1 < c1 := by rcases hcd1 with h | h <;> omega
  have hlt_c2 : d2 < c1 := by rcases hcd2 with h | h <;> omega
  have hd : d1 = d2 := by
    by_cases hd01 : d1 = 0
    · by_contra hne
      have h := (hiff_c d2 (by omega) (by omega)).mpr (Or.inr (Or.inl rfl))
      rcases h with g | g | g | g <;> omega
    · have h := (hiff_c d1 (by omega) (by omega)).mp (Or.inr (Or.inl rfl))
      rcases h with g | g | g | g <;> omega
  subst hd
  rfl

/-- Surjectivity: every `S ⊆ Fin 9` with `ofStrictSubset S ≤ᴮ permB9` equals `tupleToFinset t`
for some valid shifted tuple `t`. -/
private lemma exists_tuple_of_ofStrictSubset_le {S : Finset (Fin 9)}
    (hS : ofStrictSubset S ≤ᴮ permB9) :
    ∃ t : ℕ × ℕ × ℕ × ℕ, isValidShiftedTuple t ∧ tupleToFinset t = S := by
  rcases (ofStrictSubset_weakLEB_permB9_iff S).mp hS with ⟨hcard, hbound⟩
  let valAt : ℕ → ℕ := fun r ↦
    if hr : r < S.card then ((ofStrictSubset S)⁻¹.absPerm ⟨r, by omega⟩).val + 1 else 0
  let t : ℕ × ℕ × ℕ × ℕ := (valAt 0, valAt 1, valAt 2, valAt 3)
  have hdec : ∀ (r₁ r₂ : ℕ) (h1 : r₁ < r₂) (h2 : r₂ < S.card), valAt r₂ < valAt r₁ := by
    intro r₁ r₂ h1 h2
    have h1' : r₁ < S.card := by omega
    simp only [valAt, h1', h2, ↓reduceDIte]
    rw [ofStrictSubset_inv_absPerm_lt S ⟨r₁, by omega⟩ h1',
      ofStrictSubset_inv_absPerm_lt S ⟨r₂, by omega⟩ h2]
    have hord : (S.orderIsoOfFin rfl ⟨S.card - 1 - r₂, by omega⟩).1 <
        (S.orderIsoOfFin rfl ⟨S.card - 1 - r₁, by omega⟩).1 :=
      (S.orderIsoOfFin rfl).strictMono (by rw [Fin.lt_def]; dsimp only; omega)
    have hordv : (S.orderIsoOfFin rfl ⟨S.card - 1 - r₂, by omega⟩).1.val <
        (S.orderIsoOfFin rfl ⟨S.card - 1 - r₁, by omega⟩).1.val := hord
    dsimp only; omega
  have hbd : ∀ r : ℕ, r < 4 → valAt r ≤ 9 - 2 * r := by
    intro r hr
    by_cases hrc : r < S.card
    · simp only [valAt, hrc, ↓reduceDIte]
      have hb := hbound ⟨r, by omega⟩ hrc
      dsimp only at hb; omega
    · simp only [valAt, hrc, ↓reduceDIte]; omega
  have ht_valid : isValidShiftedTuple t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hbd 0 (by omega)
    · exact hbd 1 (by omega)
    · exact hbd 2 (by omega)
    · exact hbd 3 (by omega)
    · by_cases h1 : 1 < S.card
      · exact Or.inr (hdec 0 1 (by omega) h1)
      · left; dsimp only [t, valAt]; simp [h1]
    · by_cases h2 : 2 < S.card
      · exact Or.inr (hdec 1 2 (by omega) h2)
      · left; dsimp only [t, valAt]; simp [h2]
    · by_cases h3 : 3 < S.card
      · exact Or.inr (hdec 2 3 (by omega) h3)
      · left; dsimp only [t, valAt]; simp [h3]
  refine ⟨t, ht_valid, ?_⟩
  ext x
  rw [mem_tupleToFinset_iff ht_valid]
  dsimp only [t]
  constructor
  · rintro (h | h | h | h)
    · by_cases h0 : 0 < S.card
      · simp only [valAt, h0, ↓reduceDIte] at h
        have hx : x = (ofStrictSubset S)⁻¹.absPerm ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hx, ofStrictSubset_inv_absPerm_lt S ⟨0, by omega⟩ h0]; exact (S.orderIsoOfFin rfl _).2
      · simp only [valAt, h0, ↓reduceDIte] at h; omega
    · by_cases h1 : 1 < S.card
      · simp only [valAt, h1, ↓reduceDIte] at h
        have hx : x = (ofStrictSubset S)⁻¹.absPerm ⟨1, by omega⟩ := Fin.ext (by omega)
        rw [hx, ofStrictSubset_inv_absPerm_lt S ⟨1, by omega⟩ h1]; exact (S.orderIsoOfFin rfl _).2
      · simp only [valAt, h1, ↓reduceDIte] at h; omega
    · by_cases h2 : 2 < S.card
      · simp only [valAt, h2, ↓reduceDIte] at h
        have hx : x = (ofStrictSubset S)⁻¹.absPerm ⟨2, by omega⟩ := Fin.ext (by omega)
        rw [hx, ofStrictSubset_inv_absPerm_lt S ⟨2, by omega⟩ h2]; exact (S.orderIsoOfFin rfl _).2
      · simp only [valAt, h2, ↓reduceDIte] at h; omega
    · by_cases h3 : 3 < S.card
      · simp only [valAt, h3, ↓reduceDIte] at h
        have hx : x = (ofStrictSubset S)⁻¹.absPerm ⟨3, by omega⟩ := Fin.ext (by omega)
        rw [hx, ofStrictSubset_inv_absPerm_lt S ⟨3, by omega⟩ h3]; exact (S.orderIsoOfFin rfl _).2
      · simp only [valAt, h3, ↓reduceDIte] at h; omega
  · intro hxS
    let k := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
    let r := S.card - 1 - k.val
    have hr : r < S.card := by dsimp [r]; have := k.isLt; omega
    have hval : valAt r = x.val + 1 := by
      simp only [valAt, hr, ↓reduceDIte]
      rw [ofStrictSubset_inv_absPerm_lt S ⟨r, by omega⟩ hr]
      have hk_eq : (⟨S.card - 1 - r, by omega⟩ : Fin S.card) = k :=
        Fin.ext (by dsimp [r]; have := k.isLt; omega)
      rw [hk_eq]
      have hx_eq : (S.orderIsoOfFin rfl k).1 = x :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
      rw [hx_eq]
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with h0 | h1 | h2 | h3
    · rw [h0] at hval; exact Or.inl hval.symm
    · rw [h1] at hval; exact Or.inr (Or.inl hval.symm)
    · rw [h2] at hval; exact Or.inr (Or.inr (Or.inl hval.symm))
    · rw [h3] at hval; exact Or.inr (Or.inr (Or.inr hval.symm))

/-- Fast depth-4 nested-sum counter for shifted-Young tuples of weight `k` (max list length 10,
so kernel `decide` finishes instantaneously with zero `maxRecDepth` increase and zero `native_decide`). -/
private def countShiftedWeight (k : ℕ) : ℕ :=
  ((List.range 10).map fun a ↦
    ((List.range (min 8 (if a = 0 then 1 else a))).map fun b ↦
      ((List.range (min 6 (if b = 0 then 1 else b))).map fun c ↦
        (List.range (min 4 (if c = 0 then 1 else c))).countP
          fun d ↦ decide (a + b + c + d = k)).sum).sum).sum

private lemma countP_validShiftedTupleList_eq (k : ℕ) :
    validShiftedTupleList.countP (fun t ↦ decide (t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k)) =
      countShiftedWeight k := by
  unfold validShiftedTupleList countShiftedWeight
  rw [List.countP_flatMap]; congr 1
  apply List.map_congr_left; intro a _
  dsimp only [Function.comp_apply]
  rw [List.countP_flatMap]; congr 1
  apply List.map_congr_left; intro b _
  dsimp only [Function.comp_apply]
  rw [List.countP_flatMap]; congr 1
  apply List.map_congr_left; intro c _
  dsimp only [Function.comp_apply]
  rw [List.countP_map]
  rfl

/-- Exact coefficient formula for `rankGenLowerB permB9` via kernel-decidable counting on the
210 shifted-Young tuples. -/
private lemma coeff_rankGenLowerB_permB9 (k : ℕ) :
    (rankGenLowerB permB9).coeff k = (countShiftedWeight k : ℤ) := by
  rw [← countP_validShiftedTupleList_eq, coeff_rankGenLowerB]
  apply congrArg (Nat.cast : ℕ → ℤ)
  have hcount : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)), L.Nodup →
      L.countP (fun t ↦ decide (t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k)) =
      (L.toFinset.filter fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k).card := by
    intro L hL
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hL.filter _)]
    apply congrArg Finset.card
    ext t
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  rw [hcount validShiftedTupleList nodup_validShiftedTupleList]
  have hmem_S : ∀ t : ℕ × ℕ × ℕ × ℕ, t ∈ validShiftedTupleList.toFinset ↔ isValidShiftedTuple t :=
    fun t ↦ (List.mem_toFinset).trans (mem_validShiftedTupleList_iff t)
  have hmem_W : ∀ u : PermB 9, u ∈ lowerIntervalB permB9 ↔ u ≤ᴮ permB9 :=
    fun _ ↦ mem_lowerIntervalB
  generalize validShiftedTupleList.toFinset = S_tuples at hmem_S ⊢
  generalize lowerIntervalB permB9 = W at hmem_W ⊢
  symm
  refine Finset.card_bij (fun t _ ↦ ofStrictSubset (tupleToFinset t)) ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htL, hwt⟩
    have htv := (hmem_S t).mp htL
    refine Finset.mem_filter.mpr ⟨(hmem_W _).mpr (ofStrictSubset_tupleToFinset_le htv), ?_⟩
    rw [lengthB_ofStrictSubset, sum_tupleToFinset htv, hwt]
  · intro t₁ h1 t₂ h2 hEq
    have hv1 := (hmem_S t₁).mp (Finset.mem_filter.mp h1).1
    have hv2 := (hmem_S t₂).mp (Finset.mem_filter.mp h2).1
    exact tupleToFinset_injOn hv1 hv2 (ofStrictSubset_injective hEq)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huL, hlen⟩
    have hle : u ≤ᴮ permB9 := (hmem_W u).mp huL
    have hu_eq := exists_ofStrictSubset_of_weakLEB_permB9 hle
    let S := (shortInvSetB u).image u⁻¹.absPerm
    have hSle : ofStrictSubset S ≤ᴮ permB9 := hu_eq ▸ hle
    rcases exists_tuple_of_ofStrictSubset_le hSle with ⟨t, htv, htS⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨(hmem_S t).mpr htv, ?_⟩, ?_⟩
    · rw [← sum_tupleToFinset htv, htS, ← lengthB_ofStrictSubset S, ← hu_eq, hlen]
    · rw [htS, ← hu_eq]

/-! ## Section 4: Kernel-Verified Valley `17 > 16 < 17` and Refutation at `n = 9` -/

/-- Exact length `lengthB permB9 = 24 = 9 + 7 + 5 + 3`. -/
public lemma lengthB_permB9 : lengthB permB9 = 24 := by
  have h : permB9 = ofStrictSubset (tupleToFinset (9, 7, 5, 3)) := by
    have h0 := exists_ofStrictSubset_of_weakLEB_permB9 (weakLEB_refl permB9)
    have hS : (shortInvSetB permB9).image permB9⁻¹.absPerm = tupleToFinset (9, 7, 5, 3) := by
      rw [shortInvSetB_permB9, permB9_inv]
      ext x; fin_cases x <;> decide
    rw [hS] at h0; exact h0
  have hval : isValidShiftedTuple (9, 7, 5, 3) := by unfold isValidShiftedTuple; decide
  rw [h, lengthB_ofStrictSubset, sum_tupleToFinset hval]
  rfl

/-- Kernel-verified valley in `F(Λ_{permB9}, q)`: `[q^{16}] = 17`, `[q^{17}] = 16`, `[q^{18}] = 17`. -/
public lemma coeff_rankGenLowerB_permB9_16 : (rankGenLowerB permB9).coeff 16 = 17 := by
  rw [coeff_rankGenLowerB_permB9]; decide

public lemma coeff_rankGenLowerB_permB9_17 : (rankGenLowerB permB9).coeff 17 = 16 := by
  rw [coeff_rankGenLowerB_permB9]; decide

public lemma coeff_rankGenLowerB_permB9_18 : (rankGenLowerB permB9).coeff 18 = 17 := by
  rw [coeff_rankGenLowerB_permB9]; decide

/-- `F(Λ_{permB9}, q)` is **NOT** unimodal (`17 > 16 < 17` at degrees `16, 17, 18`). -/
public theorem not_unimodalPoly_rankGenLowerB_permB9 :
    ¬ UnimodalPoly (rankGenLowerB permB9) := by
  rintro ⟨m, hm, hinc, hdec⟩
  have hdeg : (rankGenLowerB permB9).natDegree = 24 := by
    rw [natDegree_rankGenLowerB, lengthB_permB9]
  have h16 := coeff_rankGenLowerB_permB9_16
  have h17 := coeff_rankGenLowerB_permB9_17
  have h18 := coeff_rankGenLowerB_permB9_18
  by_cases hle : m ≤ 17
  · have := hdec hle (by omega : 17 ≤ 18) (by rw [hdeg]; omega)
    omega
  · have := hinc (by omega : 16 ≤ 17) (by omega : 17 ≤ m)
    omega

/-- **Certified refutation of `AllLowerIntervalUnimodalConjectureB` at `n = 9`**:
not every lower weak Bruhat interval in Coxeter Type `B₉` has a unimodal rank generating
polynomial (with a strict valley `17 > 16 < 17` at degrees `16, 17, 18` in a 210-element
shifted-Young interval). -/
public theorem not_allLowerIntervalUnimodalConjectureB_9 :
    ¬ AllLowerIntervalUnimodalConjectureB 9 :=
  fun h ↦ not_unimodalPoly_rankGenLowerB_permB9 (h permB9)

end WeakBruhat
