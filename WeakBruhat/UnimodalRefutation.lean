/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Conjecture

/-!
# Certified refutation of `AllLowerIntervalUnimodalConjecture` at `n = 12`

This file formally disproves `AllLowerIntervalUnimodalConjecture 12` (zero `sorry`, zero
`native_decide`, standard axioms only) using the 321-avoiding permutation discovered by our
automated conjecturing experiments:
$$\pi_{12} = (4, 5, 6, 7, 1, 2, 9, 10, 11, 12, 3, 8) \in \mathfrak{S}_{12}.$$

Its lower weak Bruhat interval `Λ_{π₁₂}` has `330` elements and length `20`, and is in exact
rank-preserving bijection with the `330` monotone cut-tuples of the skew Ferrers shape
`(4, 4, 4, 4, 3, 3, 3, 3) / (2, 2, 2, 2, 0, 0, 0, 0)`. Kernel-verified counting on these
330 cut-tuples gives:
* `[q^{10}] F(Λ_{π₁₂}, q) = 31`
* `[q^{11}] F(Λ_{π₁₂}, q) = 30`
* `[q^{12}] F(Λ_{π₁₂}, q) = 31`
exhibiting a strict dip `31 > 30 < 31` that refutes unimodality.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Small cardinality helpers on `Fin` -/

private lemma card_fin_filter_lt {k : ℕ} (c : ℕ) (hc : c ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter fun x ↦ x.val < c).card = c := calc
  ((Finset.univ : Finset (Fin k)).filter fun x ↦ x.val < c).card
      = (Finset.range c).card := by
        symm
        refine Finset.card_bij (fun t ht ↦ ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hc⟩) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
        · intro t₁ _ t₂ _ heq
          exact congrArg Fin.val heq
        · intro x hx
          exact ⟨x.val, Finset.mem_range.mpr (Finset.mem_filter.mp hx).2, by ext; rfl⟩
  _ = c := Finset.card_range c

private lemma card_fin_filter_le {k : ℕ} (i : Fin k) :
    ((Finset.univ : Finset (Fin k)).filter fun x ↦ x.val ≤ i.val).card = i.val + 1 := by
  have h : ((Finset.univ : Finset (Fin k)).filter fun x ↦ x.val ≤ i.val) =
      ((Finset.univ : Finset (Fin k)).filter fun x ↦ x.val < i.val + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h]
  exact card_fin_filter_lt (i.val + 1) i.isLt

/-! ## Concrete witness `perm12 ∈ S_{12}` -/

/-- The 321-avoiding permutation `(4, 5, 6, 7, 1, 2, 9, 10, 11, 12, 3, 8)` (0-indexed:
`![3, 4, 5, 6, 0, 1, 8, 9, 10, 11, 2, 7]`). -/
public def perm12 : Perm (Fin 12) :=
  mkPerm
    ![3, 4, 5, 6, 0, 1, 8, 9, 10, 11, 2, 7]
    ![4, 5, 10, 0, 1, 2, 3, 11, 6, 7, 8, 9]
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)

/-- The 8 elements of the upper ascending chain `A = [3, 4, 5, 6, 8, 9, 10, 11]`. -/
private def chainA : Fin 8 → Fin 12 := ![3, 4, 5, 6, 8, 9, 10, 11]

/-- The 4 elements of the lower ascending chain `B = [0, 1, 2, 7]`. -/
private def chainB : Fin 4 → Fin 12 := ![0, 1, 2, 7]

/-- Classify each `v : Fin 12` as `Sum.inl i` (`v = chainA i`) or `Sum.inr j` (`v = chainB j`). -/
private def split12 : Fin 12 ≃ Fin 8 ⊕ Fin 4 where
  toFun v :=
    match v with
    | ⟨0, _⟩ => Sum.inr 0
    | ⟨1, _⟩ => Sum.inr 1
    | ⟨2, _⟩ => Sum.inr 2
    | ⟨3, _⟩ => Sum.inl 0
    | ⟨4, _⟩ => Sum.inl 1
    | ⟨5, _⟩ => Sum.inl 2
    | ⟨6, _⟩ => Sum.inl 3
    | ⟨7, _⟩ => Sum.inr 3
    | ⟨8, _⟩ => Sum.inl 4
    | ⟨9, _⟩ => Sum.inl 5
    | ⟨10, _⟩ => Sum.inl 6
    | ⟨11, _⟩ => Sum.inl 7
  invFun s :=
    match s with
    | Sum.inl i => chainA i
    | Sum.inr j => chainB j
  left_inv v := by fin_cases v <;> rfl
  right_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

private lemma split12_chainA (i : Fin 8) : split12 (chainA i) = Sum.inl i :=
  split12.apply_symm_apply (Sum.inl i)

private lemma split12_chainB (j : Fin 4) : split12 (chainB j) = Sum.inr j :=
  split12.apply_symm_apply (Sum.inr j)

private lemma chainA_ne_chainB (i : Fin 8) (j : Fin 4) : chainA i ≠ chainB j := by
  intro h
  have := congrArg split12 h
  rw [split12_chainA, split12_chainB] at this
  cases this

private lemma chainA_inj {i₁ i₂ : Fin 8} (h : chainA i₁ = chainA i₂) : i₁ = i₂ := by
  have := congrArg split12 h
  rw [split12_chainA, split12_chainA] at this
  exact Sum.inl.inj this

private lemma chainB_inj {j₁ j₂ : Fin 4} (h : chainB j₁ = chainB j₂) : j₁ = j₂ := by
  have := congrArg split12 h
  rw [split12_chainB, split12_chainB] at this
  exact Sum.inr.inj this

/-- Exact inversion predicate of `perm12`: `(a, b) ∈ invSet perm12` iff `a = chainB j`,
`b = chainA i`, and either (`i < 4 ∧ j < 3`) or (`4 ≤ i ∧ 2 ≤ j`). -/
private lemma mem_invSet_perm12 (a b : Fin 12) :
    (a, b) ∈ invSet perm12 ↔
      ∃ (i : Fin 8) (j : Fin 4), a = chainB j ∧ b = chainA i ∧
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) := by
  have hdec : ∀ x y : Fin 12,
      decide (x.val < y.val ∧ (perm12.symm y).val < (perm12.symm x).val) =
      decide (∃ (i : Fin 8) (j : Fin 4), x = chainB j ∧ y = chainA i ∧
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val))) := by
    decide
  rw [mem_invSet_mk]
  have h := hdec a b
  simpa only [Fin.lt_def, decide_eq_decide] using h

private lemma length_perm12 : length perm12 = 20 := by
  have hcard : (Finset.univ.filter fun p : Fin 12 × Fin 12 ↦
      decide (p.1.val < p.2.val ∧ (perm12.symm p.1).val > (perm12.symm p.2).val)).card = 20 := by
    decide
  exact hcard

/-! ## Bijection between `lowerInterval perm12` and the 330 monotone skew-shape cut-tuples -/

/-- A cut-tuple `c : Fin 8 → Fin 5` is valid for `perm12` if it is weakly increasing,
`c 3 ≤ 3`, and `2 ≤ c 4`. -/
private def IsValidCut (c : Fin 8 → Fin 5) : Prop :=
  (∀ i j : Fin 8, i ≤ j → c i ≤ c j) ∧ (c 3).val ≤ 3 ∧ 2 ≤ (c 4).val

/-- Inversion weight of a valid cut-tuple `c`:
`∑_{i < 4} (3 - c i) + ∑_{i ≥ 4} (4 - c i)`. -/
private def cutWeight (c : Fin 8 → Fin 5) : ℕ :=
  (3 - (c 0).val) + (3 - (c 1).val) + (3 - (c 2).val) + (3 - (c 3).val) +
  (4 - (c 4).val) + (4 - (c 5).val) + (4 - (c 6).val) + (4 - (c 7).val)

/-- Construct the permutation `cutToPerm c hc : Perm (Fin 12)` whose `symm` sends
`chainA i ↦ i + c i` and `chainB j ↦ j + |{i | c i ≤ j}|`. -/
private noncomputable def cutToPerm (c : Fin 8 → Fin 5) (hc : IsValidCut c) : Perm (Fin 12) :=
  let countLe (j : Fin 4) : ℕ := (Finset.univ.filter fun i : Fin 8 ↦ (c i).val ≤ j.val).card
  let posA (i : Fin 8) : ℕ := i.val + (c i).val
  let posB (j : Fin 4) : ℕ := j.val + countLe j
  have hposA_lt (i : Fin 8) : posA i < 12 := by
    have hi : i.val < 8 := i.isLt
    have hci : (c i).val < 5 := (c i).isLt
    have h3 : (c 3).val ≤ 3 := hc.2.1
    by_cases h : i.val ≤ 3
    · have hle : c i ≤ c 3 := hc.1 i 3 (Fin.le_def.mpr h)
      have : (c i).val ≤ 3 := le_trans hle h3
      dsimp [posA]; omega
    · dsimp [posA]; omega
  have hposB_lt (j : Fin 4) : posB j < 12 := by
    have hcard : countLe j ≤ 8 := by
      calc countLe j ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 8 := Fintype.card_fin 8
    dsimp [posB]; omega
  have hsep_lt (i : Fin 8) (j : Fin 4) (h : (c i).val ≤ j.val) : posA i < posB j := by
    have hsub : (Finset.univ.filter fun k : Fin 8 ↦ k.val ≤ i.val) ⊆
        (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j.val) := by
      intro k hk
      have hki : k ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hc.1 k i hki) h⟩
    have hcard_le : i.val + 1 ≤ countLe j := by
      rw [← card_fin_filter_le i]
      exact Finset.card_le_card hsub
    dsimp [posA, posB]; omega
  have hsep_gt (i : Fin 8) (j : Fin 4) (h : j.val < (c i).val) : posB j < posA i := by
    have hsub : (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j.val) ⊆
        (Finset.univ.filter fun k : Fin 8 ↦ k.val < i.val) := by
      intro k hk
      have hck : (c k).val ≤ j.val := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hik : i ≤ k := Fin.le_def.mpr (by omega)
      have := hc.1 i k hik
      omega
    have hcard_le : countLe j ≤ i.val := by
      rw [← card_fin_filter_lt i.val (le_of_lt i.isLt)]
      exact Finset.card_le_card hsub
    dsimp [posA, posB]; omega
  let invF : Fin 12 → Fin 12 := fun v ↦
    match split12 v with
    | Sum.inl i => ⟨posA i, hposA_lt i⟩
    | Sum.inr j => ⟨posB j, hposB_lt j⟩
  have hinj : Function.Injective invF := by
    intro v₁ v₂ h
    have hv := congrArg Fin.val h
    dsimp only [invF] at hv
    cases hs1 : split12 v₁ with
    | inl i₁ =>
      cases hs2 : split12 v₂ with
      | inl i₂ =>
        rw [hs1, hs2] at hv; dsimp only at hv
        have hi : i₁ = i₂ := by
          rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
          · have := hc.1 i₁ i₂ (le_of_lt hlt); dsimp [posA] at hv; have : i₁.val < i₂.val := hlt; omega
          · exact heq
          · have := hc.1 i₂ i₁ (le_of_lt hgt); dsimp [posA] at hv; have : i₂.val < i₁.val := hgt; omega
        exact split12.injective (by rw [hs1, hs2, hi])
      | inr j₂ =>
        rw [hs1, hs2] at hv; dsimp only at hv
        by_cases hle : (c i₁).val ≤ j₂.val
        · have := hsep_lt i₁ j₂ hle; omega
        · have := hsep_gt i₁ j₂ (by omega); omega
    | inr j₁ =>
      cases hs2 : split12 v₂ with
      | inl i₂ =>
        rw [hs1, hs2] at hv; dsimp only at hv
        by_cases hle : (c i₂).val ≤ j₁.val
        · have := hsep_lt i₂ j₁ hle; omega
        · have := hsep_gt i₂ j₁ (by omega); omega
      | inr j₂ =>
        rw [hs1, hs2] at hv; dsimp only at hv
        have hj : j₁ = j₂ := by
          rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · have hmono : countLe j₁ ≤ countLe j₂ := Finset.card_le_card fun k hk ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hk).2 (le_of_lt hlt)⟩
            dsimp [posB] at hv; have : j₁.val < j₂.val := hlt; omega
          · exact heq
          · have hmono : countLe j₂ ≤ countLe j₁ := Finset.card_le_card fun k hk ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hk).2 (le_of_lt hgt)⟩
            dsimp [posB] at hv; have : j₂.val < j₁.val := hgt; omega
        exact split12.injective (by rw [hs1, hs2, hj])
  (Equiv.ofBijective invF (Finite.injective_iff_bijective.mp hinj)).symm

private lemma mem_invSet_cutToPerm (c : Fin 8 → Fin 5) (hc : IsValidCut c) (a b : Fin 12) :
    (a, b) ∈ invSet (cutToPerm c hc) ↔
      ∃ (i : Fin 8) (j : Fin 4), a = chainB j ∧ b = chainA i ∧
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val := by
  have hsymmA (i : Fin 8) : ((cutToPerm c hc).symm (chainA i)).val = i.val + (c i).val := by
    unfold cutToPerm
    simp only [Equiv.symm_symm, Equiv.ofBijective_apply, split12_chainA]
  have hsymmB (j : Fin 4) : ((cutToPerm c hc).symm (chainB j)).val =
      j.val + (Finset.univ.filter fun i : Fin 8 ↦ (c i).val ≤ j.val).card := by
    unfold cutToPerm
    simp only [Equiv.symm_symm, Equiv.ofBijective_apply, split12_chainB]
  have hAB_lt (i : Fin 8) (j : Fin 4) :
      ((cutToPerm c hc).symm (chainA i)).val < ((cutToPerm c hc).symm (chainB j)).val ↔
        (c i).val ≤ j.val := by
    rw [hsymmA, hsymmB]
    constructor
    · intro hlt
      by_contra hnot
      have hgt : j.val < (c i).val := by omega
      have hsub : (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j.val) ⊆
          (Finset.univ.filter fun k : Fin 8 ↦ k.val < i.val) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have := hc.1 i k (Fin.le_def.mpr (by omega))
        have := (Finset.mem_filter.mp hk).2
        omega
      have hcard_le := Finset.card_le_card hsub
      rw [card_fin_filter_lt i.val (le_of_lt i.isLt)] at hcard_le
      omega
    · intro hle
      have hsub : (Finset.univ.filter fun k : Fin 8 ↦ k.val ≤ i.val) ⊆
          (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j.val) := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans (hc.1 k i (Fin.le_def.mpr (Finset.mem_filter.mp hk).2)) hle⟩
      have hcard_le := Finset.card_le_card hsub
      rw [card_fin_filter_le i] at hcard_le
      omega
  have hchainA_mono : ∀ i₁ i₂ : Fin 8, chainA i₁ < chainA i₂ ↔ i₁ < i₂ := by decide
  have hchainB_mono : ∀ j₁ j₂ : Fin 4, chainB j₁ < chainB j₂ ↔ j₁ < j₂ := by decide
  have hBA_lt : ∀ (i : Fin 8) (j : Fin 4),
      chainB j < chainA i ↔ (i.val < 4 ∧ j.val < 3) ∨ 4 ≤ i.val := by decide
  have hAB_val_lt : ∀ (i : Fin 8) (j : Fin 4),
      chainA i < chainB j ↔ i.val < 4 ∧ j.val = 3 := by decide
  have hsplit_a : a = split12.symm (split12 a) := (split12.symm_apply_apply a).symm
  have hsplit_b : b = split12.symm (split12 b) := (split12.symm_apply_apply b).symm
  cases hsa : split12 a with
  | inl i₁ =>
    have ha : a = chainA i₁ := by rw [hsplit_a, hsa]; rfl
    cases hsb : split12 b with
    | inl i₂ =>
      have hb : b = chainA i₂ := by rw [hsplit_b, hsb]; rfl
      rw [ha, hb, mem_invSet_mk]
      constructor
      · rintro ⟨hlt, hinv⟩
        have hi : i₁ < i₂ := (hchainA_mono i₁ i₂).mp hlt
        have hpos : ((cutToPerm c hc).symm (chainA i₂)).val < ((cutToPerm c hc).symm (chainA i₁)).val := hinv
        rw [hsymmA, hsymmA] at hpos
        have := hc.1 i₁ i₂ (le_of_lt hi)
        have : i₁.val < i₂.val := hi
        omega
      · rintro ⟨i, j, heq, _, _, _⟩
        exact absurd heq (chainA_ne_chainB i₁ j)
    | inr j₂ =>
      have hb : b = chainB j₂ := by rw [hsplit_b, hsb]; rfl
      rw [ha, hb, mem_invSet_mk]
      constructor
      · rintro ⟨hlt, hinv⟩
        have hij := (hAB_val_lt i₁ j₂).mp hlt
        have hci : (c i₁).val ≤ 3 := le_trans (hc.1 i₁ 3 (Fin.le_def.mpr (by omega))) hc.2.1
        have hlt_pos := (hAB_lt i₁ j₂).mpr (by omega)
        have hgt_pos : ((cutToPerm c hc).symm (chainB j₂)).val < ((cutToPerm c hc).symm (chainA i₁)).val := hinv
        omega
      · rintro ⟨i, j, heq, _, _, _⟩
        exact absurd heq (chainA_ne_chainB i₁ j)
  | inr j₁ =>
    have ha : a = chainB j₁ := by rw [hsplit_a, hsa]; rfl
    cases hsb : split12 b with
    | inl i₂ =>
      have hb : b = chainA i₂ := by rw [hsplit_b, hsb]; rfl
      rw [ha, hb, mem_invSet_mk]
      constructor
      · rintro ⟨hlt, hinv⟩
        have hle : (c i₂).val ≤ j₁.val := (hAB_lt i₂ j₁).mp hinv
        have hba := (hBA_lt i₂ j₁).mp hlt
        refine ⟨i₂, j₁, rfl, rfl, ?_, hle⟩
        rcases hba with h | h
        · exact Or.inl h
        · right
          have hc4 : 2 ≤ (c i₂).val := le_trans hc.2.2 (hc.1 4 i₂ (Fin.le_def.mpr h))
          exact ⟨h, by omega⟩
      · rintro ⟨i, j, heq1, heq2, hcond, hle⟩
        have hj : j₁ = j := chainB_inj heq1
        have hi : i₂ = i := chainA_inj heq2
        subst hj; subst hi
        refine ⟨(hBA_lt i₂ j₁).mpr (by rcases hcond with h | h; exact Or.inl h; exact Or.inr h.1),
          (hAB_lt i₂ j₁).mpr hle⟩
    | inr j₂ =>
      have hb : b = chainB j₂ := by rw [hsplit_b, hsb]; rfl
      rw [ha, hb, mem_invSet_mk]
      constructor
      · rintro ⟨hlt, hinv⟩
        have hj : j₁ < j₂ := (hchainB_mono j₁ j₂).mp hlt
        have hpos : ((cutToPerm c hc).symm (chainB j₂)).val < ((cutToPerm c hc).symm (chainB j₁)).val := hinv
        rw [hsymmB, hsymmB] at hpos
        have hmono : (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j₁.val).card ≤
            (Finset.univ.filter fun k : Fin 8 ↦ (c k).val ≤ j₂.val).card :=
          Finset.card_le_card fun k hk ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hk).2 (le_of_lt hj)⟩
        have : j₁.val < j₂.val := hj
        omega
      · rintro ⟨i, j, _, heq, _, _⟩
        exact absurd heq.symm (chainA_ne_chainB i j₂)

private lemma cutToPerm_weakLE (c : Fin 8 → Fin 5) (hc : IsValidCut c) :
    cutToPerm c hc ≤ᵂ perm12 := by
  intro ⟨a, b⟩ hab
  rcases (mem_invSet_cutToPerm c hc a b).mp hab with ⟨i, j, h1, h2, hcond, _⟩
  exact (mem_invSet_perm12 a b).mpr ⟨i, j, h1, h2, hcond⟩

private lemma length_cutToPerm (c : Fin 8 → Fin 5) (hc : IsValidCut c) :
    length (cutToPerm c hc) = cutWeight c := by
  let S := (Finset.univ : Finset (Fin 8 × Fin 4)).filter fun p ↦
    ((p.1.val < 4 ∧ p.2.val < 3) ∨ (4 ≤ p.1.val ∧ 2 ≤ p.2.val)) ∧ (c p.1).val ≤ p.2.val
  have hbij : length (cutToPerm c hc) = S.card := by
    unfold length
    symm
    refine Finset.card_bij (fun p _ ↦ (chainB p.2, chainA p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨_, hcond, hle⟩
      exact (mem_invSet_cutToPerm c hc _ _).mpr ⟨i, j, rfl, rfl, hcond, hle⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (chainA_inj heq.2) (chainB_inj heq.1)
    · intro ⟨a, b⟩ hab
      rcases (mem_invSet_cutToPerm c hc a b).mp hab with ⟨i, j, rfl, rfl, hcond, hle⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond, hle⟩, rfl⟩
  rw [hbij]
  have hsum : S.card = ∑ i : Fin 8,
      ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val).card := by
    have hprod : S = ((Finset.univ : Finset (Fin 8)).sigma fun i ↦
        (Finset.univ : Finset (Fin 4)).filter fun j : Fin 4 ↦
          ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val).map
        ⟨fun p ↦ (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp_all⟩ := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma]
      constructor
      · intro h; exact ⟨⟨i, j⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, h, heq⟩
        have h1 : a = i := congrArg Prod.fst heq
        have h2 : b = j := congrArg Prod.snd heq
        subst h1; subst h2; exact h
    rw [hprod, Finset.card_map, Finset.card_sigma]
  rw [hsum, Fin.sum_univ_eight]
  have hrow_lo : ∀ i : Fin 8, i.val < 4 → (c i).val ≤ 3 →
      ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val).card =
        3 - (c i).val := by
    intro i hi hci
    have hdec : ∀ v : Fin 5, v.val ≤ 3 →
        ((Finset.univ : Finset (Fin 4)).filter fun j ↦ j.val < 3 ∧ v.val ≤ j.val).card = 3 - v.val := by
      decide
    rw [← hdec (c i) hci]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hrow_hi : ∀ i : Fin 8, 4 ≤ i.val → 2 ≤ (c i).val →
      ((Finset.univ : Finset (Fin 4)).filter fun j ↦
        ((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val).card =
        4 - (c i).val := by
    intro i hi hci
    have hdec : ∀ v : Fin 5, 2 ≤ v.val →
        ((Finset.univ : Finset (Fin 4)).filter fun j ↦ 2 ≤ j.val ∧ v.val ≤ j.val).card = 4 - v.val := by
      decide
    rw [← hdec (c i) hci]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc0 : (c 0).val ≤ 3 := le_trans (hc.1 0 3 (by decide)) hc.2.1
  have hc1 : (c 1).val ≤ 3 := le_trans (hc.1 1 3 (by decide)) hc.2.1
  have hc2 : (c 2).val ≤ 3 := le_trans (hc.1 2 3 (by decide)) hc.2.1
  have hc3 : (c 3).val ≤ 3 := hc.2.1
  have hc4 : 2 ≤ (c 4).val := hc.2.2
  have hc5 : 2 ≤ (c 5).val := le_trans hc.2.2 (hc.1 4 5 (by decide))
  have hc6 : 2 ≤ (c 6).val := le_trans hc.2.2 (hc.1 4 6 (by decide))
  have hc7 : 2 ≤ (c 7).val := le_trans hc.2.2 (hc.1 4 7 (by decide))
  rw [hrow_lo 0 (by decide) hc0, hrow_lo 1 (by decide) hc1, hrow_lo 2 (by decide) hc2,
    hrow_lo 3 (by decide) hc3, hrow_hi 4 (by decide) hc4, hrow_hi 5 (by decide) hc5,
    hrow_hi 6 (by decide) hc6, hrow_hi 7 (by decide) hc7]
  rfl

/-- Every `u ≤ᵂ perm12` arises from a unique valid cut-tuple `c`. -/
private lemma exists_cut_of_weakLE {u : Perm (Fin 12)} (hu : u ≤ᵂ perm12) :
    ∃ (c : Fin 8 → Fin 5) (hc : IsValidCut c), u = cutToPerm c hc := by
  have hord_not : ∀ a b : Fin 12, a < b → (a, b) ∉ invSet perm12 → u.symm a < u.symm b := by
    intro a b hab hnot
    have hnotu : (a, b) ∉ invSet u := fun h ↦ hnot (hu h)
    rw [mem_invSet_mk] at hnotu
    exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnotu ⟨hab, hlt⟩)
      (u.symm.injective.ne (ne_of_lt hab))
  have hA_inc : ∀ i₁ i₂ : Fin 8, i₁ < i₂ → u.symm (chainA i₁) < u.symm (chainA i₂) := by
    intro i₁ i₂ h
    have hlt : chainA i₁ < chainA i₂ := by
      have : ∀ a b : Fin 8, a < b → chainA a < chainA b := by decide
      exact this i₁ i₂ h
    apply hord_not _ _ hlt
    rw [mem_invSet_perm12]
    rintro ⟨i, j, heq, _, _⟩
    exact absurd heq (chainA_ne_chainB i₁ j)
  have hB_inc : ∀ j₁ j₂ : Fin 4, j₁ < j₂ → u.symm (chainB j₁) < u.symm (chainB j₂) := by
    intro j₁ j₂ h
    have hlt : chainB j₁ < chainB j₂ := by
      have : ∀ a b : Fin 4, a < b → chainB a < chainB b := by decide
      exact this j₁ j₂ h
    apply hord_not _ _ hlt
    rw [mem_invSet_perm12]
    rintro ⟨i, j, _, heq, _⟩
    exact absurd heq.symm (chainA_ne_chainB i j₂)
  let c : Fin 8 → Fin 5 := fun i ↦
    ⟨(Finset.univ.filter fun j : Fin 4 ↦ u.symm (chainB j) < u.symm (chainA i)).card, by
      have hle : (Finset.univ.filter fun j : Fin 4 ↦ u.symm (chainB j) < u.symm (chainA i)).card ≤ 4 := by
        calc _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 4 := Fintype.card_fin 4
      omega⟩
  have hprefix : ∀ (i : Fin 8) (j : Fin 4),
      u.symm (chainB j) < u.symm (chainA i) ↔ j.val < (c i).val := by
    intro i j
    let T := (Finset.univ : Finset (Fin 4)).filter fun k ↦ u.symm (chainB k) < u.symm (chainA i)
    have hdown : ∀ k₁ k₂ : Fin 4, k₁ < k₂ → k₂ ∈ T → k₁ ∈ T := by
      intro k₁ k₂ hlt hk₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (hB_inc k₁ k₂ hlt) (Finset.mem_filter.mp hk₂).2⟩
    have hTeq : T = (Finset.univ : Finset (Fin 4)).filter fun k ↦ k.val < T.card := by
      have hTle : T.card ≤ 4 := by
        calc T.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 4 := Fintype.card_fin 4
      apply Finset.eq_of_subset_of_card_le _ (le_of_eq (card_fin_filter_lt T.card hTle))
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hsub : ((Finset.univ : Finset (Fin 4)).filter fun x ↦ x.val ≤ k.val) ⊆ T := by
        intro x hx
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hx).2 with heq | hlt
        · exact (Fin.ext heq : x = k) ▸ hk
        · exact hdown x k (Fin.lt_def.mpr hlt) hk
      have hc_le := Finset.card_le_card hsub
      rw [card_fin_filter_le k] at hc_le
      omega
    have hmem : j ∈ T ↔ j.val < T.card := by
      conv_lhs => rw [hTeq]
      simp
    simpa [T, c] using hmem
  have hc : IsValidCut c := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hle
      change (Finset.univ.filter fun j : Fin 4 ↦ u.symm (chainB j) < u.symm (chainA i₁)).card ≤
        (Finset.univ.filter fun j : Fin 4 ↦ u.symm (chainB j) < u.symm (chainA i₂)).card
      apply Finset.card_le_card
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (Finset.mem_filter.mp hj).2
      · exact lt_trans (Finset.mem_filter.mp hj).2 (hA_inc i₁ i₂ hlt)
    · have h67 : u.symm (chainA 3) < u.symm (chainB 3) := by
        apply hord_not (chainA 3) (chainB 3) (by decide)
        rw [mem_invSet_perm12]
        rintro ⟨i, j, heq, _, _⟩
        exact absurd heq (chainA_ne_chainB 3 j)
      have hnot := (hprefix 3 3).not.mp (lt_asymm h67)
      change ¬ 3 < (c 3).val at hnot
      omega
    · have h18 : u.symm (chainB 1) < u.symm (chainA 4) := by
        apply hord_not (chainB 1) (chainA 4) (by decide)
        rw [mem_invSet_perm12]
        rintro ⟨i, j, heq1, heq2, hcond⟩
        have hj : (1 : Fin 4) = j := chainB_inj heq1
        have hi : (4 : Fin 8) = i := chainA_inj heq2
        subst hj; subst hi
        rcases hcond with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      have hlt := (hprefix 4 1).mp h18
      change 1 < (c 4).val at hlt
      omega
  refine ⟨c, hc, invSet_inj ?_⟩
  ext ⟨a, b⟩
  rw [mem_invSet_cutToPerm]
  constructor
  · intro hab
    rcases (mem_invSet_perm12 a b).mp (hu hab) with ⟨i, j, rfl, rfl, hcond⟩
    refine ⟨i, j, rfl, rfl, hcond, ?_⟩
    have hlt := (mem_invSet_mk.mp hab).2
    have hnot := (hprefix i j).not.mp (lt_asymm hlt)
    omega
  · rintro ⟨i, j, rfl, rfl, hcond, hle⟩
    have hval_lt : chainB j < chainA i :=
      (mem_invSet_mk.mp ((mem_invSet_perm12 _ _).mpr ⟨i, j, rfl, rfl, hcond⟩)).1
    have hnot : ¬ u.symm (chainB j) < u.symm (chainA i) := (hprefix i j).not.mpr (by omega)
    have hne : u.symm (chainA i) ≠ u.symm (chainB j) := u.symm.injective.ne (ne_of_gt hval_lt)
    exact mem_invSet_mk.mpr ⟨hval_lt, lt_of_le_of_ne (not_lt.mp hnot) hne⟩

/-! ## Fast computable enumeration of the 330 valid cut-tuples and coefficient check -/

private structure CutTuple where
  c0 : Fin 5
  c1 : Fin 5
  c2 : Fin 5
  c3 : Fin 5
  c4 : Fin 5
  c5 : Fin 5
  c6 : Fin 5
  c7 : Fin 5
  deriving DecidableEq

private def tupleToFun (t : CutTuple) : Fin 8 → Fin 5
  | ⟨0, _⟩ => t.c0
  | ⟨1, _⟩ => t.c1
  | ⟨2, _⟩ => t.c2
  | ⟨3, _⟩ => t.c3
  | ⟨4, _⟩ => t.c4
  | ⟨5, _⟩ => t.c5
  | ⟨6, _⟩ => t.c6
  | ⟨7, _⟩ => t.c7

private def funToTuple (c : Fin 8 → Fin 5) : CutTuple :=
  ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7⟩

private def tupleWeight (t : CutTuple) : ℕ :=
  (3 - t.c0.val) + (3 - t.c1.val) + (3 - t.c2.val) + (3 - t.c3.val) +
  (4 - t.c4.val) + (4 - t.c5.val) + (4 - t.c6.val) + (4 - t.c7.val)

private def validLoList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 4).flatMap fun a0 ↦
    (List.finRange 4).flatMap fun a1 ↦
      if a0 ≤ a1 then
        (List.finRange 4).flatMap fun a2 ↦
          if a1 ≤ a2 then
            (List.finRange 4).flatMap fun a3 ↦
              if a2 ≤ a3 then [(a0.castSucc, a1.castSucc, a2.castSucc, a3.castSucc)] else []
          else []
      else []

private def validHiList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  ([2, 3, 4] : List (Fin 5)).flatMap fun b0 ↦
    ([2, 3, 4] : List (Fin 5)).flatMap fun b1 ↦
      if b0 ≤ b1 then
        ([2, 3, 4] : List (Fin 5)).flatMap fun b2 ↦
          if b1 ≤ b2 then
            ([2, 3, 4] : List (Fin 5)).flatMap fun b3 ↦
              if b2 ≤ b3 then [(b0, b1, b2, b3)] else []
          else []
      else []

private def validTupleList : List CutTuple :=
  validLoList.flatMap fun a ↦
    validHiList.flatMap fun b ↦
      if a.2.2.2 ≤ b.1 then [⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩] else []

private lemma validLoList_nodup : validLoList.Nodup := by decide

private lemma validHiList_nodup : validHiList.Nodup := by decide

private lemma validTupleList_nodup : validTupleList.Nodup := by
  unfold validTupleList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _; split_ifs <;> simp
    · exact validHiList_nodup.imp fun {b₁ b₂} hne t ht₁ ht₂ ↦ by
        dsimp only at ht₁ ht₂
        rcases b₁ with ⟨x0, x1, x2, x3⟩
        rcases b₂ with ⟨y0, y1, y2, y3⟩
        split_ifs at ht₁ ht₂ <;> simp_all
  · exact validLoList_nodup.imp fun {a₁ a₂} hne t ht₁ ht₂ ↦ by
      simp only [List.mem_flatMap] at ht₁ ht₂
      rcases ht₁ with ⟨b₁, _, h1⟩
      rcases ht₂ with ⟨b₂, _, h2⟩
      rcases a₁ with ⟨x0, x1, x2, x3⟩
      rcases a₂ with ⟨y0, y1, y2, y3⟩
      split_ifs at h1 h2 <;> simp_all

private lemma countWeight_eq (k : ℕ) :
    (validTupleList.filter fun t ↦ decide (tupleWeight t = k)).length =
      (validLoList.map fun a ↦
        (validHiList.filter fun b ↦
          decide (a.2.2.2 ≤ b.1 ∧
            tupleWeight ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩ = k)).length).sum := by
  unfold validTupleList
  rw [List.filter_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  rw [List.filter_flatMap, List.length_flatMap]
  have haux : ∀ l : List (Fin 5 × Fin 5 × Fin 5 × Fin 5),
      (l.map fun b ↦
        (List.filter (fun t ↦ decide (tupleWeight t = k))
          (if a.2.2.2 ≤ b.1 then [⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩] else [])).length).sum =
      (l.filter fun b ↦
        decide (a.2.2.2 ≤ b.1 ∧
          tupleWeight ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩ = k)).length := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases h1 : a.2.2.2 ≤ b.1 <;>
        by_cases h2 : tupleWeight ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2⟩ = k <;>
        simp [h1, h2, Nat.add_comm]
  exact haux validHiList

private lemma mem_validLoList (x0 x1 x2 x3 : Fin 5) :
    (x0, x1, x2, x3) ∈ validLoList ↔ x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3.val ≤ 3 := by
  have h : ∀ x0 x1 x2 x3 : Fin 5,
      decide ((x0, x1, x2, x3) ∈ validLoList) =
      decide (x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3.val ≤ 3) := by decide
  simpa only [decide_eq_decide] using h x0 x1 x2 x3

private lemma mem_validHiList (y0 y1 y2 y3 : Fin 5) :
    (y0, y1, y2, y3) ∈ validHiList ↔ 2 ≤ y0.val ∧ y0 ≤ y1 ∧ y1 ≤ y2 ∧ y2 ≤ y3 := by
  have h : ∀ y0 y1 y2 y3 : Fin 5,
      decide ((y0, y1, y2, y3) ∈ validHiList) =
      decide (2 ≤ y0.val ∧ y0 ≤ y1 ∧ y1 ≤ y2 ∧ y2 ≤ y3) := by decide
  simpa only [decide_eq_decide] using h y0 y1 y2 y3

/-- Stepwise monotonicity implies full monotonicity on `Fin 8`. -/
private lemma mono_fin8_of_step {f : Fin 8 → Fin 5}
    (h01 : f 0 ≤ f 1) (h12 : f 1 ≤ f 2) (h23 : f 2 ≤ f 3) (h34 : f 3 ≤ f 4)
    (h45 : f 4 ≤ f 5) (h56 : f 5 ≤ f 6) (h67 : f 6 ≤ f 7) :
    ∀ i j : Fin 8, i ≤ j → f i ≤ f j := by
  have hstep : ∀ (a : ℕ) (ha : a + 1 < 8), f ⟨a, by omega⟩ ≤ f ⟨a + 1, ha⟩ := by
    intro a ha
    match a with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | 4 => exact h45
    | 5 => exact h56
    | 6 => exact h67
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i ≤ j := hij
  clear hij
  induction j, hij' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact le_trans (ih (by omega)) (hstep k hj)

private lemma mem_validTupleList_iff (t : CutTuple) :
    t ∈ validTupleList ↔ IsValidCut (tupleToFun t) := by
  rcases t with ⟨x0, x1, x2, x3, y0, y1, y2, y3⟩
  have hmem : (⟨x0, x1, x2, x3, y0, y1, y2, y3⟩ : CutTuple) ∈ validTupleList ↔
      (x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3.val ≤ 3) ∧
      (2 ≤ y0.val ∧ y0 ≤ y1 ∧ y1 ≤ y2 ∧ y2 ≤ y3) ∧ x3 ≤ y0 := by
    unfold validTupleList
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨⟨a0, a1, a2, a3⟩, ha, ⟨b0, b1, b2, b3⟩, hb, hif⟩
      split_ifs at hif with hab
      · simp only [List.mem_singleton, CutTuple.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨(mem_validLoList _ _ _ _).mp ha, (mem_validHiList _ _ _ _).mp hb, hab⟩
      · simp at hif
    · rintro ⟨ha, hb, hxy⟩
      refine ⟨(x0, x1, x2, x3), (mem_validLoList _ _ _ _).mpr ha,
        (y0, y1, y2, y3), (mem_validHiList _ _ _ _).mpr hb, ?_⟩
      simp [hxy]
  rw [hmem]
  constructor
  · rintro ⟨⟨h01, h12, h23, h3⟩, ⟨h4, h45, h56, h67⟩, h34⟩
    exact ⟨mono_fin8_of_step h01 h12 h23 h34 h45 h56 h67, h3, h4⟩
  · intro ⟨hmono, h3, h4⟩
    exact ⟨⟨hmono 0 1 (by decide), hmono 1 2 (by decide), hmono 2 3 (by decide), h3⟩,
      ⟨h4, hmono 4 5 (by decide), hmono 5 6 (by decide), hmono 6 7 (by decide)⟩,
      hmono 3 4 (by decide)⟩

/-- Exact formula for every coefficient of `rankGenLower perm12` via `validTupleList`. -/
private lemma coeff_rankGenLower_perm12 (k : ℕ) :
    (rankGenLower perm12).coeff k =
      ((validTupleList.filter fun t ↦ decide (tupleWeight t = k)).length : ℤ) := by
  rw [coeff_rankGenLower]
  congr 1
  have hlen : (validTupleList.filter fun t ↦ decide (tupleWeight t = k)).length =
      (validTupleList.toFinset.filter fun t ↦ tupleWeight t = k).card := by
    rw [← List.toFinset_card_of_nodup (validTupleList_nodup.filter _)]
    apply congrArg Finset.card
    ext t
    simp
  rw [hlen]
  symm
  refine Finset.card_bij
    (fun t ht ↦ cutToPerm (tupleToFun t) ((mem_validTupleList_iff t).mp
      (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1))) ?_ ?_ ?_
  · intro t ht
    have hvalid := (mem_validTupleList_iff t).mp (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
    have hwt : tupleWeight t = k := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_filter, mem_lowerInterval]
    exact ⟨cutToPerm_weakLE _ hvalid, (length_cutToPerm _ hvalid).trans hwt⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have hv₁ := (mem_validTupleList_iff t₁).mp (List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1)
    have hv₂ := (mem_validTupleList_iff t₂).mp (List.mem_toFinset.mp (Finset.mem_filter.mp ht₂).1)
    have hinv := congrArg invSet heq
    have hfun : tupleToFun t₁ = tupleToFun t₂ := by
      funext i
      apply Fin.ext
      by_contra hne
      have hiff : ∀ j : Fin 4,
          (((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (tupleToFun t₁ i).val ≤ j.val) ↔
          (((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (tupleToFun t₂ i).val ≤ j.val) := by
        intro j
        have hm : (chainB j, chainA i) ∈ invSet (cutToPerm (tupleToFun t₁) hv₁) ↔
            (chainB j, chainA i) ∈ invSet (cutToPerm (tupleToFun t₂) hv₂) := by rw [hinv]
        rw [mem_invSet_cutToPerm, mem_invSet_cutToPerm] at hm
        have hsimpl : ∀ (c : Fin 8 → Fin 5),
            (∃ (i' : Fin 8) (j' : Fin 4), chainB j = chainB j' ∧ chainA i = chainA i' ∧
              ((i'.val < 4 ∧ j'.val < 3) ∨ (4 ≤ i'.val ∧ 2 ≤ j'.val)) ∧ (c i').val ≤ j'.val) ↔
            (((i.val < 4 ∧ j.val < 3) ∨ (4 ≤ i.val ∧ 2 ≤ j.val)) ∧ (c i).val ≤ j.val) := by
          intro c
          constructor
          · rintro ⟨i', j', h1, h2, hcond, hle⟩
            have hj : j = j' := chainB_inj h1
            have hi : i = i' := chainA_inj h2
            subst hj; subst hi; exact ⟨hcond, hle⟩
          · intro h; exact ⟨i, j, rfl, rfl, h.1, h.2⟩
        rw [hsimpl, hsimpl] at hm
        exact hm
      have hbounds : ∀ (c : Fin 8 → Fin 5), IsValidCut c →
          (i.val < 4 → (c i).val ≤ 3) ∧ (4 ≤ i.val → 2 ≤ (c i).val) := by
        intro c hc
        exact ⟨fun hi ↦ le_trans (hc.1 i 3 (Fin.le_def.mpr (by omega))) hc.2.1,
          fun hi ↦ le_trans hc.2.2 (hc.1 4 i (Fin.le_def.mpr hi))⟩
      have hb₁ := hbounds _ hv₁
      have hb₂ := hbounds _ hv₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hi : i.val < 4
        · have hjlt : (tupleToFun t₁ i).val < 3 := by have := hb₂.1 hi; omega
          have h := (hiff ⟨(tupleToFun t₁ i).val, by omega⟩).mp ⟨Or.inl ⟨hi, hjlt⟩, le_rfl⟩
          have : (tupleToFun t₂ i).val ≤ (tupleToFun t₁ i).val := h.2
          omega
        · have hjge : 2 ≤ (tupleToFun t₁ i).val := hb₁.2 (by omega)
          have hjlt : (tupleToFun t₁ i).val < 4 := by have := (tupleToFun t₂ i).isLt; omega
          have h := (hiff ⟨(tupleToFun t₁ i).val, hjlt⟩).mp ⟨Or.inr ⟨by omega, hjge⟩, le_rfl⟩
          have : (tupleToFun t₂ i).val ≤ (tupleToFun t₁ i).val := h.2
          omega
      · by_cases hi : i.val < 4
        · have hjlt : (tupleToFun t₂ i).val < 3 := by have := hb₁.1 hi; omega
          have h := (hiff ⟨(tupleToFun t₂ i).val, by omega⟩).mpr ⟨Or.inl ⟨hi, hjlt⟩, le_rfl⟩
          have : (tupleToFun t₁ i).val ≤ (tupleToFun t₂ i).val := h.2
          omega
        · have hjge : 2 ≤ (tupleToFun t₂ i).val := hb₂.2 (by omega)
          have hjlt : (tupleToFun t₂ i).val < 4 := by have := (tupleToFun t₁ i).isLt; omega
          have h := (hiff ⟨(tupleToFun t₂ i).val, hjlt⟩).mpr ⟨Or.inr ⟨by omega, hjge⟩, le_rfl⟩
          have : (tupleToFun t₁ i).val ≤ (tupleToFun t₂ i).val := h.2
          omega
    rcases t₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases t₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    have h0 : a0 = b0 := congrFun hfun 0
    have h1 : a1 = b1 := congrFun hfun 1
    have h2 : a2 = b2 := congrFun hfun 2
    have h3 : a3 = b3 := congrFun hfun 3
    have h4 : a4 = b4 := congrFun hfun 4
    have h5 : a5 = b5 := congrFun hfun 5
    have h6 : a6 = b6 := congrFun hfun 6
    have h7 : a7 = b7 := congrFun hfun 7
    subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
    rfl
  · intro u hu
    rw [Finset.mem_filter, mem_lowerInterval] at hu
    rcases exists_cut_of_weakLE hu.1 with ⟨c, hc, rfl⟩
    let t := funToTuple c
    have htf : tupleToFun t = c := by
      funext i; fin_cases i <;> rfl
    have ht_valid : IsValidCut (tupleToFun t) := htf.symm ▸ hc
    have hwt : tupleWeight t = k := by
      have hlen := length_cutToPerm c hc
      rw [← hu.2, hlen]
      rfl
    refine ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_validTupleList_iff t).mpr ht_valid), hwt⟩, ?_⟩
    exact invSet_inj (by
      ext ⟨a, b⟩
      rw [mem_invSet_cutToPerm, mem_invSet_cutToPerm, htf])

/-- Kernel-verified dip in `F(Λ_{perm12}, q)`: `[q^{10}] = 31`, `[q^{11}] = 30`, `[q^{12}] = 31`. -/
public lemma coeff_rankGenLower_perm12_10 : (rankGenLower perm12).coeff 10 = 31 := by
  rw [coeff_rankGenLower_perm12, countWeight_eq]; decide

public lemma coeff_rankGenLower_perm12_11 : (rankGenLower perm12).coeff 11 = 30 := by
  rw [coeff_rankGenLower_perm12, countWeight_eq]; decide

public lemma coeff_rankGenLower_perm12_12 : (rankGenLower perm12).coeff 12 = 31 := by
  rw [coeff_rankGenLower_perm12, countWeight_eq]; decide

/-- Ranks eight and twelve are reflected in degree twenty and have different sizes. -/
public theorem not_isRankSymmetric_perm12 : ¬ IsRankSymmetric perm12 := by
  have hd : (rankGenLower perm12).natDegree = 20 := by
    rw [natDegree_rankGenLower, length_perm12]
  have he : (rankGenLower perm12).coeff 8 = 26 := by
    rw [coeff_rankGenLower_perm12, countWeight_eq]
    decide
  intro h
  have hh := h 8 (by rw [hd]; decide)
  rw [hd, show 20 - 8 = 12 by decide, he, coeff_rankGenLower_perm12_12] at hh
  omega

/-- `F(Λ_{perm12}, q)` is **NOT** unimodal (`31 > 30 < 31` at degrees `10, 11, 12`). -/
public theorem not_unimodalPoly_rankGenLower_perm12 :
    ¬ UnimodalPoly (rankGenLower perm12) := by
  rintro ⟨m, hm, hinc, hdec⟩
  have hdeg : (rankGenLower perm12).natDegree = 20 := by
    rw [natDegree_rankGenLower, length_perm12]
  have h10 := coeff_rankGenLower_perm12_10
  have h11 := coeff_rankGenLower_perm12_11
  have h12 := coeff_rankGenLower_perm12_12
  by_cases hle : m ≤ 11
  · have := hdec hle (by omega : 11 ≤ 12) (by rw [hdeg]; omega)
    omega
  · have := hinc (by omega : 10 ≤ 11) (by omega : 11 ≤ m)
    omega

/-- **Certified refutation of `AllLowerIntervalUnimodalConjecture` at `n = 12`**:
not every lower weak Bruhat interval in `S_{12}` has a unimodal rank generating function. -/
public theorem not_allLowerIntervalUnimodalConjecture_12 :
    ¬ AllLowerIntervalUnimodalConjecture 12 :=
  fun h ↦ not_unimodalPoly_rankGenLower_perm12 (h perm12)

end WeakBruhat
