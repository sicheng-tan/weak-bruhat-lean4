/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily
public import WeakBruhat.RhoFamily

/-!
# Universal Separable-Core Spiral Invariance Theorem (`Σ(τ)` and `ρ(τ)`)

This file proves the **Universal Separable-Core Spiral Invariance Theorem**: for EVERY `k : ℕ`
and EVERY **separable** permutation `τ : Perm (Fin k)`, the generalized spiral permutation
$$\Sigma(\tau) = (2\tau(0)+1, \dots, 2\tau(k-1)+1,\; 0,\; 2\tau(k-1)+2, \dots, 2\tau(0)+2)
  \in \mathfrak{S}_{2k+1}$$
has the **EXACT SAME** refined `r`-slice rank generating function as `spiralPerm k = Σ(id_k)`:
$$\sum_{\substack{v \in \Lambda_{\Sigma(\tau)} \\ v^{-1}(0) = r}} q^{\ell(v)}
  = \mathrm{spiralTerm}\; k\; r \qquad (\forall r \le k),$$
and hence the exact same rank generating function
$$F(\Lambda_{\Sigma(\tau)}, q) = \prod_{j=1}^{k} [2j]_q.$$

### Proof Architecture (Dyck-Sum Invariance via `SeparatingTree`)
For any `τ : Perm (Fin k)` and any monotone cutoff function `c : Fin k → ℕ`, define the
Dyck-constrained lower/upper-interval generating polynomial:
$$\mathrm{dyckSum}(\tau, c) := \sum_{\substack{\alpha \in \Lambda_\tau,\; \beta \in \Lambda_{\tau w_0} \\ \forall i\, j,\; c(j) \le i \to \beta(j) < \alpha(i)}} q^{\ell(\alpha) + \ell(\beta)}.$$
1. `dyckSum_reversePerm_eq_dyckSum_one`: `dyckSum reversePerm c = dyckSum 1 c` (5-line inversion bijection).
2. `dyckSum_directSumPerm_eq_sum`: expresses `dyckSum (τ₁ ⊕ τ₂) c` purely in terms of
   `dyckSum τ₁ c₁` and `dyckSum τ₂ c₂` over monotone `c₁, c₂`; substituting IH reduces to `1 ⊕ 1 = 1`.
3. `dyckSum_skewSumPerm_eq_sum`: symmetrically expresses `dyckSum (τ₁ ⊖ τ₂) c` purely in terms of
   `dyckSum τ₁ c₁` and `dyckSum τ₂ c₂`; substituting IH reduces to `w₀ ⊖ w₀ = w₀`.
4. `dyckSum_eq_dyckSum_one_of_separable`: by induction on `SeparatingTree` (`exists_separatingTree`),
   `dyckSum τ c = dyckSum 1 c` for every separable `τ` and every monotone `c`.
5. Exact Dyck-mask decomposition of `Λ_{Σ(τ)}` immediately lifts `dyckSum` invariance to
   `rankGenLower_genSpiralPerm_posZero_eq`, `rankGenLower_genSpiralPerm`, Orbit #5 (`2635174`),
   and `genRhoPerm τ` (unifying BOTH Orbit #6 `3746152` and Orbit #7 `4627513` across all separable `τ`)!
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Self-contained shuffle & direct-split helpers on `Fin (a + b)` -/

/-- Exact position-threshold characterization of `S.orderIsoOfFin hS`:
`m ≤ (eS t).val ↔ (S.filter (fun x ↦ x.val < m)).card ≤ t.val`. -/
private lemma card_filter_lt_le_iff_le_orderIsoOfFin {n k : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) (m : ℕ) (t : Fin k) :
    (S.filter fun x ↦ x.val < m).card ≤ t.val ↔ m ≤ ((S.orderIsoOfFin hS) t).val := by
  let e := S.orderIsoOfFin hS
  let F := S.filter fun x ↦ x.val < m
  constructor
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hlt_e : (e t).val.val < m := hlt
    have hcard_F : F.card ≤ t.val := hcard
    have hinj : (Finset.univ.filter fun u : Fin k ↦ u.val ≤ t.val).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ (e u).val) ?_ ?_
      · intro u hu
        have hut : u ≤ t := Fin.le_def.mpr (Finset.mem_filter.mp hu).2
        have hle : (e u).val.val ≤ (e t).val.val := Fin.le_def.mpr (Subtype.coe_le_coe.mpr (e.monotone hut))
        exact Finset.mem_filter.mpr ⟨(e u).property, by dsimp; omega⟩
      · intro u₁ _ u₂ _ heq
        exact e.injective (Subtype.ext heq)
    have hcard_le : (Finset.univ.filter fun u : Fin k ↦ u.val ≤ t.val).card = t.val + 1 := by
      calc _ = (Finset.range (t.val + 1)).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := t.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro u hu; exact ⟨u.val, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2; omega), Fin.ext rfl⟩
        _ = t.val + 1 := Finset.card_range _
    omega
  · intro hle
    have hle_e : m ≤ (e t).val.val := hle
    have hcard_le : F.card ≤ (Finset.range t.val).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ if hx : x ∈ S then (e.symm ⟨x, hx⟩).val else 0) ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
        simp only [hxS, ↓reduceDIte]
        have hsub : (⟨x, hxS⟩ : {y // y ∈ S}) < e t :=
          Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (show x.val < (e t).val.val by
            have : x.val < m := hxlt; omega))
        have hlt := e.symm.strictMono hsub
        rw [OrderIso.symm_apply_apply] at hlt
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Fin.lt_def.mp hlt))
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : x₁ ∈ S := (Finset.mem_filter.mp hx₁).1
        have h2 : x₂ ∈ S := (Finset.mem_filter.mp hx₂).1
        simp only [h1, h2, ↓reduceDIte] at heq
        have hsub := e.symm.injective (Fin.ext heq)
        exact congrArg Subtype.val hsub
    rwa [Finset.card_range] at hcard_le

/-- Number of pairs `(i, j) ∈ S × Sᶜ` with `i < j` (cross-inversions of a shuffle). -/
private def shuffleCrossInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p ↦ p.1 < p.2).card

/-- Interleave `uHigh : Perm (Fin h)` on positions `S` (receiving large values `{l..l+h-1}`)
and `uLow : Perm (Fin l)` on positions `Sᶜ` (receiving small values `{0..l-1}`), directly on `Fin (l + h)`. -/
private noncomputable def splitShuffle {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)) : Perm (Fin (l + h)) :=
  have hSc : Sᶜ.card = l := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hS] at this; omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  { toFun := fun x ↦
      if hx : x ∈ S then
        ⟨l + (uHigh (eS.symm ⟨x, hx⟩)).val, by have := (uHigh (eS.symm ⟨x, hx⟩)).isLt; omega⟩
      else
        ⟨(uLow (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val,
          by have := (uLow (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).isLt; omega⟩
    invFun := fun y ↦
      if hy : y.val < l then
        (eSc (uLow.symm ⟨y.val, hy⟩)).val
      else
        (eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).val
    left_inv := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceDIte]
        have hnot : ¬ l + (uHigh (eS.symm ⟨x, hx⟩)).val < l := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : (⟨l + (uHigh (eS.symm ⟨x, hx⟩)).val - l,
            by have := (uHigh (eS.symm ⟨x, hx⟩)).isLt; omega⟩ : Fin h) =
            uHigh (eS.symm ⟨x, hx⟩) := Fin.ext (by dsimp; omega)
        rw [hidx, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      · simp only [hx, ↓reduceDIte]
        have hlt : (uLow (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val < l := Fin.isLt _
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨(uLow (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val, hlt⟩ : Fin l) =
            uLow (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩) := Fin.ext rfl
        rw [hidx, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
    right_inv := fun y ↦ by
      by_cases hy : y.val < l
      · simp only [hy, ↓reduceDIte]
        have hnot : (eSc (uLow.symm ⟨y.val, hy⟩)).val ∉ S :=
          Finset.mem_compl.mp (eSc (uLow.symm ⟨y.val, hy⟩)).property
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext
        change (uLow (eSc.symm ⟨(eSc (uLow.symm ⟨y.val, hy⟩)).val, Finset.mem_compl.mpr hnot⟩)).val = y.val
        have hsub : (⟨(eSc (uLow.symm ⟨y.val, hy⟩)).val, Finset.mem_compl.mpr hnot⟩ : {z // z ∈ Sᶜ}) =
            eSc (uLow.symm ⟨y.val, hy⟩) := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply, Equiv.apply_symm_apply]
      · simp only [hy, ↓reduceDIte]
        have hmem : (eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).val ∈ S :=
          (eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).property
        simp only [hmem, ↓reduceDIte]
        apply Fin.ext
        change l + (uHigh (eS.symm ⟨(eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).val, hmem⟩)).val = y.val
        have hsub : (⟨(eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).val, hmem⟩ : {z // z ∈ S}) =
            eS (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩) := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply, Equiv.apply_symm_apply]
        dsimp; omega }

private lemma splitShuffle_apply_of_mem {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)) {x : Fin (l + h)} (hx : x ∈ S) :
    (splitShuffle S hS uLow uHigh x).val = l + (uHigh ((S.orderIsoOfFin hS).symm ⟨x, hx⟩)).val := by
  unfold splitShuffle
  change (if hx' : x ∈ S then _ else _ : Fin (l + h)).val = _
  simp only [hx, ↓reduceDIte]

private lemma splitShuffle_apply_of_notMem {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (hSc : Sᶜ.card = l) (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)) {x : Fin (l + h)} (hx : x ∉ S) :
    (splitShuffle S hS uLow uHigh x).val =
      (uLow ((Sᶜ.orderIsoOfFin hSc).symm ⟨x, Finset.mem_compl.mpr hx⟩)).val := by
  unfold splitShuffle
  change (if hx' : x ∈ S then _ else _ : Fin (l + h)).val = _
  simp only [hx, ↓reduceDIte]

private lemma splitShuffle_symm_lt {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (hSc : Sᶜ.card = l) (uLow : Perm (Fin l)) (uHigh : Perm (Fin h))
    {y : Fin (l + h)} (hy : y.val < l) :
    (splitShuffle S hS uLow uHigh).symm y = ((Sᶜ.orderIsoOfFin hSc) (uLow.symm ⟨y.val, hy⟩)).val := by
  change (if hy' : y.val < l then _ else _) = _
  simp only [hy, ↓reduceDIte]

private lemma splitShuffle_symm_ge {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)) {y : Fin (l + h)} (hy : l ≤ y.val) :
    (splitShuffle S hS uLow uHigh).symm y =
      ((S.orderIsoOfFin hS) (uHigh.symm ⟨y.val - l, by have := y.isLt; omega⟩)).val := by
  change (if hy' : y.val < l then _ else _) = _
  have hnot : ¬ y.val < l := by omega
  simp only [hnot, ↓reduceDIte]

private lemma length_splitShuffle {l h : ℕ} (S : Finset (Fin (l + h))) (hS : S.card = h)
    (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)) :
    length (splitShuffle S hS uLow uHigh) = shuffleCrossInv S + length uLow + length uHigh := by
  have hSc : Sᶜ.card = l := by
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let π := splitShuffle S hS uLow uHigh
  let Icross := (invSet π).filter fun p ↦ p.1.val < l ∧ l ≤ p.2.val
  let Ihigh := (invSet π).filter fun p ↦ l ≤ p.1.val ∧ l ≤ p.2.val
  let Ilow := (invSet π).filter fun p ↦ p.1.val < l ∧ p.2.val < l
  have hpart : invSet π = Icross ∪ Ihigh ∪ Ilow := by
    ext ⟨x, y⟩
    simp only [Icross, Ihigh, Ilow, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hinv
      have hxy : x.val < y.val := (mem_invSet_mk.mp hinv).1
      by_cases hx : x.val < l
      · by_cases hy : y.val < l
        · exact Or.inr ⟨hinv, hx, hy⟩
        · exact Or.inl (Or.inl ⟨hinv, hx, by omega⟩)
      · exact Or.inl (Or.inr ⟨hinv, by omega, by omega⟩)
    · rintro ((⟨hinv, _⟩ | ⟨hinv, _⟩) | ⟨hinv, _⟩) <;> exact hinv
  have hd1 : Disjoint Icross Ihigh := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd2 : Disjoint (Icross ∪ Ihigh) Ilow := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := (Finset.mem_filter.mp h1).2.2; omega
    · have := (Finset.mem_filter.mp h1).2.2; omega
  have hc_cross : Icross.card = shuffleCrossInv S := by
    unfold shuffleCrossInv
    refine Finset.card_bij (fun p _ ↦ (π.symm p.2, π.symm p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      dsimp only at hx hy
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, (mem_invSet_mk.mp hinv).2⟩
      · rw [splitShuffle_symm_ge S hS uLow uHigh hy]; exact (eS _).property
      · rw [splitShuffle_symm_lt S hS hSc uLow uHigh hx]; exact (eSc _).property
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (π.symm.injective heq.2) (π.symm.injective heq.1)
    · intro ⟨i, j⟩ hij
      rcases Finset.mem_filter.mp hij with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hi, hj⟩
      let x : Fin (l + h) := ⟨(uLow (eSc.symm ⟨j, hj⟩)).val, by have := Fin.isLt (uLow (eSc.symm ⟨j, hj⟩)); omega⟩
      let y : Fin (l + h) := ⟨l + (uHigh (eS.symm ⟨i, hi⟩)).val, by have := Fin.isLt (uHigh (eS.symm ⟨i, hi⟩)); omega⟩
      have hxlt : x.val < l := by dsimp [x]; exact Fin.isLt _
      have hyge : l ≤ y.val := by dsimp [y]; omega
      have hsx : π.symm x = j := by
        rw [splitShuffle_symm_lt S hS hSc uLow uHigh hxlt]
        have : (⟨x.val, hxlt⟩ : Fin l) = uLow (eSc.symm ⟨j, hj⟩) := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      have hsy : π.symm y = i := by
        rw [splitShuffle_symm_ge S hS uLow uHigh hyge]
        have : (⟨y.val - l, by omega⟩ : Fin h) = uHigh (eS.symm ⟨i, hi⟩) := Fin.ext (by dsimp [y]; omega)
        rw [this, Equiv.symm_apply_apply, OrderIso.apply_symm_apply]
      refine ⟨(x, y), ?_, Prod.ext hsy hsx⟩
      simp only [Icross, Finset.mem_filter, mem_invSet_mk]
      exact ⟨⟨Fin.lt_def.mpr (by omega), by rw [hsx, hsy]; exact hlt⟩, hxlt, hyge⟩
  have hc_low : Ilow.card = length uLow := by
    unfold length; symm
    refine Finset.card_bij
      (fun p _ ↦ (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      simp only [Ilow, Finset.mem_filter, mem_invSet_mk]
      refine ⟨⟨Fin.lt_def.mpr h1, ?_⟩, i.isLt, j.isLt⟩
      rw [splitShuffle_symm_lt S hS hSc uLow uHigh j.isLt,
          splitShuffle_symm_lt S hS hSc uLow uHigh i.isLt]
      exact Subtype.coe_lt_coe.mpr (eSc.strictMono h2)
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      dsimp only at hx hy
      refine ⟨(⟨x.val, hx⟩, ⟨y.val, hy⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      rw [splitShuffle_symm_lt S hS hSc uLow uHigh hy,
          splitShuffle_symm_lt S hS hSc uLow uHigh hx] at h2
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr h1, eSc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp h2)⟩
  have hc_high : Ihigh.card = length uHigh := by
    unfold length; symm
    refine Finset.card_bij
      (fun p _ ↦ (⟨l + p.1.val, by omega⟩, ⟨l + p.2.val, by omega⟩)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      simp only [Ihigh, Finset.mem_filter, mem_invSet_mk]
      refine ⟨⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩, by omega, by omega⟩
      rw [splitShuffle_symm_ge S hS uLow uHigh (by dsimp; omega),
          splitShuffle_symm_ge S hS uLow uHigh (by dsimp; omega)]
      have hj' : (⟨l + j.val - l, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
      have hi' : (⟨l + i.val - l, by omega⟩ : Fin h) = i := Fin.ext (by dsimp; omega)
      rw [hj', hi']
      exact Subtype.coe_lt_coe.mpr (eS.strictMono h2)
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : l + i₁.val = l + i₂.val := congrArg Fin.val heq.1
      have h2 : l + j₁.val = l + j₂.val := congrArg Fin.val heq.2
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      exact Prod.ext hi hj
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hx, hy⟩
      dsimp only at hx hy
      refine ⟨(⟨x.val - l, by omega⟩, ⟨y.val - l, by omega⟩), ?_,
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      rw [splitShuffle_symm_ge S hS uLow uHigh hy,
          splitShuffle_symm_ge S hS uLow uHigh hx] at h2
      have hxy_val : x.val < y.val := h1
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), eS.lt_iff_lt.mp (Subtype.coe_lt_coe.mp h2)⟩
  show (invSet π).card = shuffleCrossInv S + length uLow + length uHigh
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hc_cross, hc_low, hc_high]
  omega

/-- Every permutation `u : Perm (Fin (l + h))` uniquely decomposes as `splitShuffle S hS uLow uHigh`. -/
private lemma exists_splitShuffle {l h : ℕ} (u : Perm (Fin (l + h))) :
    ∃ (S : Finset (Fin (l + h))) (hS : S.card = h) (uLow : Perm (Fin l)) (uHigh : Perm (Fin h)),
      u = splitShuffle S hS uLow uHigh := by
  let S : Finset (Fin (l + h)) := Finset.univ.filter fun x ↦ l ≤ (u x).val
  have hS : S.card = h := by
    calc S.card = ((Finset.univ : Finset (Fin (l + h))).filter fun y ↦ l ≤ y.val).card := by
          refine Finset.card_bij (fun x _ ↦ u x) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ heq; exact u.injective heq
          · intro y hy
            exact ⟨u.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩,
              u.apply_symm_apply y⟩
      _ = (Finset.range h).card := by
          refine Finset.card_bij (fun y _ ↦ y.val - l) ?_ ?_ ?_
          · intro y hy; rw [Finset.mem_range]; have := y.isLt; have := (Finset.mem_filter.mp hy).2; omega
          · intro y₁ hy₁ y₂ hy₂ heq
            have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
            exact Fin.ext (by omega)
          · intro a ha; rw [Finset.mem_range] at ha
            exact ⟨⟨l + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      _ = h := Finset.card_range h
  have hSc : Sᶜ.card = l := by
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let uHigh : Perm (Fin h) :=
    { toFun := fun i ↦ ⟨(u (eS i).val).val - l, by
        have := (u (eS i).val).isLt
        have hge : l ≤ (u (eS i).val).val := (Finset.mem_filter.mp (eS i).property).2
        omega⟩
      invFun := fun j ↦ eS.symm ⟨u.symm ⟨l + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun i ↦ by
        have hge : l ≤ (u (eS i).val).val := (Finset.mem_filter.mp (eS i).property).2
        have hval : (⟨l + ((u (eS i).val).val - l), by have := (u (eS i).val).isLt; omega⟩ : Fin (l + h)) =
            u (eS i).val := Fin.ext (by dsimp; omega)
        have hsub : (⟨u.symm ⟨l + ((u (eS i).val).val - l), by have := (u (eS i).val).isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ : {z // z ∈ S}) = eS i := by
          apply Subtype.ext; change u.symm _ = (eS i).val; rw [hval, u.symm_apply_apply]
        change eS.symm _ = i
        rw [hsub, OrderIso.symm_apply_apply]
      right_inv := fun j ↦ by
        simp only [OrderIso.apply_symm_apply, u.apply_symm_apply]
        exact Fin.ext (by dsimp; omega) }
  let uLow : Perm (Fin l) :=
    { toFun := fun i ↦ ⟨(u (eSc i).val).val, by
        have hnot : (eSc i).val ∉ S := Finset.mem_compl.mp (eSc i).property
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot⟩
      invFun := fun j ↦ eSc.symm ⟨u.symm ⟨j.val, by omega⟩,
        Finset.mem_compl.mpr (by simp [S, j.isLt])⟩
      left_inv := fun i ↦ by
        have hlt : (u (eSc i).val).val < l := by
          have hnot : (eSc i).val ∉ S := Finset.mem_compl.mp (eSc i).property
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
        have hsub : (⟨u.symm ⟨(u (eSc i).val).val, by omega⟩,
            Finset.mem_compl.mpr (by simp [S, hlt])⟩ : {z // z ∈ Sᶜ}) = eSc i := by
          apply Subtype.ext
          change u.symm _ = (eSc i).val
          have hfin : (⟨(u (eSc i).val).val, by omega⟩ : Fin (l + h)) = u (eSc i).val := Fin.ext rfl
          rw [hfin, u.symm_apply_apply]
        change eSc.symm _ = i
        rw [hsub, OrderIso.symm_apply_apply]
      right_inv := fun j ↦ by
        simp only [OrderIso.apply_symm_apply, u.apply_symm_apply] }
  refine ⟨S, hS, uLow, uHigh, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · rw [splitShuffle_apply_of_mem S hS uLow uHigh hx]
    have hge : l ≤ (u x).val := (Finset.mem_filter.mp hx).2
    change (u x).val = l + ((u (eS (eS.symm ⟨x, hx⟩)).val).val - l)
    rw [OrderIso.apply_symm_apply]; dsimp only; omega
  · rw [splitShuffle_apply_of_notMem S hS hSc uLow uHigh hx]
    change (u x).val = (u (eSc (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val).val
    rw [OrderIso.apply_symm_apply]

private lemma splitShuffle_injective {l h : ℕ}
    {S₁ S₂ : Finset (Fin (l + h))} {hS₁ : S₁.card = h} {hS₂ : S₂.card = h}
    {uL₁ uL₂ : Perm (Fin l)} {uH₁ uH₂ : Perm (Fin h)}
    (heq : splitShuffle S₁ hS₁ uL₁ uH₁ = splitShuffle S₂ hS₂ uL₂ uH₂) :
    S₁ = S₂ ∧ uL₁ = uL₂ ∧ uH₁ = uH₂ := by
  have hSc₁ : S₁ᶜ.card = l := by
    have := Finset.card_add_card_compl S₁; rw [Fintype.card_fin, hS₁] at this; omega
  have hSc₂ : S₂ᶜ.card = l := by
    have := Finset.card_add_card_compl S₂; rw [Fintype.card_fin, hS₂] at this; omega
  have hSeq : S₁ = S₂ := by
    ext x
    have hx := congrArg (fun f : Perm (Fin (l + h)) ↦ (f x).val) heq
    by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂
    · simp [h1, h2]
    · rw [splitShuffle_apply_of_mem S₁ hS₁ uL₁ uH₁ h1,
          splitShuffle_apply_of_notMem S₂ hS₂ hSc₂ uL₂ uH₂ h2] at hx
      have := Fin.isLt (uL₂ ((S₂ᶜ.orderIsoOfFin hSc₂).symm ⟨x, Finset.mem_compl.mpr h2⟩)); omega
    · rw [splitShuffle_apply_of_notMem S₁ hS₁ hSc₁ uL₁ uH₁ h1,
          splitShuffle_apply_of_mem S₂ hS₂ uL₂ uH₂ h2] at hx
      have := Fin.isLt (uL₁ ((S₁ᶜ.orderIsoOfFin hSc₁).symm ⟨x, Finset.mem_compl.mpr h1⟩)); omega
    · simp [h1, h2]
  subst hSeq
  refine ⟨rfl, ?_, ?_⟩
  · ext i
    let x := (S₁ᶜ.orderIsoOfFin hSc₁ i).val
    have hx : x ∉ S₁ := Finset.mem_compl.mp (S₁ᶜ.orderIsoOfFin hSc₁ i).property
    have hval := congrArg (fun f : Perm (Fin (l + h)) ↦ (f x).val) heq
    rw [splitShuffle_apply_of_notMem S₁ hS₁ hSc₁ uL₁ uH₁ hx,
        splitShuffle_apply_of_notMem S₁ hS₁ hSc₁ uL₂ uH₂ hx] at hval
    have hsub : (⟨x, Finset.mem_compl.mpr hx⟩ : {z // z ∈ S₁ᶜ}) = S₁ᶜ.orderIsoOfFin hSc₁ i :=
      Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply] at hval
    exact hval
  · ext i
    let x := (S₁.orderIsoOfFin hS₁ i).val
    have hx : x ∈ S₁ := (S₁.orderIsoOfFin hS₁ i).property
    have hval := congrArg (fun f : Perm (Fin (l + h)) ↦ (f x).val) heq
    rw [splitShuffle_apply_of_mem S₁ hS₁ uL₁ uH₁ hx,
        splitShuffle_apply_of_mem S₁ hS₁ uL₂ uH₂ hx] at hval
    have hsub : (⟨x, hx⟩ : {z // z ∈ S₁}) = S₁.orderIsoOfFin hS₁ i := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply] at hval
    omega

/-- Weak-order characterization of `splitShuffle` below `(directSumPerm τ₁ τ₂) * reversePerm`. -/
private lemma splitShuffle_weakLE_directSum_mul_rev {a b : ℕ}
    (S : Finset (Fin (a + b))) (hS : S.card = b)
    (uLow τ₁ : Perm (Fin a)) (uHigh τ₂ : Perm (Fin b)) :
    splitShuffle S hS uLow uHigh ≤ᵂ directSumPerm τ₁ τ₂ * reversePerm ↔
      uLow ≤ᵂ τ₁ * reversePerm ∧ uHigh ≤ᵂ τ₂ * reversePerm := by
  have hSc : Sᶜ.card = a := by
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  -- First compute `invSet (directSumPerm τ₁ τ₂ * reversePerm)`:
  have hinv_target : ∀ x y : Fin (a + b),
      (x, y) ∈ invSet (directSumPerm τ₁ τ₂ * reversePerm) ↔
        x < y ∧
          ((x.val < a ∧ a ≤ y.val) ∨
           (∃ (hx : x.val < a) (hy : y.val < a),
             (⟨x.val, hx⟩, ⟨y.val, hy⟩) ∈ invSet (τ₁ * reversePerm)) ∨
           (∃ (_ : a ≤ x.val) (_ : a ≤ y.val),
             (⟨x.val - a, by have := x.isLt; omega⟩, ⟨y.val - a, by have := y.isLt; omega⟩) ∈
               invSet (τ₂ * reversePerm))) := by
    intro x y
    rw [mem_invSet_mk]
    have hsymm : ∀ z : Fin (a + b),
        ((directSumPerm τ₁ τ₂ * reversePerm).symm z).val =
          if hz : z.val < a then b + ((τ₁ * reversePerm).symm ⟨z.val, hz⟩).val
          else ((τ₂ * reversePerm).symm ⟨z.val - a, by have := z.isLt; omega⟩).val := by
      intro z
      change (reversePerm ((directSumPerm τ₁ τ₂).symm z)).val = _
      rw [reversePerm_apply, Fin.val_rev, directSumPerm_symm]
      by_cases hz : z.val < a
      · simp only [hz, ↓reduceDIte]
        have hz' : z = Fin.castAdd b ⟨z.val, hz⟩ := Fin.ext rfl
        conv_lhs => rw [hz', directSumPerm_castAdd]
        change a + b - ((τ₁.symm ⟨z.val, hz⟩).val + 1) =
          b + (reversePerm (τ₁.symm ⟨z.val, hz⟩)).val
        rw [reversePerm_apply, Fin.val_rev]
        have := (τ₁.symm ⟨z.val, hz⟩).isLt; omega
      · simp only [hz, ↓reduceDIte]
        have hz' : z = Fin.natAdd a ⟨z.val - a, by have := z.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hz', directSumPerm_natAdd]
        change a + b - (a + (τ₂.symm ⟨z.val - a, by have := z.isLt; omega⟩).val + 1) =
          (reversePerm (τ₂.symm ⟨z.val - a, by have := z.isLt; omega⟩)).val
        rw [reversePerm_apply, Fin.val_rev]
        have := (τ₂.symm ⟨z.val - a, by have := z.isLt; omega⟩).isLt; omega
    constructor
    · rintro ⟨hxy, hpos⟩
      refine ⟨hxy, ?_⟩
      have hlt := Fin.lt_def.mp hxy
      have hplt := Fin.lt_def.mp hpos
      rw [hsymm y, hsymm x] at hplt
      by_cases hx : x.val < a
      · by_cases hy : y.val < a
        · right; left; refine ⟨hx, hy, ?_⟩
          simp only [hx, hy, ↓reduceDIte] at hplt
          exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hlt, Fin.lt_def.mpr (by omega)⟩
        · exact Or.inl ⟨hx, by omega⟩
      · right; right; refine ⟨by omega, by omega, ?_⟩
        have hy : ¬ y.val < a := by omega
        simp only [hx, hy, ↓reduceDIte] at hplt
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr hplt⟩
    · rintro ⟨hxy, hcond⟩
      refine ⟨hxy, ?_⟩
      rw [Fin.lt_def, hsymm y, hsymm x]
      rcases hcond with ⟨hx, hy⟩ | ⟨hx, hy, h1⟩ | ⟨hx, hy, h2⟩
      · have hny : ¬ y.val < a := by omega
        simp only [hx, hny, ↓reduceDIte]
        have := ((τ₂ * reversePerm).symm ⟨y.val - a, by have := y.isLt; omega⟩).isLt; omega
      · simp only [hx, hy, ↓reduceDIte]
        have := Fin.lt_def.mp (mem_invSet_mk.mp h1).2; omega
      · have hnx : ¬ x.val < a := by omega
        have hny : ¬ y.val < a := by omega
        simp only [hnx, hny, ↓reduceDIte]
        exact Fin.lt_def.mp (mem_invSet_mk.mp h2).2
  constructor
  · intro h
    refine ⟨fun ⟨i, j⟩ hij ↦ ?_, fun ⟨i, j⟩ hij ↦ ?_⟩
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) ∈ invSet (splitShuffle S hS uLow uHigh) := by
        rw [mem_invSet_mk, splitShuffle_symm_lt S hS hSc uLow uHigh j.isLt,
            splitShuffle_symm_lt S hS hSc uLow uHigh i.isLt]
        exact ⟨Fin.lt_def.mpr h1, Subtype.coe_lt_coe.mpr (eSc.strictMono h2)⟩
      have hmem' := (hinv_target _ _).mp (h hmem)
      rcases hmem'.2 with ⟨_, hge⟩ | ⟨_, _, h1'⟩ | ⟨hge, _, _⟩
      · dsimp at hge; omega
      · exact h1'
      · dsimp at hge; omega
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (⟨a + i.val, by omega⟩, ⟨a + j.val, by omega⟩) ∈ invSet (splitShuffle S hS uLow uHigh) := by
        rw [mem_invSet_mk, splitShuffle_symm_ge S hS uLow uHigh (by dsimp; omega),
            splitShuffle_symm_ge S hS uLow uHigh (by dsimp; omega)]
        have hi' : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨a + j.val - a, by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
        rw [hi', hj']
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), Subtype.coe_lt_coe.mpr (eS.strictMono h2)⟩
      have hmem' := (hinv_target _ _).mp (h hmem)
      rcases hmem'.2 with ⟨hlt, _⟩ | ⟨hlt, _, _⟩ | ⟨_, _, h2'⟩
      · dsimp at hlt; omega
      · dsimp at hlt; omega
      · have heq : (⟨a + i.val - a, by omega⟩, ⟨a + j.val - a, by omega⟩) = (i, j) :=
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        rwa [heq] at h2'
  · rintro ⟨h1, h2⟩ ⟨x, y⟩ hxy
    rcases mem_invSet_mk.mp hxy with ⟨hlt, hpos⟩
    rw [hinv_target]
    refine ⟨hlt, ?_⟩
    have hlt' := Fin.lt_def.mp hlt
    by_cases hx : x.val < a
    · by_cases hy : y.val < a
      · right; left; refine ⟨hx, hy, h1 ?_⟩
        rw [splitShuffle_symm_lt S hS hSc uLow uHigh hy,
            splitShuffle_symm_lt S hS hSc uLow uHigh hx] at hpos
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hlt', eSc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hpos)⟩
      · exact Or.inl ⟨hx, by omega⟩
    · right; right; refine ⟨by omega, by omega, h2 ?_⟩
      rw [splitShuffle_symm_ge S hS uLow uHigh (by omega),
          splitShuffle_symm_ge S hS uLow uHigh (by omega)] at hpos
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega),
        eS.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hpos)⟩

/-- Weak-order characterization of `splitShuffle` below `skewSumPerm τ₁ τ₂` (putting `τ₁` on `S`
with values `≥ b`, and `τ₂` on `Sᶜ` with values `< b`, directly on `Fin (a + b)`!). -/
private lemma splitShuffle_weakLE_skewSumPerm {a b : ℕ}
    (S : Finset (Fin (b + a))) (hS : S.card = a)
    (uLow τ₂ : Perm (Fin b)) (uHigh τ₁ : Perm (Fin a)) :
    castPerm (Nat.add_comm b a) (splitShuffle S hS uLow uHigh) ≤ᵂ skewSumPerm τ₁ τ₂ ↔
      uHigh ≤ᵂ τ₁ ∧ uLow ≤ᵂ τ₂ := by
  have hSc : Sᶜ.card = b := by
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  have hcast_symm : ∀ z : Fin (a + b),
      ((castPerm (Nat.add_comm b a) (splitShuffle S hS uLow uHigh)).symm z).val =
        ((splitShuffle S hS uLow uHigh).symm (finCongr (Nat.add_comm a b) z)).val := by
    intro z
    change (finCongr (Nat.add_comm b a) ((splitShuffle S hS uLow uHigh).symm (finCongr (Nat.add_comm b a).symm z))).val = _
    simp
  have hinv_skew : ∀ x y : Fin (a + b),
      (x, y) ∈ invSet (skewSumPerm τ₁ τ₂) ↔
        x < y ∧
          ((x.val < b ∧ b ≤ y.val) ∨
           (∃ (hx : x.val < b) (hy : y.val < b),
             (⟨x.val, hx⟩, ⟨y.val, hy⟩) ∈ invSet τ₂) ∨
           (∃ (_ : b ≤ x.val) (_ : b ≤ y.val),
             (⟨x.val - b, by have := x.isLt; omega⟩, ⟨y.val - b, by have := y.isLt; omega⟩) ∈ invSet τ₁)) := by
    intro x y
    rw [mem_invSet_mk]
    have hsymm : ∀ z : Fin (a + b),
        ((skewSumPerm τ₁ τ₂).symm z).val =
          if hz : z.val < b then a + (τ₂.symm ⟨z.val, hz⟩).val
          else (τ₁.symm ⟨z.val - b, by have := z.isLt; omega⟩).val := by
      intro z
      by_cases hz : z.val < b
      · simp only [hz, ↓reduceDIte]
        have hz' : z = finCongr (Nat.add_comm b a) (Fin.castAdd a ⟨z.val, hz⟩) := Fin.ext (by simp)
        conv_lhs => rw [hz', skewSumPerm_symm_castAdd]
        simp
      · simp only [hz, ↓reduceDIte]
        have hz' : z = finCongr (Nat.add_comm b a) (Fin.natAdd b ⟨z.val - b, by have := z.isLt; omega⟩) :=
          Fin.ext (by simp; omega)
        conv_lhs => rw [hz', skewSumPerm_symm_natAdd]
        simp
    constructor
    · rintro ⟨hxy, hpos⟩
      refine ⟨hxy, ?_⟩
      have hlt := Fin.lt_def.mp hxy; have hplt := Fin.lt_def.mp hpos
      rw [hsymm y, hsymm x] at hplt
      by_cases hx : x.val < b
      · by_cases hy : y.val < b
        · right; left; refine ⟨hx, hy, ?_⟩
          simp only [hx, hy, ↓reduceDIte] at hplt
          exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hlt, Fin.lt_def.mpr (by omega)⟩
        · exact Or.inl ⟨hx, by omega⟩
      · right; right; refine ⟨by omega, by omega, ?_⟩
        have hny : ¬ y.val < b := by omega
        simp only [hx, hny, ↓reduceDIte] at hplt
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr hplt⟩
    · rintro ⟨hxy, hcond⟩
      refine ⟨hxy, ?_⟩
      rw [Fin.lt_def, hsymm y, hsymm x]
      rcases hcond with ⟨hx, hy⟩ | ⟨hx, hy, h2⟩ | ⟨hx, hy, h1⟩
      · have hny : ¬ y.val < b := by omega
        simp only [hx, hny, ↓reduceDIte]
        have := (τ₁.symm ⟨y.val - b, by have := y.isLt; omega⟩).isLt; omega
      · simp only [hx, hy, ↓reduceDIte]
        have := Fin.lt_def.mp (mem_invSet_mk.mp h2).2; omega
      · have hnx : ¬ x.val < b := by omega
        have hny : ¬ y.val < b := by omega
        simp only [hnx, hny, ↓reduceDIte]
        exact Fin.lt_def.mp (mem_invSet_mk.mp h1).2
  constructor
  · intro h
    refine ⟨fun ⟨i, j⟩ hij ↦ ?_, fun ⟨i, j⟩ hij ↦ ?_⟩
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (⟨b + i.val, by omega⟩, ⟨b + j.val, by omega⟩) ∈
          invSet (castPerm (Nat.add_comm b a) (splitShuffle S hS uLow uHigh)) := by
        rw [mem_invSet_mk]
        refine ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_⟩
        rw [hcast_symm, hcast_symm,
            splitShuffle_symm_ge S hS uLow uHigh (by simp),
            splitShuffle_symm_ge S hS uLow uHigh (by simp)]
        have hj' : (⟨(finCongr (Nat.add_comm a b) ⟨b + j.val, by omega⟩).val - b, by simp⟩ : Fin a) = j :=
          Fin.ext (by simp)
        have hi' : (⟨(finCongr (Nat.add_comm a b) ⟨b + i.val, by omega⟩).val - b, by simp⟩ : Fin a) = i :=
          Fin.ext (by simp)
        rw [hj', hi']
        exact Fin.lt_def.mp (Subtype.coe_lt_coe.mpr (eS.strictMono h2))
      have hmem' := (hinv_skew _ _).mp (h hmem)
      rcases hmem'.2 with ⟨hlt, _⟩ | ⟨hlt, _, _⟩ | ⟨_, _, h1'⟩
      · dsimp at hlt; omega
      · dsimp at hlt; omega
      · have heq : (⟨b + i.val - b, by omega⟩, ⟨b + j.val - b, by omega⟩) = (i, j) :=
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        rwa [heq] at h1'
    · rcases mem_invSet_mk.mp hij with ⟨h1, h2⟩
      have hmem : (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) ∈
          invSet (castPerm (Nat.add_comm b a) (splitShuffle S hS uLow uHigh)) := by
        rw [mem_invSet_mk]
        refine ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr ?_⟩
        rw [hcast_symm, hcast_symm,
            splitShuffle_symm_lt S hS hSc uLow uHigh (by simp [j.isLt]),
            splitShuffle_symm_lt S hS hSc uLow uHigh (by simp [i.isLt])]
        exact Fin.lt_def.mp (Subtype.coe_lt_coe.mpr (eSc.strictMono h2))
      have hmem' := (hinv_skew _ _).mp (h hmem)
      rcases hmem'.2 with ⟨_, hge⟩ | ⟨_, _, h2'⟩ | ⟨hge, _, _⟩
      · dsimp at hge; omega
      · exact h2'
      · dsimp at hge; omega
  · rintro ⟨h1, h2⟩ ⟨x, y⟩ hxy
    rcases mem_invSet_mk.mp hxy with ⟨hlt, hpos⟩
    rw [hinv_skew]
    refine ⟨hlt, ?_⟩
    have hlt' := Fin.lt_def.mp hlt
    have hplt := Fin.lt_def.mp hpos
    rw [hcast_symm, hcast_symm] at hplt
    by_cases hx : x.val < b
    · by_cases hy : y.val < b
      · right; left; refine ⟨hx, hy, h2 ?_⟩
        rw [splitShuffle_symm_lt S hS hSc uLow uHigh (by simp [hy]),
            splitShuffle_symm_lt S hS hSc uLow uHigh (by simp [hx])] at hplt
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hlt', eSc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.lt_def.mpr hplt))⟩
      · exact Or.inl ⟨hx, by omega⟩
    · right; right; refine ⟨by omega, by omega, h1 ?_⟩
      rw [splitShuffle_symm_ge S hS uLow uHigh (by simp; omega),
          splitShuffle_symm_ge S hS uLow uHigh (by simp; omega)] at hplt
      exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega),
        eS.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.lt_def.mpr hplt))⟩

/-! ## Section 2: `dyckSum` and Universal Invariance over Separable Permutations -/

private lemma castPerm_castPerm {m n : ℕ} (h : m = n) (p : Perm (Fin m)) :
    castPerm h.symm (castPerm h p) = p := by
  subst h; rfl

open Classical in
/-- Dyck-constrained generating polynomial over `(α, β) ∈ Λ_τ × Λ_{τ w₀}`:
$$\mathrm{dyckSum}(\tau, c) = \sum_{\substack{\alpha \in \Lambda_\tau,\; \beta \in \Lambda_{\tau w_0} \\ \forall i\, j,\; c(j) \le i \to \beta(j) < \alpha(i)}} X^{\ell(\alpha) + \ell(\beta)}.$$ -/
public noncomputable def dyckSum {k : ℕ} (τ : Perm (Fin k)) (c : Fin k → ℕ) : Polynomial ℤ :=
  ∑ p ∈ (lowerInterval τ ×ˢ lowerInterval (τ * reversePerm)).filter (fun p ↦
    ∀ (i j : Fin k), c j ≤ i.val → (p.2 j).val < (p.1 i).val),
    (Polynomial.X : Polynomial ℤ) ^ (length p.1 + length p.2)

/-- `dyckSum` is invariant under `castPerm`. -/
private lemma dyckSum_castPerm {m n : ℕ} (h : m = n) (τ : Perm (Fin m)) (c : Fin n → ℕ) :
    dyckSum (castPerm h τ) c = dyckSum τ (fun i ↦ c (finCongr h i)) := by
  subst h
  rfl

/-- Base duality: `dyckSum reversePerm c = dyckSum 1 c` for EVERY monotone `c : Fin k → ℕ`! -/
public theorem dyckSum_reversePerm_eq_dyckSum_one {k : ℕ} {c : Fin k → ℕ} (hc : Monotone c) :
    dyckSum (reversePerm : Perm (Fin k)) c = dyckSum (1 : Perm (Fin k)) c := by
  classical
  unfold dyckSum
  have hrev_one : (reversePerm : Perm (Fin k)) * reversePerm = 1 := reversePerm_mul_self
  have hone_rev : (1 : Perm (Fin k)) * reversePerm = reversePerm := one_mul _
  rw [hrev_one, hone_rev]
  refine Finset.sum_nbij' (fun p ↦ (p.2, p.1⁻¹)) (fun q ↦ (q.2⁻¹, q.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨_, hβ⟩
    have hβ1 : β = 1 := by
      have hsub : invSet β ⊆ invSet (1 : Perm (Fin k)) := mem_lowerInterval.mp hβ
      rw [invSet_one, Finset.subset_empty] at hsub
      exact invSet_inj (hsub.trans invSet_one.symm)
    subst hβ1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr (weakLE_refl 1),
      mem_lowerInterval.mpr (weakLE_reversePerm _)⟩, ?_⟩
    intro i j hcj
    simp only [Equiv.Perm.one_apply]
    by_contra hge
    have hle : c j ≤ (α⁻¹ j).val := by omega
    have hcontra := hcond (α⁻¹ j) j hle
    have happ : α (α⁻¹ j) = j := Equiv.apply_symm_apply α j
    simp only [Equiv.Perm.one_apply, happ] at hcontra
    omega
  · rintro ⟨α, β⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨hα, _⟩
    have hα1 : α = 1 := by
      have hsub : invSet α ⊆ invSet (1 : Perm (Fin k)) := mem_lowerInterval.mp hα
      rw [invSet_one, Finset.subset_empty] at hsub
      exact invSet_inj (hsub.trans invSet_one.symm)
    subst hα1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr (weakLE_reversePerm _),
      mem_lowerInterval.mpr (weakLE_refl 1)⟩, ?_⟩
    intro i j hcj
    simp only [Equiv.Perm.one_apply]
    by_contra hge
    have hxj : β⁻¹ i ≤ j := Fin.le_def.mpr (by omega)
    have hcx : c (β⁻¹ i) ≤ i.val := le_trans (hc hxj) hcj
    have hcontra := hcond i (β⁻¹ i) hcx
    have happ : β (β⁻¹ i) = i := Equiv.apply_symm_apply β i
    simp only [Equiv.Perm.one_apply, happ] at hcontra
    omega
  · rintro ⟨α, β⟩ _; simp
  · rintro ⟨α, β⟩ _; simp
  · rintro ⟨α, β⟩ _
    simp [length_inv, add_comm]

/-- Direct-sum decomposition of `dyckSum`:
`dyckSum (directSumPerm τ₁ τ₂) c` depends on `(τ₁, τ₂)` ONLY through `dyckSum τ₁ c₁` and
`dyckSum τ₂ c₂` for monotone sub-cutoffs `c₁, c₂`! -/
private theorem dyckSum_directSumPerm_eq_sum {a b : ℕ}
    (τ₁ : Perm (Fin a)) (τ₂ : Perm (Fin b)) (c : Fin (a + b) → ℕ) :
    dyckSum (directSumPerm τ₁ τ₂) c =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (a + b)))).filter
          (fun S ↦ S.card = b ∧ ∀ j ∈ S, a ≤ c j),
        (Polynomial.X : Polynomial ℤ) ^ shuffleCrossInv S *
          (if hS : S.card = b then
            dyckSum τ₁ (fun r : Fin a ↦
              min (c (Sᶜ.orderIsoOfFin (by
                have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega) r).val) a) *
            dyckSum τ₂ (fun t : Fin b ↦ c (S.orderIsoOfFin hS t).val - a)
          else 0) := by
  classical
  -- Group `(α, β)` by `S := {j | a ≤ (β j).val}` (with `S.card = b` and `∀ j ∈ S, a ≤ c j`)!
  let T := (lowerInterval (directSumPerm τ₁ τ₂) ×ˢ
      lowerInterval (directSumPerm τ₁ τ₂ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin (a + b)), c j ≤ i.val → (p.2 j).val < (p.1 i).val
  let Sset := (Finset.univ : Finset (Finset (Fin (a + b)))).filter
    fun S ↦ S.card = b ∧ ∀ j ∈ S, a ≤ c j
  have hmaps : ∀ p ∈ T, (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ (p.2 j).val) ∈ Sset := by
    rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨hα, _⟩
    rcases exists_directSumPerm_of_weakLE (mem_lowerInterval.mp hα) with ⟨α₁, α₂, _, _, rfl⟩
    rcases exists_splitShuffle (l := a) (h := b) β with ⟨S, hS, β₁, β₂, rfl⟩
    have hSc : Sᶜ.card = a := by
      have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
    have hSeq : (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ (splitShuffle S hS β₁ β₂ j).val) = S := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ S
      · rw [splitShuffle_apply_of_mem S hS β₁ β₂ hj]; simp [hj]
      · rw [splitShuffle_apply_of_notMem S hS hSc β₁ β₂ hj]
        have := Fin.isLt (β₁ ((Sᶜ.orderIsoOfFin hSc).symm ⟨j, Finset.mem_compl.mpr hj⟩)); simp [hj]
    rw [hSeq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, fun j hj ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let i : Fin (a + b) := Fin.castAdd b ⟨c j, hlt⟩
    have hcontra := hcond i j (by simp [i])
    rw [splitShuffle_apply_of_mem S hS β₁ β₂ hj] at hcontra
    have hαi : (directSumPerm α₁ α₂ i).val < a := by
      simp only [i, directSumPerm_castAdd, Fin.val_castAdd]; exact Fin.isLt _
    dsimp only at hcontra; omega
  change ∑ p ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + length p.2) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hSm ↦ ?_
  rcases (Finset.mem_filter.mp hSm).2 with ⟨hS, hSc_ge⟩
  have hSc : Sᶜ.card = a := by
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
  simp only [hS, ↓reduceDIte]
  let eS := S.orderIsoOfFin hS
  let eSc := Sᶜ.orderIsoOfFin hSc
  let c₁ : Fin a → ℕ := fun r ↦ min (c (eSc r).val) a
  let c₂ : Fin b → ℕ := fun t ↦ c (eS t).val - a
  -- Expand RHS `X^(crossInv S) * dyckSum τ₁ c₁ * dyckSum τ₂ c₂` as a product sum over `D₁ ×ˢ D₂`!
  let D₁ := (lowerInterval τ₁ ×ˢ lowerInterval (τ₁ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin a), c₁ j ≤ i.val → (p.2 j).val < (p.1 i).val
  let D₂ := (lowerInterval τ₂ ×ˢ lowerInterval (τ₂ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin b), c₂ j ≤ i.val → (p.2 j).val < (p.1 i).val
  change _ = (Polynomial.X : Polynomial ℤ) ^ shuffleCrossInv S *
      ((∑ p ∈ D₁, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + length p.2)) *
       (∑ q ∈ D₂, (Polynomial.X : Polynomial ℤ) ^ (length q.1 + length q.2)))
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  symm
  refine Finset.sum_bij
    (fun pq _ ↦ (directSumPerm pq.1.1 pq.2.1, splitShuffle S hS pq.1.2 pq.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ hpq
    rcases Finset.mem_product.mp hpq with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1m, h1c⟩
    rcases Finset.mem_product.mp h1m with ⟨hα₁, hβ₁⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2m, h2c⟩
    rcases Finset.mem_product.mp h2m with ⟨hα₂, hβ₂⟩
    have hα_low : directSumPerm α₁ α₂ ∈ lowerInterval (directSumPerm τ₁ τ₂) :=
      mem_lowerInterval.mpr (directSumPerm_weakLE_directSumPerm.mpr
        ⟨mem_lowerInterval.mp hα₁, mem_lowerInterval.mp hα₂⟩)
    have hβ_low : splitShuffle S hS β₁ β₂ ∈ lowerInterval (directSumPerm τ₁ τ₂ * reversePerm) :=
      mem_lowerInterval.mpr ((splitShuffle_weakLE_directSum_mul_rev S hS β₁ τ₁ β₂ τ₂).mpr
        ⟨mem_lowerInterval.mp hβ₁, mem_lowerInterval.mp hβ₂⟩)
    have hSeq : (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ (splitShuffle S hS β₁ β₂ j).val) = S := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ S
      · rw [splitShuffle_apply_of_mem S hS β₁ β₂ hj]; simp [hj]
      · rw [splitShuffle_apply_of_notMem S hS hSc β₁ β₂ hj]
        have := Fin.isLt (β₁ ((Sᶜ.orderIsoOfFin hSc).symm ⟨j, Finset.mem_compl.mpr hj⟩)); simp [hj]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα_low, hβ_low⟩, ?_⟩, hSeq⟩
    intro i j hcj
    by_cases hj : j ∈ S
    · rw [splitShuffle_apply_of_mem S hS β₁ β₂ hj]
      have hcj_ge : a ≤ c j := hSc_ge j hj
      have hi_ge : a ≤ i.val := by omega
      have hi' : i = Fin.natAdd a ⟨i.val - a, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi', directSumPerm_natAdd, Fin.val_natAdd]
      have hsub := h2c ⟨i.val - a, by have := i.isLt; omega⟩ (eS.symm ⟨j, hj⟩) (by
        dsimp only [c₂]; rw [OrderIso.apply_symm_apply]; dsimp; omega)
      exact Nat.add_lt_add_left hsub a
    · rw [splitShuffle_apply_of_notMem S hS hSc β₁ β₂ hj]
      by_cases hi : i.val < a
      · have hi' : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hi', directSumPerm_castAdd, Fin.val_castAdd]
        exact h1c ⟨i.val, hi⟩ (eSc.symm ⟨j, Finset.mem_compl.mpr hj⟩) (by
          dsimp only [c₁]; rw [OrderIso.apply_symm_apply]; dsimp; omega)
      · have hi' : i = Fin.natAdd a ⟨i.val - a, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi', directSumPerm_natAdd, Fin.val_natAdd]
        have := Fin.isLt (β₁ ((Sᶜ.orderIsoOfFin hSc).symm ⟨j, Finset.mem_compl.mpr hj⟩)); omega
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ _ ⟨⟨α₁', β₁'⟩, ⟨α₂', β₂'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hα₁ : α₁ = α₁' := by
      ext i; have := congrArg (fun f : Perm (Fin (a + b)) ↦ (f (Fin.castAdd b i)).val) heq.1
      simpa using this
    have hα₂ : α₂ = α₂' := by
      ext j; have := congrArg (fun f : Perm (Fin (a + b)) ↦ (f (Fin.natAdd a j)).val) heq.1
      simp only [directSumPerm_natAdd, Fin.val_natAdd] at this; omega
    rcases splitShuffle_injective heq.2 with ⟨_, hβ₁, hβ₂⟩
    exact Prod.ext (Prod.ext hα₁ hβ₁) (Prod.ext hα₂ hβ₂)
  · rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hSf⟩
    rcases Finset.mem_filter.mp hpT with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨hα, hβ⟩
    rcases exists_directSumPerm_of_weakLE (mem_lowerInterval.mp hα) with ⟨α₁, α₂, hα₁, hα₂, rfl⟩
    rcases exists_splitShuffle (l := a) (h := b) β with ⟨S', hS', β₁, β₂, rfl⟩
    have hSc' : S'ᶜ.card = a := by
      have := Finset.card_add_card_compl S'; rw [Fintype.card_fin, hS'] at this; omega
    have hS'eq : S = S' := by
      rw [← hSf]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ S'
      · rw [splitShuffle_apply_of_mem S' hS' β₁ β₂ hj]; simp [hj]
      · rw [splitShuffle_apply_of_notMem S' hS' hSc' β₁ β₂ hj]
        have := Fin.isLt (β₁ ((S'ᶜ.orderIsoOfFin hSc').symm ⟨j, Finset.mem_compl.mpr hj⟩)); simp [hj]
    obtain rfl : S = S' := hS'eq
    have hβ_le := (splitShuffle_weakLE_directSum_mul_rev S hS' β₁ τ₁ β₂ τ₂).mp (mem_lowerInterval.mp hβ)
    refine ⟨((α₁, β₁), (α₂, β₂)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_lowerInterval.mpr hα₁, mem_lowerInterval.mpr hβ_le.1⟩, fun i j hcj ↦ ?_⟩
      let x := (eSc j).val
      have hx : x ∉ S := Finset.mem_compl.mp (eSc j).property
      have hcx : c x ≤ i.val := by
        dsimp only [c₁, x] at hcj ⊢; have := i.isLt; omega
      have h := hcond (Fin.castAdd b i) x hcx
      rw [directSumPerm_castAdd, Fin.val_castAdd,
          splitShuffle_apply_of_notMem S hS hSc β₁ β₂ hx] at h
      have hsub : (⟨x, Finset.mem_compl.mpr hx⟩ : {z // z ∈ Sᶜ}) = eSc j := Subtype.ext rfl
      rwa [hsub, OrderIso.symm_apply_apply] at h
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_lowerInterval.mpr hα₂, mem_lowerInterval.mpr hβ_le.2⟩, fun i j hcj ↦ ?_⟩
      let x := (eS j).val
      have hx : x ∈ S := (eS j).property
      have hcx : c x ≤ (Fin.natAdd a i).val := by
        dsimp only [c₂, x] at hcj ⊢; have := hSc_ge x hx; dsimp only [x] at this; simp; omega
      have h := hcond (Fin.natAdd a i) x hcx
      rw [directSumPerm_natAdd, Fin.val_natAdd,
          splitShuffle_apply_of_mem S hS β₁ β₂ hx] at h
      have hsub : (⟨x, hx⟩ : {z // z ∈ S}) = eS j := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply] at h
      exact Nat.lt_of_add_lt_add_left h
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ _
    rw [length_directSumPerm, length_splitShuffle]
    simp only [pow_add]; ring

/-- Skew-sum decomposition of `dyckSum`:
`dyckSum (skewSumPerm τ₁ τ₂) c` depends on `(τ₁, τ₂)` ONLY through `dyckSum τ₁ c₁` and
`dyckSum τ₂ c₂` for monotone sub-cutoffs `c₁, c₂`! -/
private theorem dyckSum_skewSumPerm_eq_sum {a b : ℕ}
    (τ₁ : Perm (Fin a)) (τ₂ : Perm (Fin b)) (c : Fin (a + b) → ℕ) :
    dyckSum (skewSumPerm τ₁ τ₂) c =
      ∑ R ∈ (Finset.univ : Finset (Finset (Fin (b + a)))).filter
          (fun R ↦ R.card = a ∧ ∀ (j : Fin (a + b)), b ≤ j.val → ∀ i : Fin (b + a), i ∉ R → i.val < c j),
        (Polynomial.X : Polynomial ℤ) ^ shuffleCrossInv R *
          dyckSum τ₁ (fun j' : Fin a ↦ (R.filter fun x ↦ x.val < c ⟨b + j'.val, by omega⟩).card) *
          dyckSum τ₂ (fun j' : Fin b ↦ (Rᶜ.filter fun x ↦ x.val < c ⟨j'.val, by omega⟩).card) := by
  classical
  -- First note `(skewSumPerm τ₁ τ₂) * reversePerm = castPerm (add_comm b a) (directSumPerm (τ₂ * w₀) (τ₁ * w₀))`!
  have hskew_rev : skewSumPerm τ₁ τ₂ * reversePerm =
      castPerm (Nat.add_comm b a) (directSumPerm (τ₂ * reversePerm) (τ₁ * reversePerm)) := by
    ext i
    change (skewSumPerm τ₁ τ₂ (reversePerm i)).val =
      (finCongr (Nat.add_comm b a) (directSumPerm (τ₂ * reversePerm) (τ₁ * reversePerm)
        (finCongr (Nat.add_comm b a).symm i))).val
    rw [reversePerm_apply]
    by_cases hi : i.val < b
    · have hirev : i.rev = Fin.natAdd a ⟨b - 1 - i.val, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hfi : (finCongr (Nat.add_comm b a).symm i) = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext (by simp)
      rw [hirev, skewSumPerm_natAdd, hfi, directSumPerm_castAdd]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Equiv.Perm.mul_apply, reversePerm_apply]
      congr 2; ext; simp [Fin.val_rev]; omega
    · have hirev : i.rev = Fin.castAdd b ⟨a + b - 1 - i.val, by have := i.isLt; omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hfi : (finCongr (Nat.add_comm b a).symm i) = Fin.natAdd b ⟨i.val - b, by have := i.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hirev, skewSumPerm_castAdd, hfi, directSumPerm_natAdd]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Equiv.Perm.mul_apply, reversePerm_apply]
      apply congrArg (b + ·); apply congrArg Fin.val; apply congrArg τ₁
      ext; simp [Fin.val_rev]; omega
  -- Helper: weak order below `castPerm h π` iff `castPerm h.symm u ≤ᵂ π`:
  have hcast_le : ∀ {m n : ℕ} (h : m = n) (u π : Perm (Fin n)),
      u ≤ᵂ π ↔ castPerm h.symm u ≤ᵂ castPerm h.symm π := by
    intro m n h; subst h; simp
  let T := (lowerInterval (skewSumPerm τ₁ τ₂) ×ˢ
      lowerInterval (skewSumPerm τ₁ τ₂ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin (a + b)), c j ≤ i.val → (p.2 j).val < (p.1 i).val
  let Rset := (Finset.univ : Finset (Finset (Fin (b + a)))).filter
    fun R ↦ R.card = a ∧ ∀ (j : Fin (a + b)), b ≤ j.val → ∀ i : Fin (b + a), i ∉ R → i.val < c j
  let getR (p : Perm (Fin (a + b)) × Perm (Fin (a + b))) : Finset (Fin (b + a)) :=
    Finset.univ.filter fun i : Fin (b + a) ↦ b ≤ (castPerm (Nat.add_comm a b) p.1 i).val
  have hmaps : ∀ p ∈ T, getR p ∈ Rset := by
    rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨_, hβ⟩
    rw [hskew_rev] at hβ
    have hβ' : castPerm (Nat.add_comm a b) β ≤ᵂ directSumPerm (τ₂ * reversePerm) (τ₁ * reversePerm) := by
      have h1 := (hcast_le (Nat.add_comm b a) β _).mp (mem_lowerInterval.mp hβ)
      rwa [castPerm_castPerm] at h1
    rcases exists_directSumPerm_of_weakLE hβ' with ⟨β₂, β₁, _, _, hβeq⟩
    rcases exists_splitShuffle (l := b) (h := a) (castPerm (Nat.add_comm a b) α) with ⟨R, hR, α₂, α₁, hαeq⟩
    have hRc : Rᶜ.card = b := by
      have := Finset.card_add_card_compl R; rw [Fintype.card_fin, hR] at this; omega
    have hReq : getR (α, β) = R := by
      ext i; simp only [getR, hαeq, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ R
      · rw [splitShuffle_apply_of_mem R hR α₂ α₁ hi]; simp [hi]
      · rw [splitShuffle_apply_of_notMem R hR hRc α₂ α₁ hi]
        have := Fin.isLt (α₂ ((Rᶜ.orderIsoOfFin hRc).symm ⟨i, Finset.mem_compl.mpr hi⟩)); simp [hi]
    rw [hReq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR, fun j hj i hi ↦ ?_⟩
    by_contra hge
    have hcj : c j ≤ (finCongr (Nat.add_comm b a) i).val := by simp; omega
    have hcontra := hcond (finCongr (Nat.add_comm b a) i) j hcj
    have hαi : (α (finCongr (Nat.add_comm b a) i)).val < b := by
      have h1 : (castPerm (Nat.add_comm a b) α i).val = (α (finCongr (Nat.add_comm b a) i)).val := by
        simp [castPerm_apply]
      rw [← h1, hαeq, splitShuffle_apply_of_notMem R hR hRc α₂ α₁ hi]
      exact Fin.isLt _
    have hβj : b ≤ (β j).val := by
      have h1 : (castPerm (Nat.add_comm a b) β (finCongr (Nat.add_comm a b) j)).val = (β j).val := by
        simp [castPerm_apply]
      rw [← h1, hβeq]
      have hj' : finCongr (Nat.add_comm a b) j = Fin.natAdd b ⟨j.val - b, by have := j.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hj', directSumPerm_natAdd, Fin.val_natAdd]; omega
    dsimp only at hcontra; omega
  change ∑ p ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + length p.2) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun R hRm ↦ ?_
  rcases (Finset.mem_filter.mp hRm).2 with ⟨hR, hR_lt⟩
  have hRc : Rᶜ.card = b := by
    have := Finset.card_add_card_compl R; rw [Fintype.card_fin, hR] at this; omega
  let eR := R.orderIsoOfFin hR
  let eRc := Rᶜ.orderIsoOfFin hRc
  let c₁ : Fin a → ℕ := fun j' ↦ (R.filter fun x ↦ x.val < c ⟨b + j'.val, by omega⟩).card
  let c₂ : Fin b → ℕ := fun j' ↦ (Rᶜ.filter fun x ↦ x.val < c ⟨j'.val, by omega⟩).card
  let D₁ := (lowerInterval τ₁ ×ˢ lowerInterval (τ₁ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin a), c₁ j ≤ i.val → (p.2 j).val < (p.1 i).val
  let D₂ := (lowerInterval τ₂ ×ˢ lowerInterval (τ₂ * reversePerm)).filter fun p ↦
    ∀ (i j : Fin b), c₂ j ≤ i.val → (p.2 j).val < (p.1 i).val
  change _ = (Polynomial.X : Polynomial ℤ) ^ shuffleCrossInv R *
      (∑ p ∈ D₁, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + length p.2)) *
      (∑ q ∈ D₂, (Polynomial.X : Polynomial ℤ) ^ (length q.1 + length q.2))
  rw [mul_assoc, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  symm
  refine Finset.sum_bij
    (fun pq _ ↦ (castPerm (Nat.add_comm b a) (splitShuffle R hR pq.2.1 pq.1.1),
                 castPerm (Nat.add_comm b a) (directSumPerm pq.2.2 pq.1.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ hpq
    rcases Finset.mem_product.mp hpq with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1m, h1c⟩
    rcases Finset.mem_product.mp h1m with ⟨hα₁, hβ₁⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2m, h2c⟩
    rcases Finset.mem_product.mp h2m with ⟨hα₂, hβ₂⟩
    have hα_low : castPerm (Nat.add_comm b a) (splitShuffle R hR α₂ α₁) ∈ lowerInterval (skewSumPerm τ₁ τ₂) :=
      mem_lowerInterval.mpr ((splitShuffle_weakLE_skewSumPerm R hR α₂ τ₂ α₁ τ₁).mpr
        ⟨mem_lowerInterval.mp hα₁, mem_lowerInterval.mp hα₂⟩)
    have hβ_low : castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) ∈
        lowerInterval (skewSumPerm τ₁ τ₂ * reversePerm) := by
      rw [mem_lowerInterval, hskew_rev, hcast_le (Nat.add_comm b a), castPerm_castPerm, castPerm_castPerm]
      exact directSumPerm_weakLE_directSumPerm.mpr
        ⟨mem_lowerInterval.mp hβ₂, mem_lowerInterval.mp hβ₁⟩
    have hReq : getR (castPerm (Nat.add_comm b a) (splitShuffle R hR α₂ α₁),
        castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁)) = R := by
      ext i; simp only [getR, Finset.mem_filter, Finset.mem_univ, true_and, castPerm_castPerm]
      by_cases hi : i ∈ R
      · rw [splitShuffle_apply_of_mem R hR α₂ α₁ hi]; simp [hi]
      · rw [splitShuffle_apply_of_notMem R hR hRc α₂ α₁ hi]
        have := Fin.isLt (α₂ ((Rᶜ.orderIsoOfFin hRc).symm ⟨i, Finset.mem_compl.mpr hi⟩)); simp [hi]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα_low, hβ_low⟩, ?_⟩, hReq⟩
    intro i j hcj
    let i' : Fin (b + a) := finCongr (Nat.add_comm a b) i
    have hαval : (castPerm (Nat.add_comm b a) (splitShuffle R hR α₂ α₁) i).val =
        (splitShuffle R hR α₂ α₁ i').val := by simp [castPerm_apply, i']
    rw [hαval]
    by_cases hj : j.val < b
    · have hβval : (castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) j).val = (β₂ ⟨j.val, hj⟩).val := by
        have hj' : finCongr (Nat.add_comm a b) j = Fin.castAdd a ⟨j.val, hj⟩ := Fin.ext (by simp)
        simp only [castPerm_apply, hj', directSumPerm_castAdd, Fin.val_castAdd]
      rw [hβval]
      by_cases hi' : i' ∈ R
      · rw [splitShuffle_apply_of_mem R hR α₂ α₁ hi']; have := Fin.isLt (β₂ ⟨j.val, hj⟩); omega
      · rw [splitShuffle_apply_of_notMem R hR hRc α₂ α₁ hi']
        have hle_c2 : c₂ ⟨j.val, hj⟩ ≤ (eRc.symm ⟨i', Finset.mem_compl.mpr hi'⟩).val := by
          rw [card_filter_lt_le_iff_le_orderIsoOfFin Rᶜ hRc, OrderIso.apply_symm_apply]
          have hj_eq : (⟨j.val, by omega⟩ : Fin (a + b)) = j := Fin.ext rfl
          simpa [i', hj_eq] using hcj
        exact h2c _ _ hle_c2
    · have hβval : (castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) j).val =
          b + (β₁ ⟨j.val - b, by have := j.isLt; omega⟩).val := by
        have hj' : finCongr (Nat.add_comm a b) j = Fin.natAdd b ⟨j.val - b, by have := j.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [castPerm_apply, hj', directSumPerm_natAdd, Fin.val_natAdd]
      rw [hβval]
      have hi' : i' ∈ R := by
        by_contra hnot
        have := hR_lt j (by omega) i' hnot
        have : i'.val = i.val := by simp [i']
        omega
      rw [splitShuffle_apply_of_mem R hR α₂ α₁ hi']
      have hle_c1 : c₁ ⟨j.val - b, by have := j.isLt; omega⟩ ≤ (eR.symm ⟨i', hi'⟩).val := by
        rw [card_filter_lt_le_iff_le_orderIsoOfFin R hR, OrderIso.apply_symm_apply]
        have hj_eq : (⟨b + (j.val - b), by have := j.isLt; omega⟩ : Fin (a + b)) = j :=
          Fin.ext (by dsimp; omega)
        simpa [i', hj_eq] using hcj
      have h1 := h1c _ _ hle_c1; dsimp only [eR] at h1; omega
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ _ ⟨⟨α₁', β₁'⟩, ⟨α₂', β₂'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hshuf : splitShuffle R hR α₂ α₁ = splitShuffle R hR α₂' α₁' := by
      have := congrArg (castPerm (Nat.add_comm a b)) heq.1
      rwa [castPerm_castPerm, castPerm_castPerm] at this
    have hdir : directSumPerm β₂ β₁ = directSumPerm β₂' β₁' := by
      have := congrArg (castPerm (Nat.add_comm a b)) heq.2
      rwa [castPerm_castPerm, castPerm_castPerm] at this
    rcases splitShuffle_injective hshuf with ⟨_, hα₂, hα₁⟩
    have hβ₂ : β₂ = β₂' := by
      ext i; have := congrArg (fun f : Perm (Fin (b + a)) ↦ (f (Fin.castAdd a i)).val) hdir
      simpa using this
    have hβ₁ : β₁ = β₁' := by
      ext j; have := congrArg (fun f : Perm (Fin (b + a)) ↦ (f (Fin.natAdd b j)).val) hdir
      simp only [directSumPerm_natAdd, Fin.val_natAdd] at this; omega
    exact Prod.ext (Prod.ext hα₁ hβ₁) (Prod.ext hα₂ hβ₂)
  · rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hRf⟩
    rcases Finset.mem_filter.mp hpT with ⟨hmem, hcond⟩
    rcases Finset.mem_product.mp hmem with ⟨hα, hβ⟩
    rw [hskew_rev] at hβ
    have hβ' : castPerm (Nat.add_comm a b) β ≤ᵂ directSumPerm (τ₂ * reversePerm) (τ₁ * reversePerm) := by
      have h1 := (hcast_le (Nat.add_comm b a) β _).mp (mem_lowerInterval.mp hβ)
      rwa [castPerm_castPerm] at h1
    rcases exists_directSumPerm_of_weakLE hβ' with ⟨β₂, β₁, hβ₂, hβ₁, hβeq⟩
    rcases exists_splitShuffle (l := b) (h := a) (castPerm (Nat.add_comm a b) α) with ⟨R', hR', α₂, α₁, hαeq⟩
    have hRc' : R'ᶜ.card = b := by
      have := Finset.card_add_card_compl R'; rw [Fintype.card_fin, hR'] at this; omega
    have hR'eq : R = R' := by
      rw [← hRf]; ext i; simp only [getR, hαeq, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ R'
      · rw [splitShuffle_apply_of_mem R' hR' α₂ α₁ hi]; simp [hi]
      · rw [splitShuffle_apply_of_notMem R' hR' hRc' α₂ α₁ hi]
        have := Fin.isLt (α₂ ((R'ᶜ.orderIsoOfFin hRc').symm ⟨i, Finset.mem_compl.mpr hi⟩)); simp [hi]
    obtain rfl : R = R' := hR'eq
    have hα_back : castPerm (Nat.add_comm b a) (splitShuffle R hR' α₂ α₁) = α := by
      rw [← hαeq, castPerm_castPerm]
    have hβ_back : castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) = β := by
      rw [← hβeq, castPerm_castPerm]
    have hα_le := (splitShuffle_weakLE_skewSumPerm R hR' α₂ τ₂ α₁ τ₁).mp (hα_back ▸ mem_lowerInterval.mp hα)
    refine ⟨((α₁, β₁), (α₂, β₂)), Finset.mem_product.mpr ⟨?_, ?_⟩, Prod.ext hα_back hβ_back⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_lowerInterval.mpr hα_le.1, mem_lowerInterval.mpr hβ₁⟩, fun i j hcj ↦ ?_⟩
      let x : Fin (b + a) := (eR i).val
      have hx : x ∈ R := (eR i).property
      have hcx : c ⟨b + j.val, by omega⟩ ≤ (finCongr (Nat.add_comm b a) x).val := by
        simp only [finCongr_apply, Fin.val_cast]
        exact (card_filter_lt_le_iff_le_orderIsoOfFin R hR _ i).mp hcj
      have h := hcond (finCongr (Nat.add_comm b a) x) ⟨b + j.val, by omega⟩ hcx
      rw [← hα_back, ← hβ_back] at h
      have hαx : (castPerm (Nat.add_comm b a) (splitShuffle R hR' α₂ α₁) (finCongr (Nat.add_comm b a) x)).val =
          b + (α₁ i).val := by
        have hstep : (castPerm (Nat.add_comm b a) (splitShuffle R hR' α₂ α₁) (finCongr (Nat.add_comm b a) x)).val =
            (splitShuffle R hR' α₂ α₁ x).val := by simp [castPerm_apply]
        rw [hstep, splitShuffle_apply_of_mem R hR' α₂ α₁ hx]
        have hsub : (⟨x, hx⟩ : {z // z ∈ R}) = eR i := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
      have hβj : (castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) ⟨b + j.val, by omega⟩).val =
          b + (β₁ j).val := by
        have hj' : finCongr (Nat.add_comm a b) ⟨b + j.val, by omega⟩ = Fin.natAdd b j := Fin.ext (by simp)
        simp only [castPerm_apply, hj', directSumPerm_natAdd, Fin.val_natAdd]
      rw [hαx, hβj] at h
      exact Nat.lt_of_add_lt_add_left h
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_lowerInterval.mpr hα_le.2, mem_lowerInterval.mpr hβ₂⟩, fun i j hcj ↦ ?_⟩
      let x : Fin (b + a) := (eRc i).val
      have hx : x ∉ R := Finset.mem_compl.mp (eRc i).property
      have hcx : c ⟨j.val, by omega⟩ ≤ (finCongr (Nat.add_comm b a) x).val := by
        simp only [finCongr_apply, Fin.val_cast]
        exact (card_filter_lt_le_iff_le_orderIsoOfFin Rᶜ hRc _ i).mp hcj
      have h := hcond (finCongr (Nat.add_comm b a) x) ⟨j.val, by omega⟩ hcx
      rw [← hα_back, ← hβ_back] at h
      have hαx : (castPerm (Nat.add_comm b a) (splitShuffle R hR' α₂ α₁) (finCongr (Nat.add_comm b a) x)).val =
          (α₂ i).val := by
        have hstep : (castPerm (Nat.add_comm b a) (splitShuffle R hR' α₂ α₁) (finCongr (Nat.add_comm b a) x)).val =
            (splitShuffle R hR' α₂ α₁ x).val := by simp [castPerm_apply]
        rw [hstep, splitShuffle_apply_of_notMem R hR' hRc α₂ α₁ hx]
        have hsub : (⟨x, Finset.mem_compl.mpr hx⟩ : {z // z ∈ Rᶜ}) = eRc i := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
      have hβj : (castPerm (Nat.add_comm b a) (directSumPerm β₂ β₁) ⟨j.val, by omega⟩).val =
          (β₂ j).val := by
        have hj' : finCongr (Nat.add_comm a b) ⟨j.val, by omega⟩ = Fin.castAdd a j := Fin.ext (by simp)
        simp only [castPerm_apply, hj', directSumPerm_castAdd, Fin.val_castAdd]
      rwa [hαx, hβj] at h
  · rintro ⟨⟨α₁, β₁⟩, ⟨α₂, β₂⟩⟩ _
    rw [length_castPerm, length_castPerm, length_splitShuffle, length_directSumPerm]
    simp only [pow_add]; ring

private lemma directSumPerm_one_one (a b : ℕ) :
    directSumPerm (1 : Perm (Fin a)) (1 : Perm (Fin b)) = 1 := by
  ext i
  by_cases hi : i.val < a
  · have hi' : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi', directSumPerm_castAdd]; simp
  · have hi' : i = Fin.natAdd a ⟨i.val - a, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi', directSumPerm_natAdd]; simp

private lemma skewSumPerm_reversePerm_reversePerm (a b : ℕ) :
    skewSumPerm (reversePerm : Perm (Fin a)) (reversePerm : Perm (Fin b)) = reversePerm := by
  ext i
  rw [reversePerm_apply, Fin.val_rev]
  by_cases hi : i.val < a
  · have hi' : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hi', skewSumPerm_castAdd]; simp [reversePerm_apply, Fin.val_rev]; omega
  · have hi' : i = Fin.natAdd a ⟨i.val - a, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi', skewSumPerm_natAdd]; simp [reversePerm_apply, Fin.val_rev]; omega

/-- **Dyck-Sum Invariance Theorem for Separable Permutations**:
for EVERY `k : ℕ`, EVERY separable permutation `τ : Perm (Fin k)`, and EVERY monotone cutoff
`c : Fin k → ℕ`,
$$\mathrm{dyckSum}(\tau, c) = \mathrm{dyckSum}(1, c).$$ -/
public theorem dyckSum_eq_dyckSum_one_of_separable {k : ℕ} {τ : Perm (Fin k)}
    (hsep : IsSeparable τ) {c : Fin k → ℕ} (hc : Monotone c) :
    dyckSum τ c = dyckSum (1 : Perm (Fin k)) c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact congrArg (dyckSum · c) (Subsingleton.elim τ 1)
  · rcases exists_separatingTree hk hsep with ⟨t, rfl⟩
    clear hk hsep
    induction t with
    | leaf =>
      exact congrArg (dyckSum · c) (Subsingleton.elim _ 1)
    | @directSum a b t₁ t₂ ih₁ ih₂ =>
      change dyckSum (directSumPerm t₁.toPerm t₂.toPerm) c = _
      rw [dyckSum_directSumPerm_eq_sum]
      have h11 : dyckSum (1 : Perm (Fin (a + b))) c =
          dyckSum (directSumPerm (1 : Perm (Fin a)) (1 : Perm (Fin b))) c := by
        rw [directSumPerm_one_one]
      rw [h11, dyckSum_directSumPerm_eq_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with hS
      · have hSc : Sᶜ.card = a := by
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin, hS] at this; omega
        have hc₁ : Monotone (fun r : Fin a ↦ min (c (Sᶜ.orderIsoOfFin hSc r).val) a) := fun r₁ r₂ hr ↦
          min_le_min_right a (hc (Subtype.coe_le_coe.mpr ((Sᶜ.orderIsoOfFin hSc).monotone hr)))
        have hc₂ : Monotone (fun t : Fin b ↦ c (S.orderIsoOfFin hS t).val - a) := fun t₁ t₂ ht ↦
          Nat.sub_le_sub_right (hc (Subtype.coe_le_coe.mpr ((S.orderIsoOfFin hS).monotone ht))) a
        rw [ih₁ hc₁, ih₂ hc₂]
      · rfl
    | @skewSum a b t₁ t₂ ih₁ ih₂ =>
      change dyckSum (skewSumPerm t₁.toPerm t₂.toPerm) c = _
      rw [dyckSum_skewSumPerm_eq_sum, ← dyckSum_reversePerm_eq_dyckSum_one hc,
        ← skewSumPerm_reversePerm_reversePerm a b, dyckSum_skewSumPerm_eq_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      have hc₁ : Monotone (fun j' : Fin a ↦ (R.filter fun x ↦ x.val < c ⟨b + j'.val, by omega⟩).card) := by
        intro j₁ j₂ hj
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_filter.mp hx with ⟨hxR, hxlt⟩
        have hcle : c ⟨b + j₁.val, by omega⟩ ≤ c ⟨b + j₂.val, by omega⟩ :=
          hc (Fin.le_def.mpr (by dsimp; have := Fin.le_def.mp hj; omega))
        exact Finset.mem_filter.mpr ⟨hxR, lt_of_lt_of_le hxlt hcle⟩
      have hc₂ : Monotone (fun j' : Fin b ↦ (Rᶜ.filter fun x ↦ x.val < c ⟨j'.val, by omega⟩).card) := by
        intro j₁ j₂ hj
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_filter.mp hx with ⟨hxR, hxlt⟩
        have hcle : c ⟨j₁.val, by omega⟩ ≤ c ⟨j₂.val, by omega⟩ :=
          hc (Fin.le_def.mpr (by dsimp; exact Fin.le_def.mp hj))
        exact Finset.mem_filter.mpr ⟨hxR, lt_of_lt_of_le hxlt hcle⟩
      rw [ih₁ hc₁, ih₂ hc₂, ← dyckSum_reversePerm_eq_dyckSum_one hc₁,
          ← dyckSum_reversePerm_eq_dyckSum_one hc₂]

/-! ## Section 3: Generalized Spiral Permutation `Σ(τ)` and the Exact Dyck-Mask Bridge -/

/-- The generalized spiral permutation associated with any core `τ : Perm (Fin k)`:
$$\Sigma(\tau) = (2\tau(0)+1, \dots, 2\tau(k-1)+1,\; 0,\; 2\tau(k-1)+2, \dots, 2\tau(0)+2)
  \in \mathfrak{S}_{2k+1}.$$
When `τ = 1`, `genSpiralPerm 1 = spiralPerm k`. -/
public def genSpiralPerm {k : ℕ} (τ : Perm (Fin k)) : Perm (Fin (2 * k + 1)) where
  toFun i :=
    if h1 : i.val < k then
      ⟨2 * (τ ⟨i.val, h1⟩).val + 1, by have := (τ ⟨i.val, h1⟩).isLt; omega⟩
    else if h2 : i.val = k then
      ⟨0, by omega⟩
    else
      ⟨2 * (τ ⟨2 * k - i.val, by have := i.isLt; omega⟩).val + 2,
        by have := (τ ⟨2 * k - i.val, by have := i.isLt; omega⟩).isLt; omega⟩
  invFun v :=
    if h0 : v.val = 0 then
      ⟨k, by omega⟩
    else if h1 : v.val % 2 = 1 then
      ⟨(τ.symm ⟨v.val / 2, by have := v.isLt; omega⟩).val,
        by have := (τ.symm ⟨v.val / 2, by have := v.isLt; omega⟩).isLt; omega⟩
    else
      ⟨2 * k - (τ.symm ⟨(v.val - 2) / 2, by have := v.isLt; omega⟩).val,
        by have := (τ.symm ⟨(v.val - 2) / 2, by have := v.isLt; omega⟩).isLt; omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
      have ha : 2 * (τ ⟨i.val, h1⟩).val + 1 ≠ 0 := by omega
      have hb : (2 * (τ ⟨i.val, h1⟩).val + 1) % 2 = 1 := by omega
      simp only [ha, hb, ↓reduceDIte]
      have hdiv : (⟨(2 * (τ ⟨i.val, h1⟩).val + 1) / 2, by have := (τ ⟨i.val, h1⟩).isLt; omega⟩ : Fin k) =
          τ ⟨i.val, h1⟩ := Fin.ext (by dsimp; omega)
      rw [hdiv, τ.symm_apply_apply]
    · by_cases h2 : i.val = k
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte]
        have ha : 2 * (τ ⟨2 * k - i.val, by omega⟩).val + 2 ≠ 0 := by omega
        have hb : ¬ (2 * (τ ⟨2 * k - i.val, by omega⟩).val + 2) % 2 = 1 := by omega
        simp only [ha, hb, ↓reduceDIte]
        have hdiv : (⟨(2 * (τ ⟨2 * k - i.val, by omega⟩).val + 2 - 2) / 2,
            by have := (τ ⟨2 * k - i.val, by omega⟩).isLt; omega⟩ : Fin k) =
            τ ⟨2 * k - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hdiv, τ.symm_apply_apply]; dsimp; omega
  right_inv v := by
    have hv := v.isLt
    ext; dsimp only
    by_cases h0 : v.val = 0
    · simp [h0]
    · by_cases h1 : v.val % 2 = 1
      · simp only [h0, h1, ↓reduceDIte]
        have hlt : (τ.symm ⟨v.val / 2, by omega⟩).val < k := (τ.symm _).isLt
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨(τ.symm ⟨v.val / 2, by omega⟩).val, hlt⟩ : Fin k) =
            τ.symm ⟨v.val / 2, by omega⟩ := Fin.ext rfl
        rw [heq, τ.apply_symm_apply]; dsimp; omega
      · simp only [h0, h1, ↓reduceDIte]
        set q := τ.symm ⟨(v.val - 2) / 2, by omega⟩
        have hq := q.isLt
        have h1' : ¬ 2 * k - q.val < k := by omega
        have h2' : 2 * k - q.val ≠ k := by omega
        change (if h1'' : 2 * k - q.val < k then _ else if h2'' : 2 * k - q.val = k then _ else _ : Fin (2 * k + 1)).val = v.val
        simp only [h1', h2', ↓reduceDIte]
        have heq : (⟨2 * k - (2 * k - q.val), by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        rw [heq]; dsimp only [q]; rw [τ.apply_symm_apply]; dsimp; omega

public lemma genSpiralPerm_one (k : ℕ) :
    genSpiralPerm (1 : Perm (Fin k)) = spiralPerm k := by
  ext i
  change (if h1 : i.val < k then _ else if h2 : i.val = k then _ else _ : Fin (2 * k + 1)).val =
    (if h1 : i.val < k then _ else if h2 : i.val = k then _ else _ : Fin (2 * k + 1)).val
  split_ifs <;> (simp; try omega)

private lemma genSpiralPerm_symm_val {k : ℕ} (τ : Perm (Fin k)) (v : Fin (2 * k + 1)) :
    ((genSpiralPerm τ).symm v).val =
      if h0 : v.val = 0 then k
      else if h1 : v.val % 2 = 1 then (τ.symm ⟨v.val / 2, by have := v.isLt; omega⟩).val
      else 2 * k - (τ.symm ⟨(v.val - 2) / 2, by have := v.isLt; omega⟩).val := by
  change (if h0 : v.val = 0 then _ else if h1 : v.val % 2 = 1 then _ else _ : Fin (2 * k + 1)).val = _
  split_ifs <;> rfl

/-- Exact inversion-set characterization of `genSpiralPerm τ` for arbitrary `τ : Perm (Fin k)`. -/
public lemma mem_invSet_genSpiralPerm {k : ℕ} (τ : Perm (Fin k)) (a b : Fin (2 * k + 1)) :
    (a, b) ∈ invSet (genSpiralPerm τ) ↔
      a < b ∧
        ((a.val = 0 ∧ b.val % 2 = 1) ∨
         (∃ (ha1 : a.val % 2 = 1) (hb1 : b.val % 2 = 1),
            (⟨a.val / 2, by have := a.isLt; omega⟩, ⟨b.val / 2, by have := b.isLt; omega⟩) ∈ invSet τ) ∨
         (∃ (ha_pos : 0 < a.val) (ha2 : a.val % 2 = 0) (hb2 : b.val % 2 = 0),
            (⟨(a.val - 2) / 2, by have := a.isLt; omega⟩, ⟨(b.val - 2) / 2, by have := b.isLt; omega⟩) ∈
              invSet (τ * reversePerm)) ∨
         (0 < a.val ∧ a.val % 2 = 0 ∧ b.val % 2 = 1)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hrev_symm : ∀ x : Fin k, ((τ * reversePerm).symm x).val = k - 1 - (τ.symm x).val := by
    intro x
    have : (τ * reversePerm).symm x = reversePerm (τ.symm x) := by
      apply (τ * reversePerm).injective
      rw [Equiv.apply_symm_apply]
      simp [Equiv.Perm.mul_apply, reversePerm_apply]
    rw [this, reversePerm_apply, Fin.val_rev]; omega
  rw [mem_invSet_mk]
  constructor
  · rintro ⟨hab, hpos⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    have hplt := Fin.lt_def.mp hpos
    rw [genSpiralPerm_symm_val, genSpiralPerm_symm_val] at hplt
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := by omega
      simp only [ha0, ↓reduceDIte, hb0] at hplt
      by_cases hb1 : b.val % 2 = 1
      · exact Or.inl ⟨ha0, hb1⟩
      · simp only [hb1, ↓reduceDIte] at hplt
        have := (τ.symm ⟨(b.val - 2) / 2, by omega⟩).isLt; omega
    · have hb0 : b.val ≠ 0 := by omega
      simp only [ha0, hb0, ↓reduceDIte] at hplt
      by_cases ha1 : a.val % 2 = 1 <;> by_cases hb1 : b.val % 2 = 1
      · simp only [ha1, hb1, ↓reduceDIte] at hplt
        refine Or.inr (Or.inl ⟨ha1, hb1, mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩)
        exact Fin.lt_def.mpr hplt
      · simp only [ha1, hb1, ↓reduceDIte] at hplt
        have := (τ.symm ⟨a.val / 2, by omega⟩).isLt
        have := (τ.symm ⟨(b.val - 2) / 2, by omega⟩).isLt; omega
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hb1⟩))
      · simp only [ha1, hb1, ↓reduceDIte] at hplt
        refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
          mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩⟩))
        rw [Fin.lt_def, hrev_symm, hrev_symm]
        have := (τ.symm ⟨(a.val - 2) / 2, by omega⟩).isLt
        have := (τ.symm ⟨(b.val - 2) / 2, by omega⟩).isLt; omega
  · rintro ⟨hab, hcond⟩
    refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, genSpiralPerm_symm_val, genSpiralPerm_symm_val]
    rcases hcond with ⟨ha0, hb1⟩ | ⟨ha1, hb1, hinv⟩ | ⟨ha_pos, ha2, hb2, hinv⟩ | ⟨ha_pos, ha2, hb1⟩
    · have hb0 : b.val ≠ 0 := by omega
      simp only [ha0, hb0, hb1, ↓reduceDIte]
      exact (τ.symm _).isLt
    · have ha0 : a.val ≠ 0 := by omega
      have hb0 : b.val ≠ 0 := by omega
      simp only [ha0, hb0, ha1, hb1, ↓reduceDIte]
      exact Fin.lt_def.mp (mem_invSet_mk.mp hinv).2
    · have ha0 : a.val ≠ 0 := by omega
      have hb0 : b.val ≠ 0 := by omega
      have ha1 : ¬ a.val % 2 = 1 := by omega
      have hb1 : ¬ b.val % 2 = 1 := by omega
      simp only [ha0, hb0, ha1, hb1, ↓reduceDIte]
      have h2 := Fin.lt_def.mp (mem_invSet_mk.mp hinv).2
      rw [hrev_symm, hrev_symm] at h2
      have := (τ.symm ⟨(a.val - 2) / 2, by omega⟩).isLt
      have := (τ.symm ⟨(b.val - 2) / 2, by omega⟩).isLt; omega
    · have ha0 : a.val ≠ 0 := by omega
      have hb0 : b.val ≠ 0 := by omega
      have ha1 : ¬ a.val % 2 = 1 := by omega
      simp only [ha0, hb0, ha1, hb1, ↓reduceDIte]
      have := (τ.symm ⟨(a.val - 2) / 2, by omega⟩).isLt
      have := (τ.symm ⟨b.val / 2, by omega⟩).isLt; omega

/-- Every `u ∈ lowerInterval (genSpiralPerm τ)` places `0` at position `≤ k`. -/
public lemma posZero_le_of_mem_lowerInterval_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)}
    {u : Perm (Fin (2 * k + 1))} (hu : u ∈ lowerInterval (genSpiralPerm τ)) :
    (u.symm ⟨0, by omega⟩).val ≤ k := by
  have hsub : invSet u ⊆ invSet (genSpiralPerm τ) := mem_lowerInterval.mp hu
  let P := (Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦ p < u.symm ⟨0, by omega⟩
  have hP_card : P.card = (u.symm ⟨0, by omega⟩).val := by
    calc P.card = (Finset.range (u.symm ⟨0, by omega⟩).val).card := by
          symm
          refine Finset.card_bij
            (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := (u.symm ⟨0, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
          · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
          · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
      _ = (u.symm ⟨0, by omega⟩).val := Finset.card_range _
  have hodd_P : ∀ p ∈ P, (u p).val % 2 = 1 := by
    intro p hp
    have hplt : p < u.symm ⟨0, by omega⟩ := (Finset.mem_filter.mp hp).2
    have hne0 : (u p).val ≠ 0 := by
      intro h0
      exact ne_of_lt hplt (u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h0))
    have h0lt : (⟨0, by omega⟩ : Fin (2 * k + 1)) < u p := Fin.lt_def.mpr (by dsimp; omega)
    have hinv : (⟨0, by omega⟩, u p) ∈ invSet (genSpiralPerm τ) :=
      hsub (mem_invSet_mk.mpr ⟨h0lt, by rwa [u.symm_apply_apply]⟩)
    rcases (mem_invSet_genSpiralPerm τ _ _).mp hinv with ⟨_, h⟩
    rcases h with ⟨_, h1⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
    · exact h1
    · exfalso; change (0 : ℕ) % 2 = 1 at h1; omega
    · exfalso; change (0 : ℕ) < 0 at h1; omega
    · exfalso; change (0 : ℕ) < 0 at h1; omega
  have hP_le : P.card ≤ (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (u p).val / 2) ?_ ?_
    · intro p hp
      have hodd := hodd_P p hp
      have := (u p).isLt
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show (u p).val / 2 < k by omega))
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hodd_P p₁ hp₁; have h2 := hodd_P p₂ hp₂
      change (u p₁).val / 2 = (u p₂).val / 2 at heq
      exact u.injective (Fin.ext (by omega))
  rw [hP_card, Finset.card_range] at hP_le
  exact hP_le

/-- Build a permutation `Fin (2*k+1)` by placing `0` at position `r`, odd values `2*α+1` at positions
`r.succAbove M`, and even values `2*β+2` at positions `r.succAbove Mᶜ`. -/
private def mkSpiral {k : ℕ} (r : Fin (2 * k + 1)) (M : Finset (Fin (2 * k))) (hM : M.card = k)
    (α β : Perm (Fin k)) : Perm (Fin (2 * k + 1)) :=
  have hMc : Mᶜ.card = k := by
    have := Finset.card_add_card_compl M; rw [Fintype.card_fin, hM] at this; omega
  let eM := M.orderIsoOfFin hM
  let eMc := Mᶜ.orderIsoOfFin hMc
  { toFun := insertFin r ⟨0, by omega⟩ fun q ↦
      if hq : q ∈ M then
        ⟨2 * (α (eM.symm ⟨q, hq⟩)).val + 1, by have := Fin.isLt (α (eM.symm ⟨q, hq⟩)); omega⟩
      else
        ⟨2 * (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).val + 2,
          by have := Fin.isLt (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)); omega⟩
    invFun := fun v ↦
      if h0 : v.val = 0 then r
      else if h1 : v.val % 2 = 1 then
        r.succAbove (eM (α.symm ⟨v.val / 2, by have := v.isLt; omega⟩)).val
      else
        r.succAbove (eMc (β.symm ⟨(v.val - 2) / 2, by have := v.isLt; omega⟩)).val
    left_inv := fun p ↦ by
      by_cases hp : p = r
      · subst hp; simp [insertFin_apply_same]
      · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
        rw [insertFin_apply_succAbove]
        by_cases hq : q ∈ M
        · simp only [hq, ↓reduceDIte]
          have ha : 2 * (α (eM.symm ⟨q, hq⟩)).val + 1 ≠ 0 := by omega
          have hb : (2 * (α (eM.symm ⟨q, hq⟩)).val + 1) % 2 = 1 := by omega
          simp only [ha, hb, ↓reduceDIte]
          have hdiv : (⟨(2 * (α (eM.symm ⟨q, hq⟩)).val + 1) / 2,
              by have := (α (eM.symm ⟨q, hq⟩)).isLt; omega⟩ : Fin k) = α (eM.symm ⟨q, hq⟩) :=
            Fin.ext (by dsimp; omega)
          rw [hdiv, α.symm_apply_apply, OrderIso.apply_symm_apply]
        · simp only [hq, ↓reduceDIte]
          have ha : 2 * (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).val + 2 ≠ 0 := by omega
          have hb : ¬ (2 * (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).val + 2) % 2 = 1 := by omega
          simp only [ha, hb, ↓reduceDIte]
          have hdiv : (⟨(2 * (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).val + 2 - 2) / 2,
              by have := (β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).isLt; omega⟩ : Fin k) =
              β (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩) := Fin.ext (by dsimp; omega)
          rw [hdiv, β.symm_apply_apply, OrderIso.apply_symm_apply]
    right_inv := fun v ↦ by
      have hv := v.isLt
      by_cases h0 : v.val = 0
      · simp only [h0, ↓reduceDIte, insertFin_apply_same]; exact Fin.ext (by dsimp; omega)
      · by_cases h1 : v.val % 2 = 1
        · simp only [h0, h1, ↓reduceDIte, insertFin_apply_succAbove]
          set x := eM (α.symm ⟨v.val / 2, by omega⟩)
          have hx : x.val ∈ M := x.property
          simp only [hx, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hsub : (⟨x.val, hx⟩ : {z // z ∈ M}) = x := Subtype.ext rfl
          rw [hsub]; dsimp only [x]
          rw [OrderIso.symm_apply_apply, α.apply_symm_apply]; dsimp; omega
        · simp only [h0, h1, ↓reduceDIte, insertFin_apply_succAbove]
          set x := eMc (β.symm ⟨(v.val - 2) / 2, by omega⟩)
          have hx : x.val ∉ M := Finset.mem_compl.mp x.property
          simp only [hx, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hsub : (⟨x.val, Finset.mem_compl.mpr hx⟩ : {z // z ∈ Mᶜ}) = x := Subtype.ext rfl
          rw [hsub]; dsimp only [x]
          rw [OrderIso.symm_apply_apply, β.apply_symm_apply]; dsimp; omega }

private lemma mkSpiral_symm_zero {k : ℕ} (r : Fin (2 * k + 1)) (M : Finset (Fin (2 * k)))
    (hM : M.card = k) (α β : Perm (Fin k)) :
    (mkSpiral r M hM α β).symm ⟨0, by omega⟩ = r := by
  apply (mkSpiral r M hM α β).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (0 : ℕ) = (insertFin r ⟨0, by omega⟩ _ r).val
  simp [insertFin_apply_same]

private lemma mkSpiral_symm_odd {k : ℕ} (r : Fin (2 * k + 1)) (M : Finset (Fin (2 * k)))
    (hM : M.card = k) (α β : Perm (Fin k)) (x : Fin k) :
    (mkSpiral r M hM α β).symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ =
      r.succAbove ((M.orderIsoOfFin hM) (α.symm x)).val := by
  apply (mkSpiral r M hM α β).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change 2 * x.val + 1 = (insertFin r ⟨0, by omega⟩ _ (r.succAbove ((M.orderIsoOfFin hM) (α.symm x)).val)).val
  rw [insertFin_apply_succAbove]
  have hmem := ((M.orderIsoOfFin hM) (α.symm x)).property
  simp only [hmem, ↓reduceDIte]
  have hsub : (⟨((M.orderIsoOfFin hM) (α.symm x)).val, hmem⟩ : {z // z ∈ M}) =
      (M.orderIsoOfFin hM) (α.symm x) := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply, α.apply_symm_apply]

private lemma mkSpiral_symm_even {k : ℕ} (r : Fin (2 * k + 1)) (M : Finset (Fin (2 * k)))
    (hM : M.card = k) (hMc : Mᶜ.card = k) (α β : Perm (Fin k)) (y : Fin k) :
    (mkSpiral r M hM α β).symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ =
      r.succAbove ((Mᶜ.orderIsoOfFin hMc) (β.symm y)).val := by
  apply (mkSpiral r M hM α β).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change 2 * y.val + 2 = (insertFin r ⟨0, by omega⟩ _ (r.succAbove ((Mᶜ.orderIsoOfFin hMc) (β.symm y)).val)).val
  rw [insertFin_apply_succAbove]
  have hnot : ((Mᶜ.orderIsoOfFin hMc) (β.symm y)).val ∉ M :=
    Finset.mem_compl.mp ((Mᶜ.orderIsoOfFin hMc) (β.symm y)).property
  simp only [hnot, ↓reduceDIte]
  have hsub : (⟨((Mᶜ.orderIsoOfFin hMc) (β.symm y)).val, Finset.mem_compl.mpr hnot⟩ : {z // z ∈ Mᶜ}) =
      (Mᶜ.orderIsoOfFin hMc) (β.symm y) := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply, β.apply_symm_apply]

/-- Monotone Dyck cutoff associated to an odd-slot mask `M ⊆ Fin (2*k)` of size `k`. -/
private def spiralCutoff {k : ℕ} (M : Finset (Fin (2 * k))) (hMc : Mᶜ.card = k) (j : Fin k) : ℕ :=
  (M.filter fun x ↦ x.val < (Mᶜ.orderIsoOfFin hMc j).val.val).card

private lemma spiralCutoff_monotone {k : ℕ} (M : Finset (Fin (2 * k))) (hMc : Mᶜ.card = k) :
    Monotone (spiralCutoff M hMc) := by
  intro j₁ j₂ hj
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_filter.mp hx with ⟨hxM, hxlt⟩
  have hle : (Mᶜ.orderIsoOfFin hMc j₁).val.val ≤ (Mᶜ.orderIsoOfFin hMc j₂).val.val :=
    Subtype.coe_le_coe.mpr ((Mᶜ.orderIsoOfFin hMc).monotone hj)
  exact Finset.mem_filter.mpr ⟨hxM, lt_of_lt_of_le hxlt hle⟩

private lemma spiralCutoff_le_iff {k : ℕ} (M : Finset (Fin (2 * k))) (hM : M.card = k)
    (hMc : Mᶜ.card = k) (i j : Fin k) :
    spiralCutoff M hMc j ≤ i.val ↔ (Mᶜ.orderIsoOfFin hMc j).val < (M.orderIsoOfFin hM i).val := by
  unfold spiralCutoff
  rw [card_filter_lt_le_iff_le_orderIsoOfFin M hM]
  constructor
  · intro hle
    refine lt_of_le_of_ne (Fin.le_def.mpr hle) ?_
    intro heq
    have hmem : (Mᶜ.orderIsoOfFin hMc j).val ∈ M := heq ▸ (M.orderIsoOfFin hM i).property
    exact Finset.mem_compl.mp (Mᶜ.orderIsoOfFin hMc j).property hmem
  · intro hlt; exact le_of_lt (Fin.lt_def.mp hlt)

/-- Number of ordered pairs `(a, b) : Fin k × Fin k` with `a < b` (equals `k.choose 2`). -/
private def pairLtCount (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ p.1 < p.2).card

/-- Exact length formula for `mkSpiral r M hM α β` under the Dyck constraint:
`length (mkSpiral r M hM α β) = r.val + (pairLtCount k - shuffleCrossInv Mᶜ) + length α + length β`. -/
private lemma length_mkSpiral {k : ℕ} (r : Fin (2 * k + 1)) (M : Finset (Fin (2 * k)))
    (hM : M.card = k) (hMc : Mᶜ.card = k) (α β : Perm (Fin k))
    (hdyck : ∀ i j : Fin k, spiralCutoff M hMc j ≤ i.val → (β j).val < (α i).val) :
    length (mkSpiral r M hM α β) =
      r.val + (pairLtCount k - shuffleCrossInv Mᶜ) + length α + length β := by
  let u := mkSpiral r M hM α β
  let eM := M.orderIsoOfFin hM
  let eMc := Mᶜ.orderIsoOfFin hMc
  let I0 := (invSet u).filter fun p ↦ p.1.val = 0
  let Iodd := (invSet u).filter fun p ↦ p.1.val % 2 = 1 ∧ p.2.val % 2 = 1
  let Ieven := (invSet u).filter fun p ↦ 0 < p.1.val ∧ p.1.val % 2 = 0 ∧ p.2.val % 2 = 0
  let Icross := (invSet u).filter fun p ↦ 0 < p.1.val ∧ p.1.val % 2 = 0 ∧ p.2.val % 2 = 1
  -- No (odd, even) inversion can occur under `hdyck`!
  have hno_oe : ∀ a b : Fin (2 * k + 1), (a, b) ∈ invSet u →
      a.val % 2 = 1 → b.val % 2 = 0 → False := by
    intro a b hab ha1 hb0
    rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have hlt_v := Fin.lt_def.mp hlt
    let x : Fin k := ⟨a.val / 2, by omega⟩
    let y : Fin k := ⟨(b.val - 2) / 2, by omega⟩
    have ha_eq : a = ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
    have hb_eq : b = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
    rw [ha_eq, hb_eq, mkSpiral_symm_odd, mkSpiral_symm_even (hMc := hMc)] at hpos
    have hlt_q : (eMc (β.symm y)).val < (eM (α.symm x)).val :=
      Fin.succAbove_lt_succAbove_iff.mp hpos
    have hβ_lt_α := hdyck (α.symm x) (β.symm y) ((spiralCutoff_le_iff M hM hMc _ _).mpr hlt_q)
    rw [α.apply_symm_apply, β.apply_symm_apply] at hβ_lt_α
    dsimp [x, y] at hβ_lt_α; omega
  have hpart : invSet u = ((I0 ∪ Iodd) ∪ Ieven) ∪ Icross := by
    ext ⟨a, b⟩
    simp only [I0, Iodd, Ieven, Icross, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hlt := Fin.lt_def.mp (mem_invSet_mk.mp h).1
      by_cases ha0 : a.val = 0
      · exact Or.inl (Or.inl (Or.inl ⟨h, ha0⟩))
      · by_cases ha1 : a.val % 2 = 1 <;> by_cases hb1 : b.val % 2 = 1
        · exact Or.inl (Or.inl (Or.inr ⟨h, ha1, hb1⟩))
        · exact absurd (hno_oe a b h ha1 (by omega)) id
        · exact Or.inr ⟨h, by omega, by omega, hb1⟩
        · exact Or.inl (Or.inr ⟨h, by omega, by omega, by omega⟩)
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint I0 Iodd := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd2 : Disjoint (I0 ∪ Iodd) Ieven := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · have := (Finset.mem_filter.mp h1a).2; omega
    · have := (Finset.mem_filter.mp h1b).2; omega
  have hd3 : Disjoint ((I0 ∪ Iodd) ∪ Ieven) Icross := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1ab | h1c
    · rcases Finset.mem_union.mp h1ab with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · have := (Finset.mem_filter.mp h1b).2; omega
    · have := (Finset.mem_filter.mp h1c).2; omega
  -- Card of I0 = r.val
  have hc0 : I0.card = r.val := by
    calc I0.card = (Finset.range r.val).card := by
          symm
          refine Finset.card_bij
            (fun a ha ↦ (⟨0, by omega⟩, u ⟨a, by rw [Finset.mem_range] at ha; have := r.isLt; omega⟩)) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha
            have hu_ne0 : (u ⟨a, by have := r.isLt; omega⟩).val ≠ 0 := by
              intro h0
              have : (⟨a, by have := r.isLt; omega⟩ : Fin (2 * k + 1)) = u.symm ⟨0, by omega⟩ :=
                u.injective ((Fin.ext h0).trans (u.apply_symm_apply _).symm)
              have hu0 : u.symm ⟨0, by omega⟩ = r := mkSpiral_symm_zero r M hM α β
              rw [hu0] at this
              have := congrArg Fin.val this; dsimp at this; omega
            refine Finset.mem_filter.mpr ⟨mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩, rfl⟩
            rw [u.symm_apply_apply, mkSpiral_symm_zero]; exact Fin.lt_def.mpr ha
          · intro a₁ ha₁ a₂ ha₂ heq
            have h2 := congrArg (fun p : Fin (2 * k + 1) × Fin (2 * k + 1) ↦ p.2) heq
            exact congrArg Fin.val (u.injective h2)
          · intro ⟨a, b⟩ hab
            rcases Finset.mem_filter.mp hab with ⟨hinv, ha0⟩
            rcases mem_invSet_mk.mp hinv with ⟨hlt, hpos⟩
            have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [ha_eq, mkSpiral_symm_zero] at hpos
            refine ⟨(u.symm b).val, Finset.mem_range.mpr hpos, ?_⟩
            apply Prod.ext ha_eq.symm
            have hfin : (⟨(u.symm b).val, by have := (u.symm b).isLt; omega⟩ : Fin (2 * k + 1)) = u.symm b :=
              Fin.ext rfl
            rw [hfin, u.apply_symm_apply]
      _ = r.val := Finset.card_range _
  -- Card of Iodd = length α
  have hc_odd : Iodd.card = length α := by
    symm
    refine Finset.card_bij (fun p _ ↦ (⟨2 * p.1.val + 1, by have := p.1.isLt; omega⟩,
        ⟨2 * p.2.val + 1, by have := p.2.isLt; omega⟩)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h1; omega), ?_⟩,
        by dsimp; omega, by dsimp; omega⟩
      rw [mkSpiral_symm_odd, mkSpiral_symm_odd]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Subtype.coe_lt_coe.mpr (eM.strictMono h2))
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : 2 * x₁.val + 1 = 2 * x₂.val + 1 := congrArg Fin.val heq.1
      have h2 : 2 * y₁.val + 1 = 2 * y₂.val + 1 := congrArg Fin.val heq.2
      have hx : x₁ = x₂ := Fin.ext (by omega)
      have hy : y₁ = y₂ := Fin.ext (by omega)
      exact Prod.ext hx hy
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hinv, ha1, hb1⟩
      dsimp only at ha1 hb1
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      have ha_lt := a.isLt; have hb_lt := b.isLt; have h1v := Fin.lt_def.mp h1
      let x : Fin k := ⟨a.val / 2, by omega⟩
      let y : Fin k := ⟨b.val / 2, by omega⟩
      have ha_eq : a = ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
      have hb_eq : b = ⟨2 * y.val + 1, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
      refine ⟨(x, y), mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp [x, y]; omega), ?_⟩,
        Prod.ext ha_eq.symm hb_eq.symm⟩
      have h2' : (mkSpiral r M hM α β).symm ⟨2 * y.val + 1, by have := y.isLt; omega⟩ <
          (mkSpiral r M hM α β).symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := by
        rwa [← ha_eq, ← hb_eq]
      rw [mkSpiral_symm_odd, mkSpiral_symm_odd] at h2'
      exact eM.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.succAbove_lt_succAbove_iff.mp h2'))
  -- Card of Ieven = length β
  have hc_even : Ieven.card = length β := by
    symm
    refine Finset.card_bij (fun p _ ↦ (⟨2 * p.1.val + 2, by have := p.1.isLt; omega⟩,
        ⟨2 * p.2.val + 2, by have := p.2.isLt; omega⟩)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h1; omega), ?_⟩,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      rw [mkSpiral_symm_even (hMc := hMc), mkSpiral_symm_even (hMc := hMc)]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Subtype.coe_lt_coe.mpr (eMc.strictMono h2))
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : 2 * x₁.val + 2 = 2 * x₂.val + 2 := congrArg Fin.val heq.1
      have h2 : 2 * y₁.val + 2 = 2 * y₂.val + 2 := congrArg Fin.val heq.2
      have hx : x₁ = x₂ := Fin.ext (by omega)
      have hy : y₁ = y₂ := Fin.ext (by omega)
      exact Prod.ext hx hy
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hinv, ha_pos, ha2, hb2⟩
      dsimp only at ha_pos ha2 hb2
      rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
      have ha_lt := a.isLt; have hb_lt := b.isLt; have h1v := Fin.lt_def.mp h1
      let x : Fin k := ⟨(a.val - 2) / 2, by omega⟩
      let y : Fin k := ⟨(b.val - 2) / 2, by omega⟩
      have ha_eq : a = ⟨2 * x.val + 2, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
      have hb_eq : b = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
      refine ⟨(x, y), mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp [x, y]; omega), ?_⟩,
        Prod.ext ha_eq.symm hb_eq.symm⟩
      have h2' : (mkSpiral r M hM α β).symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ <
          (mkSpiral r M hM α β).symm ⟨2 * x.val + 2, by have := x.isLt; omega⟩ := by
        rwa [← ha_eq, ← hb_eq]
      rw [mkSpiral_symm_even (hMc := hMc), mkSpiral_symm_even (hMc := hMc)] at h2'
      exact eMc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.succAbove_lt_succAbove_iff.mp h2'))
  -- Card of Icross: `Icross.card + shuffleCrossInv Mᶜ = pairLtCount k`!
  have hc_cross : Icross.card + shuffleCrossInv Mᶜ = pairLtCount k := by
    let All := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ (β p.2).val < (α p.1).val
    let A := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦ (eMc p.2).val < (eM p.1).val
    let B := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦
      (eM p.1).val < (eMc p.2).val ∧ (β p.2).val < (α p.1).val
    have hAll_eq : All = B ∪ A := by
      ext ⟨i, j⟩
      simp only [All, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (eM i).val ≠ (eMc j).val := fun h ↦
        Finset.mem_compl.mp (eMc j).property (h ▸ (eM i).property)
      constructor
      · intro hβα
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hβα⟩
        · exact Or.inr hgt
      · rintro (⟨_, hβα⟩ | hgt)
        · exact hβα
        · exact hdyck i j ((spiralCutoff_le_iff M hM hMc i j).mpr hgt)
    have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun p hB hA ↦
      lt_asymm (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hA).2
    have hAll_card : All.card = pairLtCount k := by
      unfold pairLtCount
      refine Finset.card_bij (fun p _ ↦ (β p.2, α p.1)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (α.injective heq.2) (β.injective heq.1)
      · intro ⟨y, x⟩ hyx
        refine ⟨(α.symm x, β.symm y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using (Finset.mem_filter.mp hyx).2
        · simp
    have hA_card : A.card = shuffleCrossInv Mᶜ := by
      unfold shuffleCrossInv
      refine Finset.card_bij (fun p _ ↦ ((eMc p.2).val, (eM p.1).val)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eMc j).property, Finset.mem_compl.mpr
          (Finset.notMem_compl.mpr (eM i).property)⟩, (Finset.mem_filter.mp hp).2⟩
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (eM.injective (Subtype.ext heq.2)) (eMc.injective (Subtype.ext heq.1))
      · intro ⟨q, p⟩ hqp
        rcases Finset.mem_filter.mp hqp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨hqMc, hpMcc⟩
        have hpM : p ∈ M := by simpa using hpMcc
        refine ⟨(eM.symm ⟨p, hpM⟩, eMc.symm ⟨q, hqMc⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [OrderIso.apply_symm_apply] using hlt
        · simp [OrderIso.apply_symm_apply]
    have hB_card : B.card = Icross.card := by
      refine Finset.card_bij (fun p _ ↦ (⟨2 * (β p.2).val + 2, by have := (β p.2).isLt; omega⟩,
          ⟨2 * (α p.1).val + 1, by have := (α p.1).isLt; omega⟩)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hpos, hβα⟩
        dsimp only at hpos hβα
        refine Finset.mem_filter.mpr ⟨mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩,
          by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        rw [mkSpiral_symm_odd, mkSpiral_symm_even (hMc := hMc), α.symm_apply_apply, β.symm_apply_apply]
        exact Fin.succAbove_lt_succAbove_iff.mpr hpos
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : 2 * (β j₁).val + 2 = 2 * (β j₂).val + 2 := congrArg Fin.val heq.1
        have h2 : 2 * (α i₁).val + 1 = 2 * (α i₂).val + 1 := congrArg Fin.val heq.2
        have hi : i₁ = i₂ := α.injective (Fin.ext (by omega))
        have hj : j₁ = j₂ := β.injective (Fin.ext (by omega))
        exact Prod.ext hi hj
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.mp hab with ⟨hinv, ha_pos, ha2, hb1⟩
        dsimp only at ha_pos ha2 hb1
        rcases mem_invSet_mk.mp hinv with ⟨h1, h2⟩
        have ha_lt := a.isLt; have hb_lt := b.isLt; have h1v := Fin.lt_def.mp h1
        let y : Fin k := ⟨(a.val - 2) / 2, by omega⟩
        let x : Fin k := ⟨b.val / 2, by omega⟩
        have ha_eq : a = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
        have hb_eq : b = ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
        refine ⟨(α.symm x, β.symm y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have h2' : (mkSpiral r M hM α β).symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ <
              (mkSpiral r M hM α β).symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := by
            rwa [← ha_eq, ← hb_eq]
          rw [mkSpiral_symm_odd, mkSpiral_symm_even (hMc := hMc)] at h2'
          exact Fin.succAbove_lt_succAbove_iff.mp h2'
        · dsimp only; rw [α.apply_symm_apply, β.apply_symm_apply]; dsimp [x, y]; omega
        · apply Prod.ext
          · apply Fin.ext; dsimp only; rw [β.apply_symm_apply]; dsimp [y]; omega
          · apply Fin.ext; dsimp only; rw [α.apply_symm_apply]; dsimp [x]; omega
    rw [← hB_card, ← hA_card, ← hAll_card, hAll_eq, Finset.card_union_of_disjoint hdisj]
  show (invSet u).card = _
  rw [hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hc0, hc_odd, hc_even]
  omega

/-- **Exact Dyck-Mask Decomposition of the `r`-slice of `Λ_{Σ(τ)}`** (holds for EVERY `τ : Perm (Fin k)`!):
$$\sum_{\substack{u \in \Lambda_{\Sigma(\tau)} \\ (u^{-1}(0)).\mathrm{val} = r}} X^{\ell(u)}
  = \sum_{\substack{M \subseteq \mathrm{Fin}(2k),\; |M|=k \\ \forall p < r,\, p \in M}}
      X^{r + (\binom{k}{2} - \mathrm{cross}(M^c))} \cdot \mathrm{dyckSum}(\tau, c_M).$$ -/
private theorem rankGenLower_genSpiralPerm_posZero_eq_sum {k : ℕ} (τ : Perm (Fin k))
    (r : ℕ) (hr : r ≤ k) :
    (∑ u ∈ (lowerInterval (genSpiralPerm τ)).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = r),
        (Polynomial.X : Polynomial ℤ) ^ length u) =
      ∑ M ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
          (fun M ↦ M.card = k ∧ ∀ p : Fin (2 * k), p.val < r → p ∈ M),
        if hMc : Mᶜ.card = k then
          (Polynomial.X : Polynomial ℤ) ^ (r + (pairLtCount k - shuffleCrossInv Mᶜ)) *
            dyckSum τ (spiralCutoff M hMc)
        else 0 := by
  classical
  let rFin : Fin (2 * k + 1) := ⟨r, by omega⟩
  let U := (lowerInterval (genSpiralPerm τ)).filter fun u ↦ (u.symm ⟨0, by omega⟩).val = r
  let Mset := (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
    fun M ↦ M.card = k ∧ ∀ p : Fin (2 * k), p.val < r → p ∈ M
  let getM (u : Perm (Fin (2 * k + 1))) : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun q : Fin (2 * k) ↦ (u (rFin.succAbove q)).val % 2 = 1
  have hmaps : ∀ u ∈ U, getM u ∈ Mset := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_low, hur⟩
    have hur_eq : u.symm ⟨0, by omega⟩ = rFin := Fin.ext hur
    have hsub : invSet u ⊆ invSet (genSpiralPerm τ) := mem_lowerInterval.mp hu_low
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- `(getM u).card = k`
      calc (getM u).card = (Finset.range k).card := by
            refine Finset.card_bij (fun q _ ↦ (u (rFin.succAbove q)).val / 2) ?_ ?_ ?_
            · intro q hq
              have hodd := (Finset.mem_filter.mp hq).2
              have := (u (rFin.succAbove q)).isLt
              exact Finset.mem_range.mpr (show (u (rFin.succAbove q)).val / 2 < k by omega)
            · intro q₁ hq₁ q₂ hq₂ heq
              have h1 := (Finset.mem_filter.mp hq₁).2; have h2 := (Finset.mem_filter.mp hq₂).2
              exact Fin.succAbove_right_injective (p := rFin) (u.injective (Fin.ext (by omega)))
            · intro a ha; rw [Finset.mem_range] at ha
              let v : Fin (2 * k + 1) := ⟨2 * a + 1, by omega⟩
              have hne : u.symm v ≠ rFin := by
                intro heq; rw [← hur_eq] at heq
                have := congrArg Fin.val (u.symm.injective heq); dsimp [v] at this; omega
              obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
              refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rw [hq, u.apply_symm_apply]; dsimp [v]; omega
              · rw [hq, u.apply_symm_apply]; dsimp [v]; omega
        _ = k := Finset.card_range k
    · -- `∀ p < r, p ∈ getM u`
      intro p hp
      have hsucc : rFin.succAbove p = ⟨p.val, by have := p.isLt; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [rFin]; omega))]; rfl
      have hlt_r : rFin.succAbove p < u.symm ⟨0, by omega⟩ := by
        rw [hsucc, hur_eq]; exact Fin.lt_def.mpr (by dsimp [rFin]; omega)
      have hne0 : (u (rFin.succAbove p)).val ≠ 0 := by
        intro h0
        have : rFin.succAbove p = u.symm ⟨0, by omega⟩ :=
          u.injective (by rw [u.apply_symm_apply]; exact Fin.ext h0)
        exact ne_of_lt hlt_r this
      have h0lt : (⟨0, by omega⟩ : Fin (2 * k + 1)) < u (rFin.succAbove p) := Fin.lt_def.mpr (by dsimp; omega)
      have hinv := hsub (mem_invSet_mk.mpr ⟨h0lt, by rwa [u.symm_apply_apply]⟩)
      rcases (mem_invSet_genSpiralPerm τ _ _).mp hinv with ⟨_, h⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h with ⟨_, h1⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _⟩
      · exact h1
      · exfalso; change (0 : ℕ) % 2 = 1 at h1; omega
      · exfalso; change (0 : ℕ) < 0 at h1; omega
      · exfalso; change (0 : ℕ) < 0 at h1; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun M hM_mem ↦ ?_
  rcases Finset.mem_filter.mp hM_mem with ⟨_, hM, hM_prefix⟩
  have hMc : Mᶜ.card = k := by
    have := Finset.card_add_card_compl M; rw [Fintype.card_fin, hM] at this; omega
  simp only [hMc, ↓reduceDIte]
  unfold dyckSum
  rw [Finset.mul_sum]
  let eM := M.orderIsoOfFin hM
  let eMc := Mᶜ.orderIsoOfFin hMc
  symm
  refine Finset.sum_bij (fun p _ ↦ mkSpiral rFin M hM p.1 p.2) ?_ ?_ ?_ ?_
  · -- Maps into `U.filter (fun u ↦ getM u = M)`
    rintro ⟨α, β⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hdyck⟩
    rcases Finset.mem_product.mp hmem with ⟨hα, hβ⟩
    have hα_sub := mem_lowerInterval.mp hα
    have hβ_sub := mem_lowerInterval.mp hβ
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_⟩, ?_⟩
    · intro ⟨a, b⟩ hab
      rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hltv := Fin.lt_def.mp hlt
      rw [mem_invSet_genSpiralPerm]
      refine ⟨hlt, ?_⟩
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, mkSpiral_symm_zero] at hpos
        by_cases hb1 : b.val % 2 = 1
        · exact Or.inl ⟨ha0, hb1⟩
        · exfalso
          let y : Fin k := ⟨(b.val - 2) / 2, by omega⟩
          have hb_eq : b = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
          rw [hb_eq, mkSpiral_symm_even (hMc := hMc)] at hpos
          have hq_lt : ((eMc (β.symm y)).val).val < r := by
            have := (succAbove_lt_iff rFin (eMc (β.symm y)).val).mp hpos; exact this
          exact Finset.mem_compl.mp (eMc (β.symm y)).property (hM_prefix _ hq_lt)
      · by_cases ha1 : a.val % 2 = 1 <;> by_cases hb1 : b.val % 2 = 1
        · let x : Fin k := ⟨a.val / 2, by omega⟩
          let y : Fin k := ⟨b.val / 2, by omega⟩
          have ha_eq : a = ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
          have hb_eq : b = ⟨2 * y.val + 1, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
          rw [ha_eq, hb_eq, mkSpiral_symm_odd, mkSpiral_symm_odd] at hpos
          have hxy : (x, y) ∈ invSet α := mem_invSet_mk.mpr
            ⟨Fin.lt_def.mpr (by dsimp [x, y]; omega),
              eM.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.succAbove_lt_succAbove_iff.mp hpos))⟩
          exact Or.inr (Or.inl ⟨ha1, hb1, hα_sub hxy⟩)
        · exfalso
          let x : Fin k := ⟨a.val / 2, by omega⟩
          let y : Fin k := ⟨(b.val - 2) / 2, by omega⟩
          have ha_eq : a = ⟨2 * x.val + 1, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
          have hb_eq : b = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
          rw [ha_eq, hb_eq, mkSpiral_symm_odd, mkSpiral_symm_even (hMc := hMc)] at hpos
          have hq := Fin.succAbove_lt_succAbove_iff.mp hpos
          have hlt' := hdyck (α.symm x) (β.symm y) ((spiralCutoff_le_iff M hM hMc _ _).mpr hq)
          rw [α.apply_symm_apply, β.apply_symm_apply] at hlt'; dsimp [x, y] at hlt'; omega
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hb1⟩))
        · let x : Fin k := ⟨(a.val - 2) / 2, by omega⟩
          let y : Fin k := ⟨(b.val - 2) / 2, by omega⟩
          have ha_eq : a = ⟨2 * x.val + 2, by have := x.isLt; omega⟩ := Fin.ext (by dsimp [x]; omega)
          have hb_eq : b = ⟨2 * y.val + 2, by have := y.isLt; omega⟩ := Fin.ext (by dsimp [y]; omega)
          have hpos' : (mkSpiral rFin M hM α β).symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ <
              (mkSpiral rFin M hM α β).symm ⟨2 * x.val + 2, by have := x.isLt; omega⟩ := by
            rwa [← ha_eq, ← hb_eq]
          rw [mkSpiral_symm_even (hMc := hMc), mkSpiral_symm_even (hMc := hMc)] at hpos'
          have hxy : (x, y) ∈ invSet β := mem_invSet_mk.mpr
            ⟨Fin.lt_def.mpr (by dsimp [x, y]; omega),
              eMc.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (Fin.succAbove_lt_succAbove_iff.mp hpos'))⟩
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hβ_sub hxy⟩))
    · rw [mkSpiral_symm_zero]
    · ext q; simp only [getM, Finset.mem_filter, Finset.mem_univ, true_and]
      change (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove q)).val % 2 = 1 ↔ q ∈ M
      rw [insertFin_apply_succAbove]
      by_cases hq : q ∈ M <;> simp [hq]
  · -- Injective
    rintro ⟨α₁, β₁⟩ _ ⟨α₂, β₂⟩ _ heq
    have hα : α₁ = α₂ := by
      ext i
      have h := congrArg (fun u : Perm (Fin (2 * k + 1)) ↦ (u (rFin.succAbove (eM i).val)).val) heq
      change (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove (eM i).val)).val =
        (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove (eM i).val)).val at h
      simp only [insertFin_apply_succAbove, (eM i).property, ↓reduceDIte] at h
      have hsub : (⟨(eM i).val, (eM i).property⟩ : {z // z ∈ M}) = eM i := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply] at h; omega
    have hβ : β₁ = β₂ := by
      ext j
      have h := congrArg (fun u : Perm (Fin (2 * k + 1)) ↦ (u (rFin.succAbove (eMc j).val)).val) heq
      have hnot : (eMc j).val ∉ M := Finset.mem_compl.mp (eMc j).property
      change (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove (eMc j).val)).val =
        (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove (eMc j).val)).val at h
      simp only [insertFin_apply_succAbove, hnot, ↓reduceDIte] at h
      have hsub : (⟨(eMc j).val, Finset.mem_compl.mpr hnot⟩ : {z // z ∈ Mᶜ}) = eMc j := Subtype.ext rfl
      rw [hsub, OrderIso.symm_apply_apply] at h; omega
    exact Prod.ext hα hβ
  · -- Surjective
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huU, hgetM⟩
    rcases Finset.mem_filter.mp huU with ⟨hu_low, hur⟩
    have hur_eq : u.symm ⟨0, by omega⟩ = rFin := Fin.ext hur
    have hsub : invSet u ⊆ invSet (genSpiralPerm τ) := mem_lowerInterval.mp hu_low
    have hq_odd : ∀ q : Fin (2 * k), q ∈ M ↔ (u (rFin.succAbove q)).val % 2 = 1 := by
      intro q; rw [← hgetM]; simp [getM]
    have hq_ne0 : ∀ q : Fin (2 * k), (u (rFin.succAbove q)).val ≠ 0 := by
      intro q h0
      have : rFin.succAbove q = u.symm ⟨0, by omega⟩ :=
        u.injective ((Fin.ext h0).trans (u.apply_symm_apply _).symm)
      rw [hur_eq] at this
      exact Fin.succAbove_ne rFin q this
    let α : Perm (Fin k) :=
      { toFun := fun i ↦ ⟨(u (rFin.succAbove (eM i).val)).val / 2, by
          have := (u (rFin.succAbove (eM i).val)).isLt
          have := (hq_odd _).mp (eM i).property; omega⟩
        invFun := fun x ↦
          have hne : u.symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ ≠ rFin := by
            intro h; rw [← hur_eq] at h
            have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
          let q := Classical.choose (Fin.exists_succAbove_eq hne)
          have hq : rFin.succAbove q = u.symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ :=
            Classical.choose_spec (Fin.exists_succAbove_eq hne)
          have hqM : q ∈ M := (hq_odd q).mpr (by rw [hq, u.apply_symm_apply]; dsimp; omega)
          eM.symm ⟨q, hqM⟩
        left_inv := fun i ↦ by
          have hodd := (hq_odd _).mp (eM i).property
          have hv : (⟨2 * ((u (rFin.succAbove (eM i).val)).val / 2) + 1,
              by have := (u (rFin.succAbove (eM i).val)).isLt; omega⟩ : Fin (2 * k + 1)) =
              u (rFin.succAbove (eM i).val) := Fin.ext (by dsimp; omega)
          have hne : u.symm ⟨2 * ((u (rFin.succAbove (eM i).val)).val / 2) + 1,
              by have := (u (rFin.succAbove (eM i).val)).isLt; omega⟩ ≠ rFin := by
            rw [hv, u.symm_apply_apply]; exact Fin.succAbove_ne rFin _
          have hspec' : rFin.succAbove (Classical.choose (Fin.exists_succAbove_eq hne)) =
              rFin.succAbove (eM i).val := by
            rw [Classical.choose_spec (Fin.exists_succAbove_eq hne), hv, u.symm_apply_apply]
          have hqeq : Classical.choose (Fin.exists_succAbove_eq hne) = (eM i).val :=
            Fin.succAbove_right_injective hspec'
          exact (OrderIso.symm_apply_eq eM).mpr (Subtype.ext hqeq)
        right_inv := fun x ↦ by
          have hne : u.symm ⟨2 * x.val + 1, by have := x.isLt; omega⟩ ≠ rFin := by
            intro h; rw [← hur_eq] at h
            have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
          have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          ext; change (u (rFin.succAbove (eM (eM.symm _)).val)).val / 2 = x.val
          rw [OrderIso.apply_symm_apply]; dsimp only
          rw [hspec, u.apply_symm_apply]; dsimp; omega }
    let β : Perm (Fin k) :=
      { toFun := fun j ↦ ⟨((u (rFin.succAbove (eMc j).val)).val - 2) / 2, by
          have := (u (rFin.succAbove (eMc j).val)).isLt
          have := hq_ne0 (eMc j).val
          have hnot : ¬ (u (rFin.succAbove (eMc j).val)).val % 2 = 1 :=
            fun h ↦ Finset.mem_compl.mp (eMc j).property ((hq_odd _).mpr h)
          omega⟩
        invFun := fun y ↦
          have hne : u.symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ ≠ rFin := by
            intro h; rw [← hur_eq] at h
            have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
          let q := Classical.choose (Fin.exists_succAbove_eq hne)
          have hq : rFin.succAbove q = u.symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ :=
            Classical.choose_spec (Fin.exists_succAbove_eq hne)
          have hqMc : q ∈ Mᶜ := Finset.mem_compl.mpr fun h ↦ by
            have := (hq_odd q).mp h; rw [hq, u.apply_symm_apply] at this; dsimp at this; omega
          eMc.symm ⟨q, hqMc⟩
        left_inv := fun j ↦ by
          have hne0 := hq_ne0 (eMc j).val
          have hnot : ¬ (u (rFin.succAbove (eMc j).val)).val % 2 = 1 :=
            fun h ↦ Finset.mem_compl.mp (eMc j).property ((hq_odd _).mpr h)
          have hv : (⟨2 * (((u (rFin.succAbove (eMc j).val)).val - 2) / 2) + 2,
              by have := (u (rFin.succAbove (eMc j).val)).isLt; omega⟩ : Fin (2 * k + 1)) =
              u (rFin.succAbove (eMc j).val) := Fin.ext (by dsimp; omega)
          have hne : u.symm ⟨2 * (((u (rFin.succAbove (eMc j).val)).val - 2) / 2) + 2,
              by have := (u (rFin.succAbove (eMc j).val)).isLt; omega⟩ ≠ rFin := by
            rw [hv, u.symm_apply_apply]; exact Fin.succAbove_ne rFin _
          have hspec' : rFin.succAbove (Classical.choose (Fin.exists_succAbove_eq hne)) =
              rFin.succAbove (eMc j).val := by
            rw [Classical.choose_spec (Fin.exists_succAbove_eq hne), hv, u.symm_apply_apply]
          have hqeq : Classical.choose (Fin.exists_succAbove_eq hne) = (eMc j).val :=
            Fin.succAbove_right_injective hspec'
          exact (OrderIso.symm_apply_eq eMc).mpr (Subtype.ext hqeq)
        right_inv := fun y ↦ by
          have hne : u.symm ⟨2 * y.val + 2, by have := y.isLt; omega⟩ ≠ rFin := by
            intro h; rw [← hur_eq] at h
            have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
          have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
          ext; change ((u (rFin.succAbove (eMc (eMc.symm _)).val)).val - 2) / 2 = y.val
          rw [OrderIso.apply_symm_apply]; dsimp only
          rw [hspec, u.apply_symm_apply]; dsimp; omega }
    have hu_eq : mkSpiral rFin M hM α β = u := by
      ext p
      by_cases hp : p = rFin
      · subst hp
        change (insertFin rFin ⟨0, by omega⟩ _ rFin).val = (u rFin).val
        rw [insertFin_apply_same, ← hur_eq, u.apply_symm_apply]
      · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
        change (insertFin rFin ⟨0, by omega⟩ _ (rFin.succAbove q)).val = (u (rFin.succAbove q)).val
        rw [insertFin_apply_succAbove]
        by_cases hq : q ∈ M
        · simp only [hq, ↓reduceDIte]
          have hodd := (hq_odd q).mp hq
          change 2 * ((u (rFin.succAbove (eM (eM.symm ⟨q, hq⟩)).val)).val / 2) + 1 = _
          rw [OrderIso.apply_symm_apply]; dsimp only; omega
        · simp only [hq, ↓reduceDIte]
          have hne0 := hq_ne0 q
          have hnot : ¬ (u (rFin.succAbove q)).val % 2 = 1 := fun h ↦ hq ((hq_odd q).mpr h)
          change 2 * (((u (rFin.succAbove (eMc (eMc.symm ⟨q, Finset.mem_compl.mpr hq⟩)).val)).val - 2) / 2) + 2 = _
          rw [OrderIso.apply_symm_apply]; dsimp only; omega
    have hsub_mk : invSet (mkSpiral rFin M hM α β) ⊆ invSet (genSpiralPerm τ) := by
      rw [hu_eq]; exact hsub
    refine ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr ?_, mem_lowerInterval.mpr ?_⟩, ?_⟩, hu_eq⟩
    · -- `invSet α ⊆ invSet τ`
      intro ⟨x, y⟩ hxy
      rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
      have hinv : (⟨2 * x.val + 1, by have := x.isLt; omega⟩, ⟨2 * y.val + 1, by have := y.isLt; omega⟩) ∈
          invSet (genSpiralPerm τ) := by
        apply hsub_mk; rw [mem_invSet_mk]
        refine ⟨Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h1; omega), ?_⟩
        rw [mkSpiral_symm_odd, mkSpiral_symm_odd]
        exact Fin.succAbove_lt_succAbove_iff.mpr (Subtype.coe_lt_coe.mpr (eM.strictMono h2))
      rcases (mem_invSet_genSpiralPerm τ _ _).mp hinv with ⟨_, h⟩
      rcases h with ⟨h0, _⟩ | ⟨_, _, hτ⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _⟩
      · dsimp at h0; omega
      · convert hτ using 1; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      · dsimp at h2; omega
      · dsimp at h2; omega
    · -- `invSet β ⊆ invSet (τ * reversePerm)`
      intro ⟨x, y⟩ hxy
      rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
      have hinv : (⟨2 * x.val + 2, by have := x.isLt; omega⟩, ⟨2 * y.val + 2, by have := y.isLt; omega⟩) ∈
          invSet (genSpiralPerm τ) := by
        apply hsub_mk; rw [mem_invSet_mk]
        refine ⟨Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h1; omega), ?_⟩
        rw [mkSpiral_symm_even (hMc := hMc), mkSpiral_symm_even (hMc := hMc)]
        exact Fin.succAbove_lt_succAbove_iff.mpr (Subtype.coe_lt_coe.mpr (eMc.strictMono h2))
      rcases (mem_invSet_genSpiralPerm τ _ _).mp hinv with ⟨_, h⟩
      rcases h with ⟨h0, _⟩ | ⟨h1', _, _⟩ | ⟨_, _, _, hτ⟩ | ⟨_, _, h1'⟩
      · dsimp at h0; omega
      · dsimp at h1'; omega
      · convert hτ using 1; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      · dsimp at h1'; omega
    · -- Dyck condition
      intro i j hcj
      have hlt_q := (spiralCutoff_le_iff M hM hMc i j).mp hcj
      by_contra hle
      push Not at hle
      dsimp only at hle
      have hinv : (⟨2 * (α i).val + 1, by have := (α i).isLt; omega⟩,
          ⟨2 * (β j).val + 2, by have := (β j).isLt; omega⟩) ∈ invSet (genSpiralPerm τ) := by
        apply hsub_mk; rw [mem_invSet_mk]
        refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        rw [mkSpiral_symm_odd, mkSpiral_symm_even (hMc := hMc), α.symm_apply_apply, β.symm_apply_apply]
        exact Fin.succAbove_lt_succAbove_iff.mpr hlt_q
      rcases (mem_invSet_genSpiralPerm τ _ _).mp hinv with ⟨_, h⟩
      rcases h with ⟨h0, _⟩ | ⟨_, h1', _⟩ | ⟨_, h2, _, _⟩ | ⟨_, h2, _⟩
      · change 2 * (α i).val + 1 = 0 at h0; omega
      · change (2 * (β j).val + 2) % 2 = 1 at h1'; omega
      · change (2 * (α i).val + 1) % 2 = 0 at h2; omega
      · change (2 * (α i).val + 1) % 2 = 0 at h2; omega
  · -- Weight match
    rintro ⟨α, β⟩ hp
    have hdyck := (Finset.mem_filter.mp hp).2
    rw [length_mkSpiral rFin M hM hMc α β hdyck]
    dsimp [rFin]; simp only [pow_add]; ring

/-! ## Section 4: Universal Separable-Core Spiral Invariance Theorem & Orbit #5 (`2635174`) -/

/-- **Universal Separable-Core Spiral Invariance Theorem (Refined `r`-Slice Form)**:
for EVERY `k : ℕ`, EVERY separable permutation `τ : Perm (Fin k)`, and EVERY `r ≤ k`,
$$\sum_{\substack{u \in \Lambda_{\Sigma(\tau)} \\ (u^{-1}(0)).\mathrm{val} = r}} X^{\ell(u)}
  = \mathrm{spiralTerm}\; k\; r.$$ -/
public theorem rankGenLower_genSpiralPerm_posZero_eq {k : ℕ} {τ : Perm (Fin k)}
    (hsep : IsSeparable τ) (r : ℕ) (hr : r ≤ k) :
    (∑ u ∈ (lowerInterval (genSpiralPerm τ)).filter (fun u ↦ (u.symm ⟨0, by omega⟩).val = r),
        (Polynomial.X : Polynomial ℤ) ^ length u) =
      spiralTerm k r := by
  calc _ = ∑ M ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
            (fun M ↦ M.card = k ∧ ∀ p : Fin (2 * k), p.val < r → p ∈ M),
          if hMc : Mᶜ.card = k then
            (Polynomial.X : Polynomial ℤ) ^ (r + (pairLtCount k - shuffleCrossInv Mᶜ)) *
              dyckSum τ (spiralCutoff M hMc)
          else 0 := rankGenLower_genSpiralPerm_posZero_eq_sum τ r hr
    _ = ∑ M ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))).filter
            (fun M ↦ M.card = k ∧ ∀ p : Fin (2 * k), p.val < r → p ∈ M),
          if hMc : Mᶜ.card = k then
            (Polynomial.X : Polynomial ℤ) ^ (r + (pairLtCount k - shuffleCrossInv Mᶜ)) *
              dyckSum (1 : Perm (Fin k)) (spiralCutoff M hMc)
          else 0 := by
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        split_ifs with hMc
        · rw [dyckSum_eq_dyckSum_one_of_separable hsep (spiralCutoff_monotone M hMc)]
        · rfl
    _ = ∑ u ∈ (lowerInterval (genSpiralPerm (1 : Perm (Fin k)))).filter
            (fun u ↦ (u.symm ⟨0, by omega⟩).val = r),
          (Polynomial.X : Polynomial ℤ) ^ length u :=
        (rankGenLower_genSpiralPerm_posZero_eq_sum (1 : Perm (Fin k)) r hr).symm
    _ = spiralTerm k r := by
        rw [genSpiralPerm_one]
        exact rankGenLower_spiralPerm_posZero_eq k r hr

/-- **Universal Separable-Core Spiral Invariance Theorem**:
for EVERY `k : ℕ` and EVERY separable permutation `τ : Perm (Fin k)`,
$$F(\Lambda_{\Sigma(\tau)}, q) = \prod_{j=1}^{k} [2j]_q.$$ -/
public theorem rankGenLower_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    rankGenLower (genSpiralPerm τ) = ∏ j ∈ Finset.range k, qInt (2 * (j + 1)) := by
  rw [rankGenLower, ← Finset.sum_fiberwise_of_maps_to
    (g := fun u : Perm (Fin (2 * k + 1)) ↦ (u.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 1))]
  · calc _ = ∑ r ∈ Finset.range (k + 1), spiralTerm k r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          exact rankGenLower_genSpiralPerm_posZero_eq hsep r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ = ∏ j ∈ Finset.range k, qInt (2 * (j + 1)) := spiralSum_eq_prod_qInt k
  · intro u hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_genSpiralPerm hu))

public theorem dividesQFact_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    DividesQFact (genSpiralPerm τ) := by
  rw [DividesQFact, rankGenLower_genSpiralPerm hsep, ← rankGenLower_spiralPerm]
  exact dividesQFact_spiralPerm k

public theorem isCyclotomicProduct_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsCyclotomicProduct (rankGenLower (genSpiralPerm τ)) := by
  rw [rankGenLower_genSpiralPerm hsep, ← rankGenLower_spiralPerm]
  exact isCyclotomicProduct_spiralPerm k

public theorem isRankSymmetric_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsRankSymmetric (genSpiralPerm τ) := by
  rw [IsRankSymmetric, rankGenLower_genSpiralPerm hsep, ← rankGenLower_spiralPerm]
  exact isRankSymmetric_spiralPerm k

public theorem isRankSymmetricUnimodal_genSpiralPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsRankSymmetricUnimodal (genSpiralPerm τ) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_genSpiralPerm hsep, ← rankGenLower_spiralPerm]
  exact isRankSymmetricUnimodal_spiralPerm k

private lemma isSeparable_of_le_three {n : ℕ} (hn : n ≤ 3) (π : Perm (Fin n)) : IsSeparable π := by
  have hno : ∀ σ : Perm (Fin 4), ¬ ContainsPattern π σ := by
    rintro σ ⟨f, _⟩
    have h01 := Fin.lt_def.mp (f.strictMono (show (⟨0, by omega⟩ : Fin 4) < ⟨1, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega)))
    have h12 := Fin.lt_def.mp (f.strictMono (show (⟨1, by omega⟩ : Fin 4) < ⟨2, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega)))
    have h23 := Fin.lt_def.mp (f.strictMono (show (⟨2, by omega⟩ : Fin 4) < ⟨3, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega)))
    have h3 := (f ⟨3, by omega⟩).isLt
    omega
  exact ⟨hno _, hno _⟩

/-- The separable core `132 = 1 ⊕ (1 ⊖ 1) ∈ S_3`, whose generalized spiral `Σ(132) = 2641573`
is `D_4`-equivalent to **Orbit #5** (`2635174`) of `S_7`! -/
public def perm132 : Perm (Fin 3) :=
  directSumPerm (1 : Perm (Fin 1)) (reversePerm : Perm (Fin 2))

public lemma isSeparable_perm132 : IsSeparable perm132 :=
  isSeparable_of_le_three (by omega) _

/-- **Orbit #5** of the 7 simple rank-symmetric orbits in `S_7`: `2635174` (0-indexed `(1,5,2,4,0,6,3)`),
realized as the reverse-complement inverse of `Σ(132) = 2641573`. -/
public def perm2635174 : Perm (Fin 7) :=
  reversePerm * (genSpiralPerm perm132)⁻¹ * reversePerm

public theorem rankGenLower_perm2635174 :
    rankGenLower perm2635174 = qInt 2 * qInt 4 * qInt 6 := by
  have hinv : rankGenLower (genSpiralPerm perm132)⁻¹ = rankGenLower (genSpiralPerm perm132) :=
    ((isRankSymmetric_iff_rankGenLower_inv _).mp (isRankSymmetric_genSpiralPerm isSeparable_perm132)).symm
  rw [perm2635174, rankGenLower_conj_reversePerm, hinv,
      rankGenLower_genSpiralPerm isSeparable_perm132]
  simp [Finset.prod_range_succ]

public theorem dividesQFact_perm2635174 : DividesQFact perm2635174 := by
  have hinv : rankGenLower (genSpiralPerm perm132)⁻¹ = rankGenLower (genSpiralPerm perm132) :=
    ((isRankSymmetric_iff_rankGenLower_inv _).mp (isRankSymmetric_genSpiralPerm isSeparable_perm132)).symm
  rw [DividesQFact, perm2635174, rankGenLower_conj_reversePerm, hinv]
  exact dividesQFact_genSpiralPerm isSeparable_perm132

public theorem isRankSymmetricUnimodal_perm2635174 : IsRankSymmetricUnimodal perm2635174 := by
  have hinv : rankGenLower (genSpiralPerm perm132)⁻¹ = rankGenLower (genSpiralPerm perm132) :=
    ((isRankSymmetric_iff_rankGenLower_inv _).mp (isRankSymmetric_genSpiralPerm isSeparable_perm132)).symm
  rw [IsRankSymmetricUnimodal, perm2635174, rankGenLower_conj_reversePerm, hinv]
  exact isRankSymmetricUnimodal_genSpiralPerm isSeparable_perm132

private lemma isSimple_of_fin_forall {n : ℕ} (π : Perm (Fin n))
    (h : ∀ i j lo : Fin n, i.val < j.val → j.val - i.val + 1 < n →
      ¬ ∀ t : Fin n, (i.val ≤ t.val ∧ t.val ≤ j.val) ↔
        (lo.val ≤ (π t).val ∧ (π t).val ≤ lo.val + (j.val - i.val))) :
    IsSimple π := by
  intro i j lo hij hjn hlen hblk
  have hi : i < n := lt_trans hij hjn
  have hlo : lo < n := by
    have ht := (hblk ⟨i, hi⟩).mp ⟨le_refl _, le_of_lt hij⟩
    have hv := (π ⟨i, hi⟩).isLt
    omega
  exact h ⟨i, hi⟩ ⟨j, hjn⟩ ⟨lo, hlo⟩ hij hlen hblk

/-- `perm2635174` (`S_7` Orbit #5: `2635174`) is **simple**. -/
public theorem isSimple_perm2635174 : IsSimple perm2635174 :=
  isSimple_of_fin_forall perm2635174 (by decide)

/-- `perm2635174` (`S_7` Orbit #5) is **NOT separable**. -/
public theorem not_isSeparable_perm2635174 : ¬ IsSeparable perm2635174 :=
  not_isSeparable_of_isSimple (by omega) isSimple_perm2635174

/-- `perm2635174` (`S_7` Orbit #5) is **NOT an involution**. -/
public theorem not_involution_perm2635174 : perm2635174⁻¹ ≠ perm2635174 := by
  decide

/-- `perm2635174` (`S_7` Orbit #5) is **NOT an rc-involution**. -/
public theorem not_rcInvolution_perm2635174 :
    perm2635174⁻¹ ≠ reversePerm * perm2635174 * reversePerm := by
  decide

/-- `Λ_{2635174}` (`S_7` Orbit #5) is **NOT self-dual** (`adjPosDescentCount = 0 ≠ 1 = adjValDescentCount`). -/
public theorem not_isSelfDualLowerInterval_perm2635174 :
    ¬ IsSelfDualLowerInterval perm2635174 :=
  not_isSelfDualLowerInterval_of_adjValDescentCountB_ne (by decide)

/-! ## Section 5: Generalized `genRhoPerm τ` (Unifying Orbit #6 `3746152` & Orbit #7 `4627513`) -/

public def liftGenRhoVal {k : ℕ} (x : Fin (2 * k + 1)) : Fin (2 * k + 3) :=
  if h : x.val = 0 then ⟨1, by omega⟩ else ⟨x.val + 2, by have := x.isLt; omega⟩

private lemma liftGenRhoVal_val {k : ℕ} (x : Fin (2 * k + 1)) :
    (liftGenRhoVal x).val = if x.val = 0 then 1 else x.val + 2 := by
  unfold liftGenRhoVal; split_ifs <;> rfl

private lemma liftGenRhoVal_strictMono {k : ℕ} {x y : Fin (2 * k + 1)} :
    liftGenRhoVal x < liftGenRhoVal y ↔ x < y := by
  simp only [Fin.lt_def, liftGenRhoVal_val]; split_ifs <;> omega

private lemma liftGenRhoVal_injective {k : ℕ} : Function.Injective (@liftGenRhoVal k) := by
  intro x y h; have hv := congrArg Fin.val h; simp only [liftGenRhoVal_val] at hv
  apply Fin.ext; split_ifs at hv <;> omega

private lemma liftGenRhoVal_ne_zero {k : ℕ} (x : Fin (2 * k + 1)) :
    liftGenRhoVal x ≠ ⟨0, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftGenRhoVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftGenRhoVal_ne_two {k : ℕ} (x : Fin (2 * k + 1)) :
    liftGenRhoVal x ≠ ⟨2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp only [liftGenRhoVal_val] at hv
  by_cases hx : x.val = 0
  · simp [hx] at hv
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma exists_liftGenRhoVal_of_ne {k : ℕ} {v : Fin (2 * k + 3)}
    (h0 : v ≠ ⟨0, by omega⟩) (h2 : v ≠ ⟨2, by omega⟩) :
    ∃ x : Fin (2 * k + 1), liftGenRhoVal x = v := by
  have hv0 : v.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv2 : v.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
  have hvlt := v.isLt
  by_cases hv1 : v.val = 1
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftGenRhoVal_val, hv1])⟩
  · exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by
      simp only [liftGenRhoVal_val, show v.val - 2 ≠ 0 by omega, ↓reduceIte]; omega)⟩

/-- The generalized `26(c) \ 26(b)` permutation `ρ(τ) ∈ S_{2k+3}` built by lifting `Σ(τ)` via
`0 ↦ 1, x ≥ 1 ↦ x + 2` and appending `(0, 2)` at positions `(2k+1, 2k+2)`.
At `k = 2`: `τ = id` gives **Orbit #7 (`4627513`)**; `τ = w₀` gives `6425713`, which is
`D_4`-equivalent to **Orbit #6 (`3746152`)**! -/
public def genRhoPerm {k : ℕ} (τ : Perm (Fin k)) : Perm (Fin (2 * k + 3)) where
  toFun i :=
    if h1 : i.val < 2 * k + 1 then liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)
    else if h2 : i.val = 2 * k + 1 then ⟨0, by omega⟩
    else ⟨2, by omega⟩
  invFun v :=
    if h0 : v.val = 0 then ⟨2 * k + 1, by omega⟩
    else if h2 : v.val = 2 then ⟨2 * k + 2, by omega⟩
    else
      let x : Fin (2 * k + 1) := if v.val = 1 then ⟨0, by omega⟩ else ⟨v.val - 2, by have := v.isLt; omega⟩
      ⟨((genSpiralPerm τ).symm x).val, by have := ((genSpiralPerm τ).symm x).isLt; omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; dsimp only
    by_cases h1 : i.val < 2 * k + 1
    · simp only [h1, ↓reduceDIte]
      have hne0 : (liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)).val ≠ 0 :=
        fun h ↦ liftGenRhoVal_ne_zero _ (Fin.ext h)
      have hne2 : (liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)).val ≠ 2 :=
        fun h ↦ liftGenRhoVal_ne_two _ (Fin.ext h)
      simp only [hne0, hne2, ↓reduceDIte]
      have hx : (if (liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)).val = 1 then (⟨0, by omega⟩ : Fin (2 * k + 1))
          else ⟨(liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)).val - 2, by
            have := (liftGenRhoVal (genSpiralPerm τ ⟨i.val, h1⟩)).isLt; omega⟩) =
          genSpiralPerm τ ⟨i.val, h1⟩ := by
        ext; simp only [liftGenRhoVal_val]; split_ifs <;> dsimp <;> omega
      rw [hx, (genSpiralPerm τ).symm_apply_apply]
    · by_cases h2 : i.val = 2 * k + 1
      · simp [h2]
      · simp [h1, h2]; omega
  right_inv v := by
    have hv := v.isLt
    ext; dsimp only
    by_cases h0 : v.val = 0
    · simp [h0]
    · by_cases h2 : v.val = 2
      · simp [h2]
      · simp only [h0, h2, ↓reduceDIte]
        set x : Fin (2 * k + 1) := if v.val = 1 then ⟨0, by omega⟩ else ⟨v.val - 2, by omega⟩
        have hlt : ((genSpiralPerm τ).symm x).val < 2 * k + 1 := ((genSpiralPerm τ).symm x).isLt
        change (if h1' : ((genSpiralPerm τ).symm x).val < 2 * k + 1 then _ else _ : Fin (2 * k + 3)).val = v.val
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨((genSpiralPerm τ).symm x).val, hlt⟩ : Fin (2 * k + 1)) = (genSpiralPerm τ).symm x :=
          Fin.ext rfl
        rw [hfin, (genSpiralPerm τ).apply_symm_apply, liftGenRhoVal_val]
        by_cases hv1 : v.val = 1
        · simp [x, hv1]
        · have hv2 : v.val - 2 ≠ 0 := by omega
          simp [x, hv1, hv2]; omega

private lemma mem_invSet_genRhoPerm_lift {k : ℕ} (τ : Perm (Fin k)) (x y : Fin (2 * k + 1)) :
    (liftGenRhoVal x, liftGenRhoVal y) ∈ invSet (genRhoPerm τ) ↔ (x, y) ∈ invSet (genSpiralPerm τ) := by
  have hsymm : ∀ z : Fin (2 * k + 1),
      ((genRhoPerm τ).symm (liftGenRhoVal z)).val = ((genSpiralPerm τ).symm z).val := by
    intro z
    have hne0 : (liftGenRhoVal z).val ≠ 0 := fun h ↦ liftGenRhoVal_ne_zero z (Fin.ext h)
    have hne2 : (liftGenRhoVal z).val ≠ 2 := fun h ↦ liftGenRhoVal_ne_two z (Fin.ext h)
    change (if h0 : (liftGenRhoVal z).val = 0 then _ else if h2 : (liftGenRhoVal z).val = 2 then _ else _ : Fin (2 * k + 3)).val = _
    simp only [hne0, hne2, ↓reduceDIte]
    have hz : (if (liftGenRhoVal z).val = 1 then (⟨0, by omega⟩ : Fin (2 * k + 1))
        else ⟨(liftGenRhoVal z).val - 2, by have := (liftGenRhoVal z).isLt; omega⟩) = z := by
      ext; simp only [liftGenRhoVal_val]; split_ifs <;> dsimp <;> omega
    rw [hz]
  rw [mem_invSet_mk, mem_invSet_mk, liftGenRhoVal_strictMono]
  simp only [Fin.lt_def, hsymm]

private lemma mem_invSet_genRhoPerm_zero {k : ℕ} (τ : Perm (Fin k)) (b : Fin (2 * k + 3)) (hb : 0 < b.val) :
    (⟨0, by omega⟩, b) ∈ invSet (genRhoPerm τ) ↔ b.val ≠ 2 := by
  rw [mem_invSet_mk]
  have h0 : ((genRhoPerm τ).symm ⟨0, by omega⟩).val = 2 * k + 1 := rfl
  constructor
  · rintro ⟨_, hpos⟩ hb2
    have h2 : ((genRhoPerm τ).symm b).val = 2 * k + 2 := by
      have : b = ⟨2, by omega⟩ := Fin.ext hb2; rw [this]; rfl
    have := Fin.lt_def.mp hpos; omega
  · intro hb2
    refine ⟨Fin.lt_def.mpr hb, Fin.lt_def.mpr ?_⟩
    rw [h0]
    obtain ⟨y, hy⟩ := exists_liftGenRhoVal_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ hb2 (congrArg Fin.val h))
    rw [← hy]
    have hne0 : (liftGenRhoVal y).val ≠ 0 := fun h ↦ liftGenRhoVal_ne_zero y (Fin.ext h)
    have hne2 : (liftGenRhoVal y).val ≠ 2 := fun h ↦ liftGenRhoVal_ne_two y (Fin.ext h)
    change (if h0 : (liftGenRhoVal y).val = 0 then _ else if h2 : (liftGenRhoVal y).val = 2 then _ else _ : Fin (2 * k + 3)).val < _
    simp only [hne0, hne2, ↓reduceDIte]
    exact ((genSpiralPerm τ).symm _).isLt

private lemma mem_invSet_genRhoPerm_two {k : ℕ} (τ : Perm (Fin k)) (b : Fin (2 * k + 3)) (hb : 2 < b.val) :
    (⟨2, by omega⟩, b) ∈ invSet (genRhoPerm τ) := by
  rw [mem_invSet_mk]
  have h2 : ((genRhoPerm τ).symm ⟨2, by omega⟩).val = 2 * k + 2 := rfl
  refine ⟨Fin.lt_def.mpr hb, Fin.lt_def.mpr ?_⟩
  rw [h2]
  have hb0 : b.val ≠ 0 := by omega
  have hb2 : b.val ≠ 2 := by omega
  change (if h0 : b.val = 0 then _ else if h2 : b.val = 2 then _ else _ : Fin (2 * k + 3)).val < _
  simp only [hb0, hb2, ↓reduceDIte]
  have := ((genSpiralPerm τ).symm (if b.val = 1 then ⟨0, by omega⟩ else ⟨b.val - 2, by have := b.isLt; omega⟩)).isLt
  omega

private lemma not_mem_invSet_genRhoPerm_one_two {k : ℕ} (τ : Perm (Fin k)) :
    (⟨1, by omega⟩, ⟨2, by omega⟩) ∉ invSet (genRhoPerm τ) := by
  intro h
  have hpos := Fin.lt_def.mp (mem_invSet_mk.mp h).2
  have h2 : ((genRhoPerm τ).symm ⟨2, by omega⟩).val = 2 * k + 2 := rfl
  have h1 : ((genRhoPerm τ).symm ⟨1, by omega⟩).val < 2 * k + 1 := by
    change ((genSpiralPerm τ).symm ⟨0, by omega⟩).val < 2 * k + 1
    exact ((genSpiralPerm τ).symm _).isLt
  omega

/-- **Universal Generalized `ρ(τ)` Theorem**:
for EVERY `k : ℕ` and EVERY separable permutation `τ : Perm (Fin k)`,
$$F(\Lambda_{\rho(\tau)}, q) = [2k+2]_q \prod_{j=0}^{k-1} [2j+4]_q
  = [4]_q [6]_q \cdots [2k]_q [2k+2]_q^2.$$ -/
public theorem rankGenLower_genRhoPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    rankGenLower (genRhoPerm τ) =
      qInt (2 * k + 2) * ∏ j ∈ Finset.range k, qInt (2 * (j + 2)) := by
  classical
  rw [← rhoSum_eq_prod_qInt k]
  let T : Finset (Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) :=
    (lowerInterval (genSpiralPerm τ) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      (t.1.symm ⟨0, by omega⟩).val < t.2.1.val ∧ t.2.2.val ≤ t.2.1.val
  let mkFun (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) :
      Fin (2 * k + 3) → Fin (2 * k + 3) :=
    insertFin t.2.2 ⟨0, by omega⟩
      (insertFin t.2.1 ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (t.1 p)))
  have hmkFun_inj : ∀ t, Function.Injective (mkFun t) := by
    rintro ⟨v, j, i⟩ p₁ p₂ h
    dsimp only [mkFun] at h
    by_cases hp₁ : p₁ = i <;> by_cases hp₂ : p₂ = i
    · rw [hp₁, hp₂]
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [hp₁, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₂ : q₂ = j
      · rw [hq₂, insertFin_apply_same] at h; have := congrArg Fin.val h; dsimp at this; omega
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove] at h; exact absurd h.symm (liftGenRhoVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      rw [hp₂, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₁ : q₁ = j
      · rw [hq₁, insertFin_apply_same] at h; have := congrArg Fin.val h; dsimp at this; omega
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [insertFin_apply_succAbove] at h; exact absurd h (liftGenRhoVal_ne_zero _)
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1
      by_cases hq₁ : q₁ = j <;> by_cases hq₂ : q₂ = j
      · rw [hq₁, hq₂]
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [hq₁, insertFin_apply_same, insertFin_apply_succAbove] at h
        exact absurd h.symm (liftGenRhoVal_ne_two _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [hq₂, insertFin_apply_same, insertFin_apply_succAbove] at h
        exact absurd h (liftGenRhoVal_ne_two _)
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
        congr 1; exact v.injective (liftGenRhoVal_injective h)
  let mkPerm (t : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3)) : Perm (Fin (2 * k + 3)) :=
    Equiv.ofBijective (mkFun t) ((Finite.injective_iff_bijective).mp (hmkFun_inj t))
  have hpeel_exists : ∀ u : Perm (Fin (2 * k + 3)),
      ∃ (v : Perm (Fin (2 * k + 1))) (j : Fin (2 * k + 2)) (i : Fin (2 * k + 3)),
        i = u.symm ⟨0, by omega⟩ ∧
        i.succAbove j = u.symm ⟨2, by omega⟩ ∧
        (∀ p : Fin (2 * k + 1), liftGenRhoVal (v p) = u (i.succAbove (j.succAbove p))) := by
    intro u
    let i := u.symm ⟨0, by omega⟩
    have h2ne : u.symm ⟨2, by omega⟩ ≠ i := by
      intro h; have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h2ne
    have hval_ex : ∀ p : Fin (2 * k + 1), ∃ x : Fin (2 * k + 1),
        liftGenRhoVal x = u (i.succAbove (j.succAbove p)) := by
      intro p
      apply exists_liftGenRhoVal_of_ne
      · intro h0
        have : i.succAbove (j.succAbove p) = i :=
          u.injective (h0.trans (u.apply_symm_apply ⟨0, by omega⟩).symm)
        exact Fin.succAbove_ne i _ this
      · intro h2
        have : i.succAbove (j.succAbove p) = i.succAbove j :=
          u.injective (h2.trans (by rw [hj, u.apply_symm_apply]))
        exact Fin.succAbove_ne j p (Fin.succAbove_right_injective this)
    let f : Fin (2 * k + 1) → Fin (2 * k + 1) := fun p ↦ Classical.choose (hval_ex p)
    have hf : ∀ p, liftGenRhoVal (f p) = u (i.succAbove (j.succAbove p)) :=
      fun p ↦ Classical.choose_spec (hval_ex p)
    have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
      have := congrArg liftGenRhoVal h; rw [hf, hf] at this
      exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective this))
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), j, i, rfl, hj, hf⟩
  let peel (u : Perm (Fin (2 * k + 3))) : Perm (Fin (2 * k + 1)) × Fin (2 * k + 2) × Fin (2 * k + 3) :=
    (Classical.choose (hpeel_exists u),
     Classical.choose (Classical.choose_spec (hpeel_exists u)),
     Classical.choose (Classical.choose_spec (Classical.choose_spec (hpeel_exists u))))
  have hpeel_spec : ∀ u : Perm (Fin (2 * k + 3)),
      (peel u).2.2 = u.symm ⟨0, by omega⟩ ∧
      (peel u).2.2.succAbove (peel u).2.1 = u.symm ⟨2, by omega⟩ ∧
      ∀ p : Fin (2 * k + 1), liftGenRhoVal ((peel u).1 p) =
        u ((peel u).2.2.succAbove ((peel u).2.1.succAbove p)) :=
    fun u ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpeel_exists u)))
  have hmkPerm_length : ∀ t ∈ T, length (mkPerm t) = length t.1 + (t.2.1.val - 1) + t.2.2.val := by
    rintro ⟨v, j, i⟩ ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hvj, _⟩
    dsimp only at hvj ⊢
    rw [← funcInv_perm (mkPerm (v, j, i))]
    change funcInv (insertFin i ⟨0, by omega⟩
      (insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (v p)))) = _
    rw [funcInv_insertFin, funcInv_insertFin]
    have hA : funcInv (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      congr 1; ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftGenRhoVal_strictMono]
    have hB1 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        p.val < j.val ∧ ⟨2, by omega⟩ < liftGenRhoVal (v p)).card = j.val - 1 := by
      let Slt := (Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦ p.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro p hp; exact ⟨p.val, Finset.mem_range.mpr (Finset.mem_filter.mp hp).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have h0mem : v.symm ⟨0, by omega⟩ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have heq_erase :
          ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
              p.val < j.val ∧ ⟨2, by omega⟩ < liftGenRhoVal (v p)) =
          Slt.erase (v.symm ⟨0, by omega⟩) := by
        ext p; simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpj, hgt⟩; refine ⟨?_, hpj⟩
          intro hpeq; rw [hpeq, v.apply_symm_apply] at hgt
          have := Fin.lt_def.mp hgt; simp [liftGenRhoVal_val] at this
        · rintro ⟨hpne, hpj⟩; refine ⟨hpj, ?_⟩
          have hvne : (v p).val ≠ 0 := fun h ↦ hpne (v.injective (by rw [v.apply_symm_apply]; exact Fin.ext h))
          rw [Fin.lt_def, liftGenRhoVal_val]; simp only [hvne, ↓reduceIte]; omega
      rw [heq_erase, Finset.card_erase_of_mem h0mem, hSlt_card]
    have hB2 : ((Finset.univ : Finset (Fin (2 * k + 1))).filter fun p ↦
        j.val ≤ p.val ∧ liftGenRhoVal (v p) < ⟨2, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hge, hlt⟩
      have hlt' := Fin.lt_def.mp hlt; simp only [liftGenRhoVal_val] at hlt'
      have hv0 : (v p).val = 0 := by split_ifs at hlt' <;> omega
      have hpeq : p = v.symm ⟨0, by omega⟩ := v.injective (by rw [v.apply_symm_apply]; exact Fin.ext hv0)
      rw [hpeq] at hge; omega
    have hC1 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        q.val < i.val ∧
          ⟨0, by omega⟩ < insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (v p)) q).card =
        i.val := by
      have hall : ∀ q : Fin (2 * k + 2),
          ⟨0, by omega⟩ < insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (v p)) q := by
        intro q
        by_cases hq : q = j
        · rw [hq, insertFin_apply_same]; exact Fin.lt_def.mpr (by dsimp; omega)
        · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
          rw [insertFin_apply_succAbove]
          exact Fin.lt_def.mpr (by rw [liftGenRhoVal_val]; split_ifs <;> dsimp <;> omega)
      calc _ = (Finset.range i.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := i.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hall _⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = i.val := Finset.card_range _
    have hC2 : ((Finset.univ : Finset (Fin (2 * k + 2))).filter fun q ↦
        i.val ≤ q.val ∧
          insertFin j ⟨2, by omega⟩ (fun p : Fin (2 * k + 1) ↦ liftGenRhoVal (v p)) q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h; exact absurd (Fin.lt_def.mp h.2) (by dsimp; omega)
    rw [hA, hB1, hB2, hC1, hC2]; omega
  have hpeel_mem : ∀ u ∈ lowerInterval (genRhoPerm τ), peel u ∈ T := by
    intro u hu
    have hsub : invSet u ⊆ invSet (genRhoPerm τ) := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin (2 * k + 3), a < b →
        (a, b) ∉ invSet (genRhoPerm τ) → u.symm a < u.symm b := by
      intro a b hab hnot
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have hle : u.symm a ≤ u.symm b := not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (u.symm.injective.ne (ne_of_lt hab))
    rcases hpeel_spec u with ⟨hi_eq, hj_eq, hv_eq⟩
    set v := (peel u).1; set j := (peel u).2.1; set i := (peel u).2.2
    have hv_low : v ∈ lowerInterval (genSpiralPerm τ) := by
      rw [mem_lowerInterval]
      intro ⟨x, y⟩ hxy
      rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
      rw [← mem_invSet_genRhoPerm_lift]
      apply hsub; rw [mem_invSet_mk]
      refine ⟨liftGenRhoVal_strictMono.mpr h1, ?_⟩
      have hux : u.symm (liftGenRhoVal x) = i.succAbove (j.succAbove (v.symm x)) := by
        have := hv_eq (v.symm x); rw [v.apply_symm_apply] at this
        exact u.injective (by rw [u.apply_symm_apply, this])
      have huy : u.symm (liftGenRhoVal y) = i.succAbove (j.succAbove (v.symm y)) := by
        have := hv_eq (v.symm y); rw [v.apply_symm_apply] at this
        exact u.injective (by rw [u.apply_symm_apply, this])
      rw [hux, huy]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h2)
    have hij : i.val ≤ j.val := by
      have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
        hnot_inv _ _ (Fin.lt_def.mpr (by dsimp; omega))
          (by rw [mem_invSet_genRhoPerm_zero τ ⟨2, by omega⟩ (by dsimp; omega)]; simp)
      rw [← hi_eq, ← hj_eq] at h02
      exact (lt_succAbove_iff i j).mp h02
    have hvj : (v.symm ⟨0, by omega⟩).val < j.val := by
      have h12 : u.symm ⟨1, by omega⟩ < u.symm ⟨2, by omega⟩ :=
        hnot_inv ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (1 : ℕ) < 2 by omega))
          (not_mem_invSet_genRhoPerm_one_two τ)
      have hu1 : u.symm ⟨1, by omega⟩ = i.succAbove (j.succAbove (v.symm ⟨0, by omega⟩)) := by
        have := hv_eq (v.symm ⟨0, by omega⟩); rw [v.apply_symm_apply] at this
        have hlift0 : liftGenRhoVal (k := k) ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [liftGenRhoVal_val])
        rw [hlift0] at this; exact u.injective (by rw [u.apply_symm_apply, this])
      rw [hu1, ← hj_eq] at h12
      exact (succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mp (Fin.succAbove_lt_succAbove_iff.mp h12)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hvj, hij⟩
  have hleft_inv : ∀ u : Perm (Fin (2 * k + 3)), mkPerm (peel u) = u := by
    intro u; rcases hpeel_spec u with ⟨hi_eq, hj_eq, hv_eq⟩
    apply Equiv.Perm.ext; intro p
    change insertFin (peel u).2.2 ⟨0, by omega⟩
      (insertFin (peel u).2.1 ⟨2, by omega⟩ (fun q ↦ liftGenRhoVal ((peel u).1 q))) p = u p
    by_cases hp : p = (peel u).2.2
    · rw [hp, insertFin_apply_same, hi_eq, u.apply_symm_apply]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
      rw [insertFin_apply_succAbove]
      by_cases hq : q = (peel u).2.1
      · rw [hq, insertFin_apply_same, hj_eq, u.apply_symm_apply]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [insertFin_apply_succAbove]; exact hv_eq r
  have hbij_sum :
      rankGenLower (genRhoPerm τ) =
        ∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val) := by
    rw [rankGenLower]
    refine Finset.sum_nbij' peel mkPerm hpeel_mem ?_ (fun u _ ↦ hleft_inv u) ?_ ?_
    · rintro ⟨v, j, i⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hvj, hij⟩
      have hv_sub : invSet v ⊆ invSet (genSpiralPerm τ) := mem_lowerInterval.mp (Finset.mem_product.mp ht_mem).1
      rw [mem_lowerInterval]
      intro ⟨a, b⟩ hab
      rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
      have hsymm0 : (mkPerm (v, j, i)).symm ⟨0, by omega⟩ = i := by
        apply (mkPerm (v, j, i)).injective; rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i; simp [mkFun, insertFin_apply_same]
      have hsymm2 : (mkPerm (v, j, i)).symm ⟨2, by omega⟩ = i.succAbove j := by
        apply (mkPerm (v, j, i)).injective; rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨2, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
        simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hsymmLift : ∀ x : Fin (2 * k + 1),
          (mkPerm (v, j, i)).symm (liftGenRhoVal x) = i.succAbove (j.succAbove (v.symm x)) := by
        intro x; apply (mkPerm (v, j, i)).injective; rw [(mkPerm (v, j, i)).apply_symm_apply]
        change liftGenRhoVal x = mkFun (v, j, i) (i.succAbove (j.succAbove (v.symm x)))
        simp [mkFun, insertFin_apply_succAbove]
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, mem_invSet_genRhoPerm_zero τ b (by have := Fin.lt_def.mp hlt; omega)]
        intro hb2; have hb_eq : b = ⟨2, by omega⟩ := Fin.ext hb2
        rw [ha_eq, hb_eq, hsymm0, hsymm2] at hpos
        exact lt_asymm hpos ((lt_succAbove_iff i j).mpr hij)
      · by_cases ha2 : a.val = 2
        · have ha_eq : a = ⟨2, by omega⟩ := Fin.ext ha2
          rw [ha_eq]; exact mem_invSet_genRhoPerm_two τ b (by have := Fin.lt_def.mp hlt; omega)
        · obtain ⟨x, hx⟩ := exists_liftGenRhoVal_of_ne (fun h ↦ ha0 (congrArg Fin.val h))
            (fun h ↦ ha2 (congrArg Fin.val h))
          by_cases hb2 : b.val = 2
          · have ha1 : a.val = 1 := by have := Fin.lt_def.mp hlt; omega
            have hx0 : x = ⟨0, by omega⟩ := by
              have hlv := congrArg Fin.val hx; rw [liftGenRhoVal_val, ha1] at hlv
              apply Fin.ext; split_ifs at hlv <;> omega
            rw [← hx, hx0, show b = ⟨2, by omega⟩ from Fin.ext hb2, hsymmLift, hsymm2] at hpos
            have hlt' : j < j.succAbove (v.symm ⟨0, by omega⟩) := Fin.succAbove_lt_succAbove_iff.mp hpos
            exact absurd ((succAbove_lt_iff j (v.symm ⟨0, by omega⟩)).mpr hvj) (lt_asymm hlt')
          · have hb0 : b.val ≠ 0 := by have := Fin.lt_def.mp hlt; omega
            obtain ⟨y, hy⟩ := exists_liftGenRhoVal_of_ne (fun h ↦ hb0 (congrArg Fin.val h))
              (fun h ↦ hb2 (congrArg Fin.val h))
            rw [← hx, ← hy, mem_invSet_genRhoPerm_lift]
            apply hv_sub; rw [mem_invSet_mk]
            refine ⟨liftGenRhoVal_strictMono.mp (by rw [hx, hy]; exact hlt), ?_⟩
            rw [← hx, ← hy, hsymmLift, hsymmLift] at hpos
            exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
    · rintro ⟨v, j, i⟩ _
      rcases hpeel_spec (mkPerm (v, j, i)) with ⟨hi_eq, hj_eq, hv_eq⟩
      have hi' : (peel (mkPerm (v, j, i))).2.2 = i := by
        rw [hi_eq]; apply (mkPerm (v, j, i)).injective; rw [(mkPerm (v, j, i)).apply_symm_apply]
        change ⟨0, by omega⟩ = mkFun (v, j, i) i; simp [mkFun, insertFin_apply_same]
      have hj' : (peel (mkPerm (v, j, i))).2.1 = j := by
        apply Fin.succAbove_right_injective (p := i)
        calc i.succAbove (peel (mkPerm (v, j, i))).2.1
            = (peel (mkPerm (v, j, i))).2.2.succAbove (peel (mkPerm (v, j, i))).2.1 := by rw [hi']
          _ = (mkPerm (v, j, i)).symm ⟨2, by omega⟩ := hj_eq
          _ = i.succAbove j := by
                apply (mkPerm (v, j, i)).injective; rw [(mkPerm (v, j, i)).apply_symm_apply]
                change ⟨2, by omega⟩ = mkFun (v, j, i) (i.succAbove j)
                simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
      have hv' : (peel (mkPerm (v, j, i))).1 = v := by
        apply Equiv.Perm.ext; intro p; apply liftGenRhoVal_injective
        rw [hv_eq p, hi', hj']
        change mkFun (v, j, i) (i.succAbove (j.succAbove p)) = liftGenRhoVal (v p)
        simp [mkFun, insertFin_apply_succAbove]
      exact Prod.ext hv' (Prod.ext hj' hi')
    · intro u hu; conv_lhs => rw [← hleft_inv u]
      rw [hmkPerm_length (peel u) (hpeel_mem u hu)]
  rw [hbij_sum]
  have hT_sum :
      (∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
      ∑ v ∈ lowerInterval (genSpiralPerm τ),
        (Polynomial.X : Polynomial ℤ) ^ length v *
          ∑ j ∈ Finset.Icc ((v.symm ⟨0, by omega⟩).val + 1) (2 * k + 1),
            (Polynomial.X : Polynomial ℤ) ^ (j - 1) * qInt (j + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := lowerInterval (genSpiralPerm τ))]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hfib :
          (∑ t ∈ T.filter (fun t ↦ t.1 = v),
              (Polynomial.X : Polynomial ℤ) ^ (length t.1 + (t.2.1.val - 1) + t.2.2.val)) =
          ∑ j ∈ (Finset.univ : Finset (Fin (2 * k + 2))).filter (fun j ↦ (v.symm ⟨0, by omega⟩).val < j.val),
            ∑ i ∈ (Finset.univ : Finset (Fin (2 * k + 3))).filter (fun i ↦ i.val ≤ j.val),
              (Polynomial.X : Polynomial ℤ) ^ (length v + (j.val - 1) + i.val) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ t.2.1)
          (t := (Finset.univ : Finset (Fin (2 * k + 2))).filter fun j ↦ (v.symm ⟨0, by omega⟩).val < j.val)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : (v.symm ⟨0, by omega⟩).val < j.val := (Finset.mem_filter.mp hj).2
          refine Finset.sum_nbij' (fun t ↦ t.2.2) (fun i ↦ (v, j, i)) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, rfl⟩
            rcases Finset.mem_filter.mp htv with ⟨htT, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.2⟩
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
               hj_lt, (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rcases t with ⟨t1, t21, t22⟩; dsimp only at htv1 htj ⊢; rw [htv1, htj]
          · intro _ _; rfl
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htv, htj⟩
            rcases Finset.mem_filter.mp htv with ⟨_, htv1⟩
            rw [htv1, htj]
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htT).2.1⟩
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ j.val) (fun jn ↦ ⟨min jn (2 * k + 1), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro jn hjn; rcases Finset.mem_Icc.mp hjn with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (v.symm ⟨0, by omega⟩).val < min jn (2 * k + 1); omega⟩
      · intro j _; apply Fin.ext; dsimp; have := j.isLt; omega
      · intro jn hjn; rcases Finset.mem_Icc.mp hjn with ⟨_, h2⟩; dsimp; omega
      · intro j _
        rw [qInt, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_nbij' (fun i ↦ i.val) (fun a ↦ ⟨min a (2 * k + 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
        · intro a ha; rw [Finset.mem_range] at ha; have := j.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i _; apply Fin.ext; dsimp; have := i.isLt; omega
        · intro a ha; rw [Finset.mem_range] at ha; have := j.isLt; dsimp; omega
        · intro i _; rw [pow_add, pow_add, mul_assoc]
    · intro t ht; exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  rw [hT_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun v : Perm (Fin (2 * k + 1)) ↦ (v.symm ⟨0, by omega⟩).val)
    (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← rankGenLower_genSpiralPerm_posZero_eq hsep r (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  · intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posZero_le_of_mem_lowerInterval_genSpiralPerm hv))

public theorem isCyclotomicProduct_genRhoPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsCyclotomicProduct (rankGenLower (genRhoPerm τ)) := by
  rw [rankGenLower_genRhoPerm hsep, ← rankGenLower_rhoPerm]
  exact isCyclotomicProduct_rhoPerm k

public theorem isRankSymmetric_genRhoPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsRankSymmetric (genRhoPerm τ) := by
  rw [IsRankSymmetric, rankGenLower_genRhoPerm hsep, ← rankGenLower_rhoPerm]
  exact isRankSymmetric_rhoPerm k

public theorem isRankSymmetricUnimodal_genRhoPerm {k : ℕ} {τ : Perm (Fin k)} (hsep : IsSeparable τ) :
    IsRankSymmetricUnimodal (genRhoPerm τ) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_genRhoPerm hsep, ← rankGenLower_rhoPerm]
  exact isRankSymmetricUnimodal_rhoPerm k

/-- For EVERY `k ≥ 2` and EVERY separable `τ : Perm (Fin k)`, `genRhoPerm τ` separates `26(b) ⊊ 26(c)`. -/
public theorem not_dividesQFact_genRhoPerm {k : ℕ} (hk : 2 ≤ k) {τ : Perm (Fin k)}
    (hsep : IsSeparable τ) : ¬ DividesQFact (genRhoPerm τ) := by
  rw [DividesQFact, rankGenLower_genRhoPerm hsep, ← rankGenLower_rhoPerm]
  exact not_dividesQFact_rhoPerm hk

/-- **Orbit #6** (`3746152`) realized as `(reversePerm * genRhoPerm reversePerm * reversePerm)⁻¹`
for `k = 2` (`τ = w₀ ∈ S_2`), certified directly by `rankGenLower_genRhoPerm`! -/
public def perm3746152 : Perm (Fin 7) :=
  (reversePerm * genRhoPerm (reversePerm : Perm (Fin 2)) * reversePerm)⁻¹

private lemma rankGenLower_perm3746152_eq :
    rankGenLower perm3746152 = rankGenLower (genRhoPerm (reversePerm : Perm (Fin 2))) := by
  have hsym : IsRankSymmetric (reversePerm * genRhoPerm (reversePerm : Perm (Fin 2)) * reversePerm) := by
    rw [IsRankSymmetric, rankGenLower_conj_reversePerm]
    exact isRankSymmetric_genRhoPerm (isSeparable_of_le_three (by omega) _)
  rw [perm3746152, ← (isRankSymmetric_iff_rankGenLower_inv _).mp hsym, rankGenLower_conj_reversePerm]

public theorem rankGenLower_perm3746152 :
    rankGenLower perm3746152 = qInt 4 * qInt 6 ^ 2 := by
  rw [rankGenLower_perm3746152_eq,
      rankGenLower_genRhoPerm (isSeparable_of_le_three (by omega) _)]
  simp [Finset.prod_range_succ]; ring

public theorem isCyclotomicProduct_perm3746152 :
    IsCyclotomicProduct (rankGenLower perm3746152) := by
  rw [rankGenLower_perm3746152_eq]
  exact isCyclotomicProduct_genRhoPerm (isSeparable_of_le_three (by omega) _)

public theorem not_dividesQFact_perm3746152 : ¬ DividesQFact perm3746152 := by
  rw [DividesQFact, rankGenLower_perm3746152_eq]
  exact not_dividesQFact_genRhoPerm (k := 2) (by omega) (isSeparable_of_le_three (by omega) _)

public theorem isRankSymmetricUnimodal_perm3746152 : IsRankSymmetricUnimodal perm3746152 := by
  rw [IsRankSymmetricUnimodal, rankGenLower_perm3746152_eq]
  exact isRankSymmetricUnimodal_genRhoPerm (isSeparable_of_le_three (by omega) _)

/-- `perm3746152` (`S_7` Orbit #6: `3746152`) is **simple**. -/
public theorem isSimple_perm3746152 : IsSimple perm3746152 :=
  isSimple_of_fin_forall perm3746152 (by decide)

/-- `perm3746152` (`S_7` Orbit #6) is **NOT separable**. -/
public theorem not_isSeparable_perm3746152 : ¬ IsSeparable perm3746152 :=
  not_isSeparable_of_isSimple (by omega) isSimple_perm3746152

/-- `perm3746152` (`S_7` Orbit #6) is **NOT an involution**. -/
public theorem not_involution_perm3746152 : perm3746152⁻¹ ≠ perm3746152 := by
  decide

/-- `perm3746152` (`S_7` Orbit #6) is **NOT an rc-involution**. -/
public theorem not_rcInvolution_perm3746152 :
    perm3746152⁻¹ ≠ reversePerm * perm3746152 * reversePerm := by
  decide

/-- `Λ_{3746152}` (`S_7` Orbit #6) is **NOT self-dual** (`adjPosDescentCount = 0 ≠ 1 = adjValDescentCount`). -/
public theorem not_isSelfDualLowerInterval_perm3746152 :
    ¬ IsSelfDualLowerInterval perm3746152 :=
  not_isSelfDualLowerInterval_of_adjValDescentCountB_ne (by decide)

end WeakBruhat
