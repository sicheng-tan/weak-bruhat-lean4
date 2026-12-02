/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import WeakBruhat.RankGen

/-!
# Permutation inflation and the Master Substitution Factorization Law

For a base permutation `σ : Perm (Fin k)`, block sizes `m : Fin k → ℕ`, and block permutations
`τ : ∀ r : Fin k, Perm (Fin (m r))`, we define the substitution / inflation
`inflatePerm σ τ : Perm (Fin (∑ r, m r))`, generalizing both `directSumPerm` (`σ = 12`)
and `skewSumPerm` (`σ = 21`).

Main theorems proved in this file (with zero `sorry`):
* `rankGenLower_inflatePerm` (**Master Substitution Factorization Law**):
  $$F(\Lambda_{\sigma[\tau_0,\dots,\tau_{k-1}]}, q) =
    F(\Lambda_{\sigma[\mathrm{id}_{m_0},\dots,\mathrm{id}_{m_{k-1}}]}, q) \cdot
    \prod_{r=0}^{k-1} F(\Lambda_{\tau_r}, q).$$
* `isRankSymmetric_inflatePerm`: if the weight permutation `σ[id_{m_r}]` and all blocks `τ_r`
  are rank-symmetric, then `σ[τ_r]` is rank-symmetric.
* `isRankSymmetric_inflatePerm_of_inv` & `isRankSymmetric_inflatePerm_of_rcInv`:
  inflating an involution (resp. reverse-complement involution) along symmetry-respecting
  block sizes with arbitrary rank-symmetric blocks always yields a rank-symmetric permutation.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Lexicographic order properties of `finSigmaFinEquiv` -/

private lemma sigma_fin_ext {α : Type*} {f : α → ℕ}
    {a b : (x : α) × Fin (f x)} (h1 : a.1 = b.1) (h2 : a.2.val = b.2.val) : a = b := by
  cases a; cases b; dsimp only at h1 h2; subst h1; exact congrArg _ (Fin.ext h2)

private lemma perm_cast_val {α : Type*} {m : α → ℕ} (f : ∀ r, Perm (Fin (m r)))
    {r₁ r₂ : α} (h : r₁ = r₂) (x : Fin (m r₁)) :
    (f r₂ (x.cast (congrArg m h))).val = (f r₁ x).val := by
  subst h; rfl

/-- Prefix sum of `m` strictly below `r : Fin k`. -/
private def prefixSum {k : ℕ} (m : Fin k → ℕ) (r : Fin k) : ℕ :=
  ∑ i : Fin r.val, m (Fin.castLE r.isLt.le i)

private lemma prefixSum_add_le_of_lt {k : ℕ} (m : Fin k → ℕ) {r₁ r₂ : Fin k} (h : r₁ < r₂) :
    prefixSum m r₁ + m r₁ ≤ prefixSum m r₂ := by
  have h1 : prefixSum m r₁ + m r₁ =
      ∑ i : Fin (r₁.val + 1), m (Fin.castLE (Nat.succ_le_of_lt (lt_of_lt_of_le h r₂.isLt.le)) i) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
  rw [h1]
  have hle : r₁.val + 1 ≤ r₂.val := h
  let emb : Fin (r₁.val + 1) ↪ Fin r₂.val :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩,
      fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)⟩
  calc ∑ i : Fin (r₁.val + 1), m (Fin.castLE (Nat.succ_le_of_lt (lt_of_lt_of_le h r₂.isLt.le)) i)
      = ∑ i ∈ (Finset.univ : Finset (Fin (r₁.val + 1))).map emb,
          m (Fin.castLE r₂.isLt.le i) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
    _ ≤ ∑ i : Fin r₂.val, m (Fin.castLE r₂.isLt.le i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- `finSigmaFinEquiv` is strictly monotone for the lexicographic order on `(r, j)`. -/
public lemma finSigmaFinEquiv_lt_iff {k : ℕ} {m : Fin k → ℕ}
    (p₁ p₂ : (r : Fin k) × Fin (m r)) :
    finSigmaFinEquiv p₁ < finSigmaFinEquiv p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
  change (finSigmaFinEquiv p₁ : ℕ) < (finSigmaFinEquiv p₂ : ℕ) ↔ _
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  change prefixSum m p₁.1 + p₁.2.val < prefixSum m p₂.1 + p₂.2.val ↔ _
  rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
  · have hbound := prefixSum_add_le_of_lt m hlt
    have hp1 : p₁.2.val < m p₁.1 := p₁.2.isLt
    constructor
    · intro _; exact Or.inl hlt
    · intro _; omega
  · cases p₁ with | mk r₁ j₁ =>
    cases p₂ with | mk r₂ j₂ =>
    dsimp only at heq ⊢
    subst heq
    simp only [lt_self_iff_false, true_and, false_or]
    omega
  · have hbound := prefixSum_add_le_of_lt m hgt
    have hp2 : p₂.2.val < m p₂.1 := p₂.2.isLt
    constructor
    · intro h; omega
    · rintro (h | ⟨h, _⟩)
      · exact absurd h (lt_asymm hgt)
      · exact absurd h (ne_of_gt hgt)

/-! ## Permutation inflation `inflatePerm` -/

/-- Position-block coordinate equivalence `(r, j) ≃ Fin (∑ r, m r)`. -/
public def posBlockEquiv {k : ℕ} (m : Fin k → ℕ) :
    (r : Fin k) × Fin (m r) ≃ Fin (∑ r : Fin k, m r) :=
  finSigmaFinEquiv

/-- Value-block coordinate equivalence `(v, j) ≃ Fin (∑ r, m r)`, ordered by value block `v`. -/
public def valBlockEquiv {k : ℕ} (σ : Perm (Fin k)) (m : Fin k → ℕ) :
    (v : Fin k) × Fin (m (σ.symm v)) ≃ Fin (∑ r : Fin k, m r) :=
  finSigmaFinEquiv.trans (finCongr (Equiv.sum_comp σ.symm m))

public lemma posBlockEquiv_lt_iff {k : ℕ} (m : Fin k → ℕ)
    (p₁ p₂ : (r : Fin k) × Fin (m r)) :
    posBlockEquiv m p₁ < posBlockEquiv m p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) :=
  finSigmaFinEquiv_lt_iff p₁ p₂

public lemma valBlockEquiv_lt_iff {k : ℕ} (σ : Perm (Fin k)) (m : Fin k → ℕ)
    (p₁ p₂ : (v : Fin k) × Fin (m (σ.symm v))) :
    valBlockEquiv σ m p₁ < valBlockEquiv σ m p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
  change (finSigmaFinEquiv p₁ : ℕ) < (finSigmaFinEquiv p₂ : ℕ) ↔ _
  exact finSigmaFinEquiv_lt_iff p₁ p₂

/-- Substitution / inflation `σ[τ_0, ..., τ_{k-1}] : Perm (Fin (∑ r, m r))`. -/
public def inflatePerm {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r))) : Perm (Fin (∑ r : Fin k, m r)) :=
  (posBlockEquiv m).symm.trans <|
    Equiv.trans
      { toFun := fun ⟨r, j⟩ ↦ ⟨σ r, (τ r j).cast (by rw [Equiv.symm_apply_apply])⟩
        invFun := fun ⟨v, j⟩ ↦ ⟨σ.symm v, (τ (σ.symm v)).symm j⟩
        left_inv := fun ⟨r, j⟩ ↦ by
          have hr : σ.symm (σ r) = r := Equiv.symm_apply_apply σ r
          refine sigma_fin_ext hr ?_
          change ((τ (σ.symm (σ r))).symm ((τ r j).cast (by rw [hr]))).val = j.val
          generalize_proofs hpf
          revert hpf
          rw [hr]
          intro hpf
          simp
        right_inv := fun ⟨v, j⟩ ↦ by
          have hv : σ (σ.symm v) = v := Equiv.apply_symm_apply σ v
          refine sigma_fin_ext hv ?_
          simp }
      (valBlockEquiv σ m)

/-- Weight permutation `σ[id_{m_0}, ..., id_{m_{k-1}}]` with identity blocks. -/
public def inflateIdPerm {k : ℕ} (σ : Perm (Fin k)) (m : Fin k → ℕ) :
    Perm (Fin (∑ r : Fin k, m r)) :=
  inflatePerm σ (fun _ ↦ (1 : Perm (Fin (m _))))

@[simp] public lemma inflatePerm_symm_valBlockEquiv {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r))) (v : Fin k) (j : Fin (m (σ.symm v))) :
    (inflatePerm σ τ).symm (valBlockEquiv σ m ⟨v, j⟩) =
      posBlockEquiv m ⟨σ.symm v, (τ (σ.symm v)).symm j⟩ := by
  simp [inflatePerm]

/-- Exact characterization of inversions of `inflatePerm σ τ` in value-block coordinates:
cross-block inversions depend ONLY on `σ`; within-block inversions depend ONLY on `τ`. -/
public lemma mem_invSet_inflatePerm {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r)))
    (v₁ : Fin k) (j₁ : Fin (m (σ.symm v₁)))
    (v₂ : Fin k) (j₂ : Fin (m (σ.symm v₂))) :
    (valBlockEquiv σ m ⟨v₁, j₁⟩, valBlockEquiv σ m ⟨v₂, j₂⟩) ∈ invSet (inflatePerm σ τ) ↔
      (v₁, v₂) ∈ invSet σ ∨
        ∃ h : v₁ = v₂, (j₁.cast (by rw [h]), j₂) ∈ invSet (τ (σ.symm v₂)) := by
  rw [mem_invSet_mk, valBlockEquiv_lt_iff, inflatePerm_symm_valBlockEquiv,
    inflatePerm_symm_valBlockEquiv, posBlockEquiv_lt_iff]
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · have hne : σ.symm v₂ ≠ σ.symm v₁ := σ.symm.injective.ne (ne_of_gt hlt)
    simp [hlt, hne, mem_invSet_mk, ne_of_lt hlt]
  · simp only [lt_self_iff_false, false_and, false_or, true_and, mem_invSet_mk, exists_const,
      Fin.cast_refl, Fin.lt_def]
    rfl
  · have hnotlt : ¬ v₁ < v₂ := not_lt.mpr (le_of_lt hgt)
    have hne : v₁ ≠ v₂ := ne_of_gt hgt
    simp [hnotlt, hne, mem_invSet_mk]

/-! ## Block-diagonal value permutation and Master Substitution Factorization Law -/

/-- Permute values strictly within each value block `v` using `η (σ.symm v)`. -/
public def blockDiag {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (η : ∀ r : Fin k, Perm (Fin (m r))) : Perm (Fin (∑ r : Fin k, m r)) :=
  (valBlockEquiv σ m).symm.trans <|
    Equiv.trans
      { toFun := fun ⟨v, j⟩ ↦ ⟨v, η (σ.symm v) j⟩
        invFun := fun ⟨v, j⟩ ↦ ⟨v, (η (σ.symm v)).symm j⟩
        left_inv := fun ⟨v, j⟩ ↦ by simp
        right_inv := fun ⟨v, j⟩ ↦ by simp }
      (valBlockEquiv σ m)

@[simp] public lemma blockDiag_apply_valBlockEquiv {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (η : ∀ r : Fin k, Perm (Fin (m r))) (v : Fin k) (j : Fin (m (σ.symm v))) :
    blockDiag σ η (valBlockEquiv σ m ⟨v, j⟩) = valBlockEquiv σ m ⟨v, η (σ.symm v) j⟩ := by
  simp [blockDiag]

@[simp] public lemma blockDiag_symm_valBlockEquiv {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (η : ∀ r : Fin k, Perm (Fin (m r))) (v : Fin k) (j : Fin (m (σ.symm v))) :
    (blockDiag σ η).symm (valBlockEquiv σ m ⟨v, j⟩) =
      valBlockEquiv σ m ⟨v, (η (σ.symm v)).symm j⟩ := by
  simp [blockDiag]

/-- A permutation `w` is block-increasing for `(σ, m)` if `w.symm` is strictly increasing
within every value block `v` (equivalently, `w` has zero within-block inversions). -/
private def IsBlockIncreasing {k : ℕ} (σ : Perm (Fin k)) (m : Fin k → ℕ)
    (w : Perm (Fin (∑ r : Fin k, m r))) : Prop :=
  ∀ (v : Fin k) (j₁ j₂ : Fin (m (σ.symm v))), j₁ < j₂ →
    w.symm (valBlockEquiv σ m ⟨v, j₁⟩) < w.symm (valBlockEquiv σ m ⟨v, j₂⟩)

private lemma isBlockIncreasing_of_weakLE_inflateId {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    {w : Perm (Fin (∑ r : Fin k, m r))} (hw : w ≤ᵂ inflateIdPerm σ m) :
    IsBlockIncreasing σ m w := by
  intro v j₁ j₂ hj
  have hnot : (valBlockEquiv σ m ⟨v, j₁⟩, valBlockEquiv σ m ⟨v, j₂⟩) ∉
      invSet (inflateIdPerm σ m) := by
    rw [inflateIdPerm, mem_invSet_inflatePerm]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl v (mem_invSet_mk.mp h).1
    · exact absurd h (by rw [invSet_one]; exact Finset.notMem_empty _)
  have hnotw : (valBlockEquiv σ m ⟨v, j₁⟩, valBlockEquiv σ m ⟨v, j₂⟩) ∉ invSet w :=
    fun h ↦ hnot (hw h)
  rw [mem_invSet_mk] at hnotw
  have hlt : valBlockEquiv σ m ⟨v, j₁⟩ < valBlockEquiv σ m ⟨v, j₂⟩ :=
    (valBlockEquiv_lt_iff σ m _ _).mpr (Or.inr ⟨rfl, hj⟩)
  have hle : w.symm (valBlockEquiv σ m ⟨v, j₁⟩) ≤ w.symm (valBlockEquiv σ m ⟨v, j₂⟩) :=
    not_lt.mp fun hgt ↦ hnotw ⟨hlt, hgt⟩
  exact lt_of_le_of_ne hle (w.symm.injective.ne (ne_of_lt hlt))

/-- Weak order characterization of `blockDiag σ η * w ≤ᵂ inflatePerm σ τ` when `w` is block-increasing. -/
private lemma blockDiag_mul_weakLE_inflatePerm {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    {τ η : ∀ r : Fin k, Perm (Fin (m r))}
    {w : Perm (Fin (∑ r : Fin k, m r))} (hwinc : IsBlockIncreasing σ m w) :
    blockDiag σ η * w ≤ᵂ inflatePerm σ τ ↔
      w ≤ᵂ inflateIdPerm σ m ∧ ∀ r : Fin k, η r ≤ᵂ τ r := by
  let eVal := valBlockEquiv σ m
  have hsymm (v : Fin k) (j : Fin (m (σ.symm v))) :
      (blockDiag σ η * w).symm (eVal ⟨v, j⟩) = w.symm (eVal ⟨v, (η (σ.symm v)).symm j⟩) := by
    rw [perm_mul_symm_apply, blockDiag_symm_valBlockEquiv]
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · intro ⟨x, y⟩ hxy
      obtain ⟨⟨v₁, j₁⟩, rfl⟩ := eVal.surjective x
      obtain ⟨⟨v₂, j₂⟩, rfl⟩ := eVal.surjective y
      rw [inflateIdPerm, mem_invSet_inflatePerm]
      rcases mem_invSet_mk.mp hxy with ⟨hxy_lt, hxy_inv⟩
      rcases (valBlockEquiv_lt_iff σ m _ _).mp hxy_lt with hv | ⟨rfl, hj⟩
      · left
        let j₁' := η (σ.symm v₁) j₁
        let j₂' := η (σ.symm v₂) j₂
        have hmem : (eVal ⟨v₁, j₁'⟩, eVal ⟨v₂, j₂'⟩) ∈ invSet (blockDiag σ η * w) := by
          rw [mem_invSet_mk, hsymm, hsymm]
          refine ⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inl hv), ?_⟩
          simpa [j₁', j₂'] using hxy_inv
        have hmem' := hle hmem
        rw [mem_invSet_inflatePerm] at hmem'
        rcases hmem' with hσ | ⟨heq, _⟩
        · exact hσ
        · exact absurd heq (ne_of_lt hv)
      · exact absurd hxy_inv (not_lt.mpr (le_of_lt (hwinc v₁ j₁ j₂ (Fin.lt_def.mpr hj))))
    · intro r ⟨j₁, j₂⟩ hj
      rcases mem_invSet_mk.mp hj with ⟨hj1, hj2⟩
      let v := σ r
      have hrv : σ.symm v = r := Equiv.symm_apply_apply σ r
      let j₁' : Fin (m (σ.symm v)) := j₁.cast (congrArg m hrv.symm)
      let j₂' : Fin (m (σ.symm v)) := j₂.cast (congrArg m hrv.symm)
      have hmem : (eVal ⟨v, j₁'⟩, eVal ⟨v, j₂'⟩) ∈ invSet (blockDiag σ η * w) := by
        rw [mem_invSet_mk, hsymm, hsymm]
        refine ⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inr ⟨rfl, hj1⟩), ?_⟩
        apply hwinc v
        change ((η (σ.symm v)).symm j₂').val < ((η (σ.symm v)).symm j₁').val
        rw [perm_cast_val (fun r ↦ (η r).symm) hrv.symm j₁,
          perm_cast_val (fun r ↦ (η r).symm) hrv.symm j₂]
        exact hj2
      have hmem' := hle hmem
      rw [mem_invSet_inflatePerm] at hmem'
      rcases hmem' with hσ | ⟨_, hτ⟩
      · exact absurd (mem_invSet_mk.mp hσ).1 (lt_irrefl v)
      · rw [mem_invSet_mk] at hτ ⊢
        refine ⟨hj1, ?_⟩
        change ((τ r).symm j₂).val < ((τ r).symm j₁).val
        rw [← perm_cast_val (fun r ↦ (τ r).symm) hrv.symm j₁,
          ← perm_cast_val (fun r ↦ (τ r).symm) hrv.symm j₂]
        exact hτ.2
  · rintro ⟨hw, hη⟩ ⟨x, y⟩ hxy
    obtain ⟨⟨v₁, j₁⟩, rfl⟩ := eVal.surjective x
    obtain ⟨⟨v₂, j₂⟩, rfl⟩ := eVal.surjective y
    rw [mem_invSet_inflatePerm]
    rcases mem_invSet_mk.mp hxy with ⟨hxy_lt, hxy_inv⟩
    rw [hsymm, hsymm] at hxy_inv
    rcases (valBlockEquiv_lt_iff σ m _ _).mp hxy_lt with hv | ⟨rfl, hj⟩
    · left
      have hmemw : (eVal ⟨v₁, (η (σ.symm v₁)).symm j₁⟩, eVal ⟨v₂, (η (σ.symm v₂)).symm j₂⟩) ∈
          invSet w :=
        mem_invSet_mk.mpr ⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inl hv), hxy_inv⟩
      have hmem' := hw hmemw
      rw [inflateIdPerm, mem_invSet_inflatePerm] at hmem'
      rcases hmem' with hσ | ⟨heq, _⟩
      · exact hσ
      · exact absurd heq (ne_of_lt hv)
    · right
      refine ⟨rfl, ?_⟩
      have hlt_inv : (η (σ.symm v₁)).symm j₂ < (η (σ.symm v₁)).symm j₁ := by
        by_contra hnot
        have hle : (η (σ.symm v₁)).symm j₁ ≤ (η (σ.symm v₁)).symm j₂ := not_lt.mp hnot
        rcases eq_or_lt_of_le hle with heq | hlt'
        · exact ne_of_lt (Fin.lt_def.mpr hj) ((η (σ.symm v₁)).symm.injective heq)
        · exact lt_asymm hxy_inv (hwinc v₁ _ _ hlt')
      exact hη (σ.symm v₁) (mem_invSet_mk.mpr ⟨Fin.lt_def.mpr hj, hlt_inv⟩)

/-- **Length additivity for block-diagonal factorization**:
if `w` is block-increasing, then `ℓ(blockDiag σ η * w) = ℓ(w) + ∑ r, ℓ(η r)`. -/
private lemma length_blockDiag_mul {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (η : ∀ r : Fin k, Perm (Fin (m r)))
    {w : Perm (Fin (∑ r : Fin k, m r))} (hwinc : IsBlockIncreasing σ m w) :
    length (blockDiag σ η * w) = length w + ∑ r : Fin k, length (η r) := by
  let eVal := valBlockEquiv σ m
  have hsymm (v : Fin k) (j : Fin (m (σ.symm v))) :
      (blockDiag σ η * w).symm (eVal ⟨v, j⟩) = w.symm (eVal ⟨v, (η (σ.symm v)).symm j⟩) := by
    rw [perm_mul_symm_apply, blockDiag_symm_valBlockEquiv]
  let crossSet := (invSet (blockDiag σ η * w)).filter fun p ↦
    (eVal.symm p.1).1 < (eVal.symm p.2).1
  let withinSet := (invSet (blockDiag σ η * w)).filter fun p ↦
    (eVal.symm p.1).1 = (eVal.symm p.2).1
  have hpart : invSet (blockDiag σ η * w) = crossSet ∪ withinSet := by
    ext ⟨x, y⟩
    simp only [crossSet, withinSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hlt := (valBlockEquiv_lt_iff σ m (eVal.symm x) (eVal.symm y)).mp
        (by simpa [eVal] using (mem_invSet_mk.mp h).1)
      rcases hlt with h1 | ⟨h1, _⟩
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint crossSet withinSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcross : crossSet.card = length w := by
    unfold length
    refine Finset.card_bij
      (fun p _ ↦ ((blockDiag σ η).symm p.1, (blockDiag σ η).symm p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hv⟩
      obtain ⟨⟨v₁, j₁⟩, rfl⟩ := eVal.surjective x
      obtain ⟨⟨v₂, j₂⟩, rfl⟩ := eVal.surjective y
      simp only [eVal, Equiv.symm_apply_apply] at hv
      rw [blockDiag_symm_valBlockEquiv, blockDiag_symm_valBlockEquiv, mem_invSet_mk]
      refine ⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inl hv), ?_⟩
      have h2 := (mem_invSet_mk.mp hinv).2
      rw [hsymm, hsymm] at h2
      exact h2
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext ((blockDiag σ η).symm.injective heq.1) ((blockDiag σ η).symm.injective heq.2)
    · intro ⟨x, y⟩ hxy
      obtain ⟨⟨v₁, j₁⟩, rfl⟩ := eVal.surjective x
      obtain ⟨⟨v₂, j₂⟩, rfl⟩ := eVal.surjective y
      rcases mem_invSet_mk.mp hxy with ⟨hlt, hinv⟩
      rcases (valBlockEquiv_lt_iff σ m _ _).mp hlt with hv | ⟨rfl, hj⟩
      · refine ⟨(eVal ⟨v₁, η (σ.symm v₁) j₁⟩, eVal ⟨v₂, η (σ.symm v₂) j₂⟩), ?_, ?_⟩
        · simp only [crossSet, Finset.mem_filter, mem_invSet_mk, hsymm, eVal,
            Equiv.symm_apply_apply]
          exact ⟨⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inl hv), hinv⟩, hv⟩
        · simp [eVal]
      · exact absurd hinv (not_lt.mpr (le_of_lt (hwinc v₁ j₁ j₂ (Fin.lt_def.mpr hj))))
  have hwithin : withinSet.card = ∑ r : Fin k, length (η r) := by
    rw [← Equiv.sum_comp σ.symm (fun r ↦ length (η r))]
    have hcard_sigma : (∑ v : Fin k, length (η (σ.symm v))) =
        ((Finset.univ : Finset (Fin k)).sigma fun v ↦ invSet (η (σ.symm v))).card := by
      rw [Finset.card_sigma]; rfl
    rw [hcard_sigma]
    symm
    refine Finset.card_bij
      (fun p _ ↦ (eVal ⟨p.1, p.2.1⟩, eVal ⟨p.1, p.2.2⟩)) ?_ ?_ ?_
    · intro ⟨v, ⟨j₁, j₂⟩⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_invSet_mk] at hp
      simp only [withinSet, Finset.mem_filter, mem_invSet_mk, hsymm, eVal, Equiv.symm_apply_apply]
      exact ⟨⟨(valBlockEquiv_lt_iff σ m _ _).mpr (Or.inr ⟨rfl, hp.1⟩), hwinc v _ _ hp.2⟩, trivial⟩
    · intro ⟨v₁, ⟨a₁, b₁⟩⟩ _ ⟨v₂, ⟨a₂, b₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := eVal.injective heq.1
      have h2 := eVal.injective heq.2
      have hv : v₁ = v₂ := congrArg Sigma.fst h1
      subst hv
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (eq_of_heq (Sigma.mk.inj h1).2)
        (eq_of_heq (Sigma.mk.inj h2).2)))
    · intro ⟨x, y⟩ hxy
      rcases Finset.mem_filter.mp hxy with ⟨hinv, hv⟩
      obtain ⟨⟨v₁, j₁⟩, rfl⟩ := eVal.surjective x
      obtain ⟨⟨v₂, j₂⟩, rfl⟩ := eVal.surjective y
      simp only [eVal, Equiv.symm_apply_apply] at hv
      subst hv
      rcases mem_invSet_mk.mp hinv with ⟨hlt, hinv'⟩
      rw [hsymm, hsymm] at hinv'
      have hj1 : j₁ < j₂ := by
        rcases (valBlockEquiv_lt_iff σ m _ _).mp hlt with h | ⟨_, h⟩
        · exact absurd h (lt_irrefl _)
        · exact Fin.lt_def.mpr h
      have hj2 : (η (σ.symm v₁)).symm j₂ < (η (σ.symm v₁)).symm j₁ := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt'
        · exact ne_of_lt hj1 ((η (σ.symm v₁)).symm.injective heq)
        · exact lt_asymm hinv' (hwinc v₁ _ _ hlt')
      refine ⟨⟨v₁, (j₁, j₂)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_invSet_mk]
      exact ⟨hj1, hj2⟩
  show (invSet (blockDiag σ η * w)).card = length w + ∑ r : Fin k, length (η r)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcross, hwithin]

/-- Every permutation `u` decomposes uniquely as `blockDiag σ η * w` with `w` block-increasing. -/
private lemma exists_blockDiag_mul {k : ℕ} (σ : Perm (Fin k)) (m : Fin k → ℕ)
    (u : Perm (Fin (∑ r : Fin k, m r))) :
    ∃ (w : Perm (Fin (∑ r : Fin k, m r))) (η : ∀ r : Fin k, Perm (Fin (m r))),
      IsBlockIncreasing σ m w ∧ u = blockDiag σ η * w := by
  classical
  let eVal := valBlockEquiv σ m
  -- For each value block `v`, let `S v` be the set of positions sent by `u` into block `v`.
  let S (v : Fin k) : Finset (Fin (∑ r : Fin k, m r)) :=
    Finset.univ.filter fun x ↦ (eVal.symm (u x)).1 = v
  have hcardS (v : Fin k) : (S v).card = m (σ.symm v) := by
    calc (S v).card = (Finset.univ : Finset (Fin (m (σ.symm v)))).card := by
          symm
          refine Finset.card_bij (fun j _ ↦ u.symm (eVal ⟨v, j⟩)) ?_ ?_ ?_
          · intro j _
            simp [S, eVal]
          · intro j₁ _ j₂ _ heq
            have := eVal.injective (u.symm.injective heq)
            exact eq_of_heq (Sigma.mk.inj this).2
          · intro x hx
            have hv : (eVal.symm (u x)).1 = v := (Finset.mem_filter.mp hx).2
            refine ⟨(eVal.symm (u x)).2.cast (by rw [hv]), Finset.mem_univ _, ?_⟩
            have hsig : (⟨v, (eVal.symm (u x)).2.cast (by rw [hv])⟩ :
                (v' : Fin k) × Fin (m (σ.symm v'))) = eVal.symm (u x) :=
              sigma_fin_ext hv.symm rfl
            rw [hsig, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      _ = m (σ.symm v) := Fintype.card_fin _
  let eS (v : Fin k) : Fin (m (σ.symm v)) ≃o {x // x ∈ S v} := (S v).orderIsoOfFin (hcardS v)
  -- Define `w` by sending the sorted positions `S v` in increasing order to block `v`.
  let w : Perm (Fin (∑ r : Fin k, m r)) :=
    { toFun := fun x ↦
        let v := (eVal.symm (u x)).1
        eVal ⟨v, (eS v).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      invFun := fun y ↦
        let p := eVal.symm y
        (eS p.1 p.2).val
      left_inv := fun x ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val ((eS _).apply_symm_apply _)
      right_inv := fun y ↦ by
        obtain ⟨⟨v, j⟩, rfl⟩ := eVal.surjective y
        dsimp only
        rw [Equiv.symm_apply_apply]
        have hv : (eVal.symm (u (eS v j).val)).1 = v :=
          (Finset.mem_filter.mp (eS v j).property).2
        have hsig : (⟨(eVal.symm (u (eS v j).val)).1,
            (eS (eVal.symm (u (eS v j).val)).1).symm
              ⟨(eS v j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩ :
            (v' : Fin k) × Fin (m (σ.symm v'))) = ⟨v, j⟩ := by
          refine sigma_fin_ext hv ?_
          generalize_proofs hp1
          have hval : ∀ (v' : Fin k) (h : v = v') (hp : (eS v j).val ∈ S v'),
              ((eS v').symm ⟨(eS v j).val, hp⟩).val = j.val := by
            rintro _ rfl hp
            have hsub : (⟨(eS v j).val, hp⟩ : {x // x ∈ S v}) = eS v j := Subtype.ext rfl
            rw [hsub, OrderIso.symm_apply_apply]
          exact hval _ hv.symm hp1
        exact congrArg eVal hsig }
  have hw_symm (v : Fin k) (j : Fin (m (σ.symm v))) :
      w.symm (eVal ⟨v, j⟩) = (eS v j).val := by
    change (eS (eVal.symm (eVal ⟨v, j⟩)).1 (eVal.symm (eVal ⟨v, j⟩)).2).val = (eS v j).val
    rw [Equiv.symm_apply_apply]
  have hwinc : IsBlockIncreasing σ m w := by
    intro v j₁ j₂ hj
    rw [hw_symm, hw_symm]
    exact Subtype.coe_lt_coe.mpr ((eS v).strictMono hj)
  -- Now `u * w⁻¹` preserves every value block `v`, hence equals `blockDiag σ η`!
  let hpres (v : Fin k) (j : Fin (m (σ.symm v))) :
      (eVal.symm (u (w.symm (eVal ⟨v, j⟩)))).1 = v := by
    rw [hw_symm]
    exact (Finset.mem_filter.mp (eS v j).property).2
  -- Define `η r` via `v = σ r`:
  let ηv (v : Fin k) : Perm (Fin (m (σ.symm v))) :=
    { toFun := fun j ↦ (eVal.symm (u (w.symm (eVal ⟨v, j⟩)))).2.cast (by rw [hpres v j])
      invFun := fun j ↦ (eS v).symm ⟨u.symm (eVal ⟨v, j⟩), by simp [S, eVal]⟩
      left_inv := fun j ↦ by
        have hws := hw_symm v j
        have hsig : (⟨v, (eVal.symm (u (w.symm (eVal ⟨v, j⟩)))).2.cast (by rw [hpres v j])⟩ :
            (v' : Fin k) × Fin (m (σ.symm v'))) = eVal.symm (u (w.symm (eVal ⟨v, j⟩))) :=
          sigma_fin_ext (hpres v j).symm rfl
        have heq_sub : (⟨u.symm (eVal ⟨v, (eVal.symm (u (w.symm (eVal ⟨v, j⟩)))).2.cast
            (by rw [hpres v j])⟩), by simp [S, eVal]⟩ : {x // x ∈ S v}) = eS v j := by
          apply Subtype.ext
          change u.symm _ = (eS v j).val
          rw [hsig, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hws]
        exact (congrArg (eS v).symm heq_sub).trans ((eS v).symm_apply_apply j)
      right_inv := fun j ↦ by
        have hws : w.symm (eVal ⟨v, (eS v).symm ⟨u.symm (eVal ⟨v, j⟩), by simp [S, eVal]⟩⟩) =
            u.symm (eVal ⟨v, j⟩) := by
          rw [hw_symm]
          exact congrArg Subtype.val ((eS v).apply_symm_apply _)
        refine Fin.ext ?_
        change ((eVal.symm (u (w.symm (eVal ⟨v, _⟩)))).2).val = j.val
        rw [hws, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  let η (r : Fin k) : Perm (Fin (m r)) :=
    (finCongr (by rw [Equiv.symm_apply_apply σ r] : m r = m (σ.symm (σ r)))).trans <|
      (ηv (σ r)).trans (finCongr (by rw [Equiv.symm_apply_apply σ r]))
  refine ⟨w, η, hwinc, ?_⟩
  ext x
  obtain ⟨⟨v, j⟩, hx⟩ := eVal.surjective (w x)
  have hx' : x = w.symm (eVal ⟨v, j⟩) := by rw [hx, Equiv.symm_apply_apply]
  rw [Perm.mul_apply, ← hx, blockDiag_apply_valBlockEquiv]
  have hη_eq : η (σ.symm v) j = ηv v j := by
    refine Fin.ext ?_
    have hsv : σ (σ.symm v) = v := Equiv.apply_symm_apply σ v
    exact perm_cast_val (m := fun u ↦ m (σ.symm u)) ηv hsv.symm j
  rw [hη_eq, hx']
  have hsig : (⟨v, ηv v j⟩ : (v' : Fin k) × Fin (m (σ.symm v'))) =
      eVal.symm (u (w.symm (eVal ⟨v, j⟩))) :=
    sigma_fin_ext (hpres v j).symm rfl
  rw [hsig, Equiv.apply_symm_apply]

/-- Uniqueness of the `blockDiag σ η * w` decomposition when `w` is block-increasing. -/
private lemma blockDiag_mul_inj {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    {w₁ w₂ : Perm (Fin (∑ r : Fin k, m r))}
    {η₁ η₂ : ∀ r : Fin k, Perm (Fin (m r))}
    (hw₁ : IsBlockIncreasing σ m w₁) (hw₂ : IsBlockIncreasing σ m w₂)
    (heq : blockDiag σ η₁ * w₁ = blockDiag σ η₂ * w₂) :
    w₁ = w₂ ∧ η₁ = η₂ := by
  let eVal := valBlockEquiv σ m
  have hw_eq : w₁ = w₂ := by
    apply Equiv.symm_bijective.injective
    ext y
    obtain ⟨⟨v, j⟩, rfl⟩ := eVal.surjective y
    -- The image of block `v` under `w₁.symm` equals that under `w₂.symm`.
    let S₁ : Finset (Fin (∑ r : Fin k, m r)) :=
      Finset.univ.image fun i : Fin (m (σ.symm v)) ↦ w₁.symm (eVal ⟨v, i⟩)
    let S₂ : Finset (Fin (∑ r : Fin k, m r)) :=
      Finset.univ.image fun i : Fin (m (σ.symm v)) ↦ w₂.symm (eVal ⟨v, i⟩)
    have hS : S₁ = S₂ := by
      ext x
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
      have hx : (blockDiag σ η₁ * w₁) x = (blockDiag σ η₂ * w₂) x := congrArg (fun f ↦ f x) heq
      constructor
      · rintro ⟨i, rfl⟩
        have h1 : (blockDiag σ η₁ * w₁) (w₁.symm (eVal ⟨v, i⟩)) =
            eVal ⟨v, η₁ (σ.symm v) i⟩ := by
          rw [Perm.mul_apply, Equiv.apply_symm_apply, blockDiag_apply_valBlockEquiv]
        rw [h1] at hx
        refine ⟨(η₂ (σ.symm v)).symm (η₁ (σ.symm v) i), ?_⟩
        apply w₂.injective
        rw [Equiv.apply_symm_apply]
        apply (blockDiag σ η₂).injective
        rw [blockDiag_apply_valBlockEquiv, Equiv.apply_symm_apply]
        exact hx
      · rintro ⟨i, rfl⟩
        have h2 : (blockDiag σ η₂ * w₂) (w₂.symm (eVal ⟨v, i⟩)) =
            eVal ⟨v, η₂ (σ.symm v) i⟩ := by
          rw [Perm.mul_apply, Equiv.apply_symm_apply, blockDiag_apply_valBlockEquiv]
        rw [h2] at hx
        refine ⟨(η₁ (σ.symm v)).symm (η₂ (σ.symm v) i), ?_⟩
        apply w₁.injective
        rw [Equiv.apply_symm_apply]
        apply (blockDiag σ η₁).injective
        rw [blockDiag_apply_valBlockEquiv, Equiv.apply_symm_apply]
        exact hx.symm
    -- Both `i ↦ w₁.symm (eVal ⟨v, i⟩)` and `i ↦ w₂.symm (eVal ⟨v, i⟩)` are strictly monotone onto `S₁ = S₂`.
    have hcard (w : Perm (Fin (∑ r : Fin k, m r))) (hw : IsBlockIncreasing σ m w) :
        ∀ i : Fin (m (σ.symm v)),
          (Finset.univ.filter fun a : Fin (m (σ.symm v)) ↦
            w.symm (eVal ⟨v, a⟩) < w.symm (eVal ⟨v, i⟩)).card = i.val := by
      intro i
      have hfilt : (Finset.univ.filter fun a : Fin (m (σ.symm v)) ↦
            w.symm (eVal ⟨v, a⟩) < w.symm (eVal ⟨v, i⟩)) =
          Finset.univ.filter fun a : Fin (m (σ.symm v)) ↦ a < i := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hw v i a hgt)
        · exact hw v a i
      rw [hfilt, ← Finset.card_range i.val]
      refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro t ht
        exact ⟨⟨t, lt_trans (Finset.mem_range.mp ht) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
    -- Any two strictly monotone bijections `Fin t → S₁` agree everywhere!
    have hlt_count (w : Perm (Fin (∑ r : Fin k, m r))) (hw : IsBlockIncreasing σ m w)
        (S : Finset (Fin (∑ r : Fin k, m r)))
        (hSdef : S = Finset.univ.image fun a : Fin (m (σ.symm v)) ↦ w.symm (eVal ⟨v, a⟩))
        (i : Fin (m (σ.symm v))) :
        (S.filter fun z ↦ z < w.symm (eVal ⟨v, i⟩)).card = i.val := by
      rw [← hcard w hw i]
      symm
      refine Finset.card_bij (fun a _ ↦ w.symm (eVal ⟨v, a⟩)) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨hSdef ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a), ha.2⟩
      · intro a₁ _ a₂ _ h
        exact eq_of_heq (Sigma.mk.inj (eVal.injective (w.symm.injective h))).2
      · intro z hz
        rw [Finset.mem_filter, hSdef, Finset.mem_image] at hz
        rcases hz with ⟨⟨a, _, rfl⟩, hlt⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have h1 := hlt_count w₁ hw₁ S₁ rfl j
    have h2 := hlt_count w₂ hw₂ S₁ hS j
    rcases lt_trichotomy (w₁.symm (eVal ⟨v, j⟩)) (w₂.symm (eVal ⟨v, j⟩)) with hlt | heq' | hgt
    · have hsub : (S₁.filter fun z ↦ z < w₁.symm (eVal ⟨v, j⟩)) ⊂
          (S₁.filter fun z ↦ z < w₂.symm (eVal ⟨v, j⟩)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w₁.symm (eVal ⟨v, j⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt⟩,
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hlt⟩
      have := Finset.card_lt_card hsub
      omega
    · exact congrArg Fin.val heq'
    · have hsub : (S₁.filter fun z ↦ z < w₂.symm (eVal ⟨v, j⟩)) ⊂
          (S₁.filter fun z ↦ z < w₁.symm (eVal ⟨v, j⟩)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w₂.symm (eVal ⟨v, j⟩),
            Finset.mem_filter.mpr ⟨hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j), hgt⟩,
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hgt⟩
      have := Finset.card_lt_card hsub
      omega
  subst hw_eq
  refine ⟨rfl, ?_⟩
  have hbd : blockDiag σ η₁ = blockDiag σ η₂ := mul_right_cancel heq
  funext r
  ext j
  let v := σ r
  have hrv : σ.symm v = r := Equiv.symm_apply_apply σ r
  let j' : Fin (m (σ.symm v)) := j.cast (congrArg m hrv.symm)
  have h1 := congrArg (fun f ↦ f (eVal ⟨v, j'⟩)) hbd
  rw [blockDiag_apply_valBlockEquiv, blockDiag_apply_valBlockEquiv] at h1
  have h2 := eq_of_heq (Sigma.mk.inj (eVal.injective h1)).2
  have hval := congrArg Fin.val h2
  rw [perm_cast_val η₁ hrv.symm j, perm_cast_val η₂ hrv.symm j] at hval
  exact hval

/-- **Master Substitution Factorization Law**:
for ANY `σ : Perm (Fin k)` and ANY blocks `τ_r : Perm (Fin (m r))`,
$$F(\Lambda_{\sigma[\tau_0,\dots,\tau_{k-1}]}, q) =
  F(\Lambda_{\sigma[\mathrm{id}_{m_0},\dots,\mathrm{id}_{m_{k-1}}]}, q) \cdot
  \prod_{r : \mathrm{Fin}\, k} F(\Lambda_{\tau_r}, q).$$ -/
public theorem rankGenLower_inflatePerm {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r))) :
    rankGenLower (inflatePerm σ τ) =
      rankGenLower (inflateIdPerm σ m) * ∏ r : Fin k, rankGenLower (τ r) := by
  classical
  let P := Fintype.piFinset fun r : Fin k ↦ lowerInterval (τ r)
  have hprod : ∏ r : Fin k, rankGenLower (τ r) =
      ∑ η ∈ P, Polynomial.X ^ (∑ r : Fin k, length (η r)) := by
    simp only [rankGenLower]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [rankGenLower, rankGenLower, hprod, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ blockDiag σ p.2 * p.1) ?_ ?_ ?_ ?_
  · intro ⟨w, η⟩ hp
    simp only [Finset.mem_product, mem_lowerInterval, P, Fintype.mem_piFinset] at hp ⊢
    exact (blockDiag_mul_weakLE_inflatePerm σ (isBlockIncreasing_of_weakLE_inflateId σ hp.1)).mpr hp
  · intro ⟨w₁, η₁⟩ hp₁ ⟨w₂, η₂⟩ hp₂ heq
    have hw₁ := isBlockIncreasing_of_weakLE_inflateId σ
      (mem_lowerInterval.mp (Finset.mem_product.mp hp₁).1)
    have hw₂ := isBlockIncreasing_of_weakLE_inflateId σ
      (mem_lowerInterval.mp (Finset.mem_product.mp hp₂).1)
    rcases blockDiag_mul_inj σ hw₁ hw₂ heq with ⟨rfl, rfl⟩
    rfl
  · intro u hu
    rcases exists_blockDiag_mul σ m u with ⟨w, η, hwinc, rfl⟩
    have hle := (blockDiag_mul_weakLE_inflatePerm σ hwinc).mp (mem_lowerInterval.mp hu)
    refine ⟨(w, η), ?_, rfl⟩
    simp only [Finset.mem_product, mem_lowerInterval, P, Fintype.mem_piFinset]
    exact hle
  · intro ⟨w, η⟩ hp
    have hw := isBlockIncreasing_of_weakLE_inflateId σ
      (mem_lowerInterval.mp (Finset.mem_product.mp hp).1)
    rw [length_blockDiag_mul σ η hw, pow_add]

/-! ## Rank-symmetry corollaries for general and symmetric-orbit inflation -/

/-- General inflation preserves rank symmetry whenever the weight `σ[id_m]` and all blocks `τ_r`
are rank-symmetric. -/
public theorem isRankSymmetric_inflatePerm {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r)))
    (hw : IsRankSymmetric (inflateIdPerm σ m))
    (hτ : ∀ r : Fin k, IsRankSymmetric (τ r)) :
    IsRankSymmetric (inflatePerm σ τ) := by
  rw [IsRankSymmetric, rankGenLower_inflatePerm]
  exact palindromicPoly_mul hw (palindromicPoly_prod Finset.univ _ fun r _ ↦ hτ r)

/-- If `σ` is an involution and block sizes respect its orbits (`m (σ r) = m r`),
then `inflateIdPerm σ m` is again an involution. -/
public lemma inflateIdPerm_inv_eq {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (hσ : σ⁻¹ = σ) (hm : ∀ r : Fin k, m (σ r) = m r) :
    (inflateIdPerm σ m)⁻¹ = inflateIdPerm σ m := by
  have hσ_symm : ∀ v, σ.symm v = σ v := fun v ↦ congrArg (fun f : Perm (Fin k) ↦ f v) hσ
  have hm_symm : ∀ v, m (σ.symm v) = m v := fun v ↦ by rw [hσ_symm, hm]
  have hval_eq_pos : ∀ (v : Fin k) (j : Fin (m (σ.symm v))),
      valBlockEquiv σ m ⟨v, j⟩ = posBlockEquiv m ⟨v, j.cast (hm_symm v)⟩ := by
    intro v j
    apply Fin.ext
    change (finSigmaFinEquiv (n := fun u ↦ m (σ.symm u)) ⟨v, j⟩ : ℕ) =
      (finSigmaFinEquiv (n := m) ⟨v, j.cast (hm_symm v)⟩ : ℕ)
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    simp only [Fin.val_cast]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ hm_symm _
  have hmul : inflateIdPerm σ m * inflateIdPerm σ m = 1 := by
    ext x
    obtain ⟨⟨v, j⟩, rfl⟩ := (valBlockEquiv σ m).surjective x
    rw [Perm.mul_apply, Perm.one_apply]
    have h1 : inflateIdPerm σ m (posBlockEquiv m ⟨v, j.cast (hm_symm v)⟩) =
        valBlockEquiv σ m ⟨σ v, (j.cast (hm_symm v)).cast (by rw [Equiv.symm_apply_apply])⟩ := by
      simp [inflateIdPerm, inflatePerm]
    rw [hval_eq_pos, h1, hval_eq_pos]
    have h2 : inflateIdPerm σ m (posBlockEquiv m
          ⟨σ v, ((j.cast (hm_symm v)).cast (by rw [Equiv.symm_apply_apply])).cast
            (hm_symm (σ v))⟩) =
        valBlockEquiv σ m ⟨σ (σ v),
          (((j.cast (hm_symm v)).cast (by rw [Equiv.symm_apply_apply])).cast
            (hm_symm (σ v))).cast (by rw [Equiv.symm_apply_apply])⟩ := by
      simp [inflateIdPerm, inflatePerm]
    rw [h2, hval_eq_pos]
    have hσ2 : σ (σ v) = v := by rw [← hσ_symm]; exact Equiv.symm_apply_apply σ v
    exact congrArg Fin.val (congrArg (posBlockEquiv m) (sigma_fin_ext hσ2 (by simp)))
  exact inv_eq_of_mul_eq_one_left hmul

/-- **Symmetric-orbit involution inflation theorem**:
inflating an involution `σ` along orbit-invariant block sizes `m (σ r) = m r` with arbitrary
rank-symmetric blocks `τ_r` always yields a rank-symmetric permutation. -/
public theorem isRankSymmetric_inflatePerm_of_inv {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r)))
    (hσ : σ⁻¹ = σ) (hm : ∀ r : Fin k, m (σ r) = m r)
    (hτ : ∀ r : Fin k, IsRankSymmetric (τ r)) :
    IsRankSymmetric (inflatePerm σ τ) :=
  isRankSymmetric_inflatePerm σ τ (isRankSymmetric_of_inv_eq (inflateIdPerm_inv_eq σ hσ hm)) hτ

/-- Prefix sum of reversed sizes complements the prefix sum of `m`. -/
private lemma prefixSum_rev_add {k : ℕ} (m : Fin k → ℕ) (r : Fin k) :
    prefixSum (fun v ↦ m (Fin.rev v)) (Fin.rev r) + prefixSum m r + m r = ∑ i : Fin k, m i := by
  have h1 : prefixSum (fun v ↦ m (Fin.rev v)) (Fin.rev r) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r < i), m i := by
    unfold prefixSum
    refine Finset.sum_bij (fun (t : Fin (Fin.rev r).val) _ ↦ Fin.rev (Fin.castLE (Fin.rev r).isLt.le t))
      ?_ ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : Fin.castLE (Fin.rev r).isLt.le t < Fin.rev r := t.isLt
      simpa using Fin.rev_lt_rev.mpr hlt
    · intro t₁ _ t₂ _ heq
      have := Fin.rev_injective heq
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro i hi
      have hri : r < i := (Finset.mem_filter.mp hi).2
      have hlt : (Fin.rev i).val < (Fin.rev r).val := Fin.rev_lt_rev.mpr hri
      refine ⟨⟨(Fin.rev i).val, hlt⟩, Finset.mem_univ _, ?_⟩
      ext; simp [Fin.val_rev]; omega
    · intro t _; rfl
  have h2 : prefixSum m r = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < r), m i := by
    unfold prefixSum
    refine Finset.sum_bij (fun (t : Fin r.val) _ ↦ Fin.castLE r.isLt.le t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
    · intro t₁ _ t₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi
      exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro t _; rfl
  rw [h1, h2]
  let sGt := Finset.univ.filter fun i : Fin k ↦ r < i
  let sLt := Finset.univ.filter fun i : Fin k ↦ i < r
  have hd1 : Disjoint sGt sLt := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact lt_asymm (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  have hd2 : r ∉ sGt ∪ sLt := by
    simp [sGt, sLt]
  have huniv : insert r (sGt ∪ sLt) = Finset.univ := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_union, sGt, sLt, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy i r with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  calc ∑ i ∈ sGt, m i + ∑ i ∈ sLt, m i + m r
      = m r + ∑ i ∈ sGt ∪ sLt, m i := by rw [Finset.sum_union hd1]; omega
    _ = ∑ i ∈ insert r (sGt ∪ sLt), m i := (Finset.sum_insert hd2).symm
    _ = ∑ i : Fin k, m i := by rw [huniv]

/-- If `σ` is a reverse-complement involution (`σ⁻¹ = w₀ σ w₀`) and block sizes respect
its symmetry orbits (`m (Fin.rev (σ r)) = m r`), then `inflateIdPerm σ m` is again
a reverse-complement involution. -/
public lemma inflateIdPerm_rcInv_eq {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (hσ : σ⁻¹ = reversePerm * σ * reversePerm)
    (hm : ∀ r : Fin k, m (Fin.rev (σ r)) = m r) :
    (inflateIdPerm σ m)⁻¹ = reversePerm * inflateIdPerm σ m * reversePerm := by
  have hσ_symm : ∀ v, σ.symm v = Fin.rev (σ (Fin.rev v)) := fun v ↦ by
    have := congrArg (fun f : Perm (Fin k) ↦ f v) hσ
    simpa [Perm.mul_apply] using this
  have hm_symm : ∀ v, m (σ.symm v) = m (Fin.rev v) := fun v ↦ by
    rw [hσ_symm, hm (Fin.rev v)]
  -- Key identity: `reversePerm (posBlockEquiv m ⟨r, j⟩) = valBlockEquiv σ m ⟨Fin.rev r, (Fin.rev j).cast ...⟩`.
  have hrev_pos : ∀ (r : Fin k) (j : Fin (m r)),
      reversePerm (posBlockEquiv m ⟨r, j⟩) =
        valBlockEquiv σ m ⟨Fin.rev r, (Fin.rev j).cast (by rw [hm_symm, Fin.rev_rev])⟩ := by
    intro r j
    apply Fin.ext
    rw [reversePerm_apply, Fin.val_rev, posBlockEquiv, valBlockEquiv, Equiv.trans_apply,
      finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    change (∑ i : Fin k, m i) - (prefixSum m r + j.val + 1) =
      prefixSum (fun v ↦ m (σ.symm v)) (Fin.rev r) + (m r - (j.val + 1))
    have hpre_eq : prefixSum (fun v ↦ m (σ.symm v)) (Fin.rev r) =
        prefixSum (fun v ↦ m (Fin.rev v)) (Fin.rev r) := by
      unfold prefixSum
      refine Finset.sum_congr rfl fun i _ ↦ hm_symm _
    rw [hpre_eq]
    have hsum := prefixSum_rev_add m r
    have hj : j.val < m r := j.isLt
    omega
  have hrev_val : ∀ (v : Fin k) (j : Fin (m (σ.symm v))),
      reversePerm (valBlockEquiv σ m ⟨v, j⟩) =
        posBlockEquiv m ⟨Fin.rev v, (Fin.rev j).cast (hm_symm v)⟩ := by
    intro v j
    have hr := hrev_pos (Fin.rev v) ((Fin.rev j).cast (hm_symm v))
    have h1 : reversePerm (reversePerm (posBlockEquiv m ⟨Fin.rev v, (Fin.rev j).cast (hm_symm v)⟩)) =
        posBlockEquiv m ⟨Fin.rev v, (Fin.rev j).cast (hm_symm v)⟩ := by
      simp [reversePerm]
    rw [← h1, hr]
    congr 1
    apply congrArg (valBlockEquiv σ m)
    refine sigma_fin_ext (Fin.rev_rev v).symm ?_
    simp only [Fin.val_cast, Fin.val_rev]
    have hm1 : m (σ.symm v) = m v.rev := hm_symm v
    have hj : j.val < m (σ.symm v) := j.isLt
    omega
  ext x
  obtain ⟨⟨v, j⟩, rfl⟩ := (valBlockEquiv σ m).surjective x
  apply congrArg Fin.val
  change (inflateIdPerm σ m).symm (valBlockEquiv σ m ⟨v, j⟩) =
    reversePerm (inflateIdPerm σ m (reversePerm (valBlockEquiv σ m ⟨v, j⟩)))
  rw [inflateIdPerm, inflatePerm_symm_valBlockEquiv, hrev_val]
  change posBlockEquiv m ⟨σ.symm v, j⟩ = _
  have happ : inflatePerm σ (fun _ ↦ (1 : Perm (Fin (m _))))
      (posBlockEquiv m ⟨Fin.rev v, (Fin.rev j).cast (hm_symm v)⟩) =
      valBlockEquiv σ m ⟨σ (Fin.rev v),
        ((Fin.rev j).cast (hm_symm v)).cast (by rw [Equiv.symm_apply_apply])⟩ := by
    simp [inflatePerm]
  rw [happ, hrev_val]
  apply congrArg (posBlockEquiv m)
  refine sigma_fin_ext (hσ_symm v) ?_
  simp only [Fin.val_cast, Fin.val_rev]
  have hm1 : m (σ.symm v) = m v.rev := hm_symm v
  have hm2 : m (σ.symm (σ v.rev)) = m v.rev := by rw [Equiv.symm_apply_apply]
  have hj : j.val < m (σ.symm v) := j.isLt
  omega

/-- **Symmetric-orbit reverse-complement involution inflation theorem**:
inflating a reverse-complement involution `σ` along orbit-invariant block sizes
`m (Fin.rev (σ r)) = m r` with arbitrary rank-symmetric blocks `τ_r` always yields a
rank-symmetric permutation. -/
public theorem isRankSymmetric_inflatePerm_of_rcInv {k : ℕ} (σ : Perm (Fin k)) {m : Fin k → ℕ}
    (τ : ∀ r : Fin k, Perm (Fin (m r)))
    (hσ : σ⁻¹ = reversePerm * σ * reversePerm)
    (hm : ∀ r : Fin k, m (Fin.rev (σ r)) = m r)
    (hτ : ∀ r : Fin k, IsRankSymmetric (τ r)) :
    IsRankSymmetric (inflatePerm σ τ) :=
  isRankSymmetric_inflatePerm σ τ
    (isRankSymmetric_of_inv_eq_conj_reversePerm (inflateIdPerm_rcInv_eq σ hσ hm)) hτ

end WeakBruhat
