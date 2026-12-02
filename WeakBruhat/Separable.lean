/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import WeakBruhat.Inversion

/-!
# Separable permutations and separating trees

A permutation `π : Perm (Fin n)` is **separable** if it avoids the classical patterns `2413`
and `3142`.

This module defines:
* Classical pattern containment and avoidance (`ContainsPattern`, `AvoidsPattern`),
* Direct sum (`directSumPerm`) and skew sum (`skewSumPerm`) of permutations,
* Separating trees (`SeparatingTree`) and their evaluation (`SeparatingTree.toPerm`),
* The Bose–Buss–Lubiw characterization (`exists_separatingTree`): every nonempty separable
  permutation arises from a separating tree.
-/

@[expose] public section

namespace WeakBruhat

open Equiv

variable {n : ℕ}

/-- Classical pattern containment: `σ` contains `τ` via an order-preserving embedding of positions. -/
public def ContainsPattern {k : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin k)) : Prop :=
  ∃ φ : Fin k ↪o Fin n, ∀ a b : Fin k, σ (φ a) < σ (φ b) ↔ τ a < τ b

/-- Pattern avoidance. -/
public def AvoidsPattern {k : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin k)) : Prop :=
  ¬ ContainsPattern σ τ

/-- Build a permutation from a purported one-line map (identity fallback if not bijective). -/
public noncomputable def ofOneLine {k : ℕ} (vals : Fin k → Fin k) : Perm (Fin k) :=
  if h : Function.Bijective vals then Equiv.ofBijective vals h else 1

private lemma bijective_pattern2413 : Function.Bijective (![1, 3, 0, 2] : Fin 4 → Fin 4) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro y
    fin_cases y
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩

private lemma bijective_pattern3142 : Function.Bijective (![2, 0, 3, 1] : Fin 4 → Fin 4) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro y
    fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- Pattern `2413` (0-based one-line: `1, 3, 0, 2`). -/
public noncomputable def pattern2413 : Perm (Fin 4) :=
  ofOneLine ![1, 3, 0, 2]

/-- Pattern `3142` (0-based one-line: `2, 0, 3, 1`). -/
public noncomputable def pattern3142 : Perm (Fin 4) :=
  ofOneLine ![2, 0, 3, 1]

@[simp] public lemma pattern2413_apply (i : Fin 4) :
    pattern2413 i = (![1, 3, 0, 2] : Fin 4 → Fin 4) i := by
  unfold pattern2413 ofOneLine
  simp only [bijective_pattern2413, ↓reduceDIte]
  rfl

@[simp] public lemma pattern3142_apply (i : Fin 4) :
    pattern3142 i = (![2, 0, 3, 1] : Fin 4 → Fin 4) i := by
  unfold pattern3142 ofOneLine
  simp only [bijective_pattern3142, ↓reduceDIte]
  rfl

/-- Separable ⇔ avoids `2413` and `3142`. -/
public def IsSeparable (π : Perm (Fin n)) : Prop :=
  AvoidsPattern π pattern2413 ∧ AvoidsPattern π pattern3142

/-- Witnessing `ContainsPattern σ pattern2413` from four ordered indices `i₀ < i₁ < i₂ < i₃`
whose images satisfy `σ i₂ < σ i₀ < σ i₃ < σ i₁`. -/
public lemma containsPattern_2413_of_indices {σ : Perm (Fin n)} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hv1 : σ i₂ < σ i₀) (hv2 : σ i₀ < σ i₃) (hv3 : σ i₃ < σ i₁) :
    ContainsPattern σ pattern2413 := by
  let f : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  have hf_strict : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
    · exact lt_trans h01 h12
    · exact lt_trans h01 (lt_trans h12 h23)
    · exact lt_trans h12 h23
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, ?_⟩
  intro a b
  have hv_all : σ i₂ < σ i₃ := lt_trans hv1 hv2
  have hv_all2 : σ i₂ < σ i₁ := lt_trans hv_all hv3
  have hv_all3 : σ i₀ < σ i₁ := lt_trans hv2 hv3
  fin_cases a <;> fin_cases b <;>
    simp [f, pattern2413_apply, hv1, hv2, hv3, hv_all, hv_all2, hv_all3,
      not_lt.mpr (le_of_lt hv1), not_lt.mpr (le_of_lt hv2), not_lt.mpr (le_of_lt hv3),
      not_lt.mpr (le_of_lt hv_all), not_lt.mpr (le_of_lt hv_all2), not_lt.mpr (le_of_lt hv_all3)]

/-- Witnessing `ContainsPattern σ pattern3142` from four ordered indices `i₀ < i₁ < i₂ < i₃`
whose images satisfy `σ i₁ < σ i₃ < σ i₀ < σ i₂`. -/
public lemma containsPattern_3142_of_indices {σ : Perm (Fin n)} {i₀ i₁ i₂ i₃ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hv1 : σ i₁ < σ i₃) (hv2 : σ i₃ < σ i₀) (hv3 : σ i₀ < σ i₂) :
    ContainsPattern σ pattern3142 := by
  let f : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  have hf_strict : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
    · exact lt_trans h01 h12
    · exact lt_trans h01 (lt_trans h12 h23)
    · exact lt_trans h12 h23
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, ?_⟩
  intro a b
  have hv_all : σ i₁ < σ i₀ := lt_trans hv1 hv2
  have hv_all2 : σ i₁ < σ i₂ := lt_trans hv_all hv3
  have hv_all3 : σ i₃ < σ i₂ := lt_trans hv2 hv3
  fin_cases a <;> fin_cases b <;>
    simp [f, pattern3142_apply, hv1, hv2, hv3, hv_all, hv_all2, hv_all3,
      not_lt.mpr (le_of_lt hv1), not_lt.mpr (le_of_lt hv2), not_lt.mpr (le_of_lt hv3),
      not_lt.mpr (le_of_lt hv_all), not_lt.mpr (le_of_lt hv_all2), not_lt.mpr (le_of_lt hv_all3)]

/-! ## Direct sum and skew sum of permutations -/

/-- Direct sum `α ⊕ β` of permutations `α ∈ S_a` and `β ∈ S_b`. -/
public def directSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)

/-- Skew sum `α ⊖ β` of permutations `α ∈ S_a` and `β ∈ S_b`:
the first `a` positions receive values `{b, …, b + a - 1}` ordered by `α`,
and the last `b` positions receive values `{0, …, b - 1}` ordered by `β`. -/
public def skewSumPerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr α β).trans
      ((Equiv.sumComm (Fin a) (Fin b)).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm b a)))))

@[simp] public lemma directSumPerm_castAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (i : Fin a) :
    directSumPerm α β (Fin.castAdd b i) = Fin.castAdd b (α i) := by
  simp [directSumPerm, finSumFinEquiv_symm_apply_castAdd]

@[simp] public lemma directSumPerm_natAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (j : Fin b) :
    directSumPerm α β (Fin.natAdd a j) = Fin.natAdd a (β j) := by
  simp [directSumPerm, finSumFinEquiv_symm_apply_natAdd]

@[simp] public lemma directSumPerm_symm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    (directSumPerm α β).symm = directSumPerm α.symm β.symm := by
  apply Equiv.ext
  intro x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · apply (directSumPerm α β).injective
    simp
  · apply (directSumPerm α β).injective
    simp

@[simp] public lemma skewSumPerm_castAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (i : Fin a) :
    skewSumPerm α β (Fin.castAdd b i) =
      finCongr (Nat.add_comm b a) (Fin.natAdd b (α i)) := by
  simp [skewSumPerm, finSumFinEquiv_symm_apply_castAdd]

@[simp] public lemma skewSumPerm_natAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (j : Fin b) :
    skewSumPerm α β (Fin.natAdd a j) =
      finCongr (Nat.add_comm b a) (Fin.castAdd a (β j)) := by
  simp [skewSumPerm, finSumFinEquiv_symm_apply_natAdd]

@[simp] public lemma skewSumPerm_symm_natAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (i : Fin a) :
    (skewSumPerm α β).symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i)) =
      Fin.castAdd b (α.symm i) := by
  apply (skewSumPerm α β).injective
  simp

@[simp] public lemma skewSumPerm_symm_castAdd {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b))
    (j : Fin b) :
    (skewSumPerm α β).symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) =
      Fin.natAdd a (β.symm j) := by
  apply (skewSumPerm α β).injective
  simp

/-- Transport a permutation across a length equality `h : m = n`. -/
public def castPerm {m n : ℕ} (h : m = n) (π : Perm (Fin m)) : Perm (Fin n) :=
  (finCongr h).symm.trans (π.trans (finCongr h))

@[simp] public lemma castPerm_rfl (π : Perm (Fin n)) : castPerm rfl π = π := by
  ext x; simp [castPerm]

@[simp] public lemma castPerm_apply {m n : ℕ} (h : m = n) (π : Perm (Fin m)) (i : Fin n) :
    (castPerm h π i).val = (π (finCongr h.symm i)).val := by
  simp [castPerm]

/-- Right-multiplying a direct sum by `w₀` produces a skew sum (up to `a + b = b + a`). -/
public lemma directSumPerm_mul_reversePerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    directSumPerm α β * reversePerm =
      castPerm (Nat.add_comm b a) (skewSumPerm (β * reversePerm) (α * reversePerm)) := by
  ext x
  rw [Perm.mul_apply, reversePerm_apply, castPerm_apply]
  by_cases hx : x.val < b
  · let j : Fin b := ⟨x.val, hx⟩
    have hrev : Fin.rev x = Fin.natAdd a (Fin.rev j) := by
      ext; simp [j, Fin.val_rev]; omega
    have hcast : finCongr (Nat.add_comm b a).symm x = Fin.castAdd a j := by
      ext; simp [j]
    rw [hrev, directSumPerm_natAdd, hcast, skewSumPerm_castAdd]
    simp [Perm.mul_apply, reversePerm_apply]
    omega
  · let i : Fin a := ⟨x.val - b, by omega⟩
    have hrev : Fin.rev x = Fin.castAdd b (Fin.rev i) := by
      ext; simp [i, Fin.val_rev]; omega
    have hcast : finCongr (Nat.add_comm b a).symm x = Fin.natAdd b i := by
      ext; simp [i]; omega
    rw [hrev, directSumPerm_castAdd, hcast, skewSumPerm_natAdd]
    simp [Perm.mul_apply, reversePerm_apply]

/-- Right-multiplying a skew sum by `w₀` produces a direct sum (up to `a + b = b + a`). -/
public lemma skewSumPerm_mul_reversePerm {a b : ℕ} (α : Perm (Fin a)) (β : Perm (Fin b)) :
    skewSumPerm α β * reversePerm =
      castPerm (Nat.add_comm b a) (directSumPerm (β * reversePerm) (α * reversePerm)) := by
  ext x
  rw [Perm.mul_apply, reversePerm_apply, castPerm_apply]
  by_cases hx : x.val < b
  · let j : Fin b := ⟨x.val, hx⟩
    have hrev : Fin.rev x = Fin.natAdd a (Fin.rev j) := by
      ext; simp [j, Fin.val_rev]; omega
    have hcast : finCongr (Nat.add_comm b a).symm x = Fin.castAdd a j := by
      ext; simp [j]
    rw [hrev, skewSumPerm_natAdd, hcast, directSumPerm_castAdd]
    simp [Perm.mul_apply, reversePerm_apply]
  · let i : Fin a := ⟨x.val - b, by omega⟩
    have hrev : Fin.rev x = Fin.castAdd b (Fin.rev i) := by
      ext; simp [i, Fin.val_rev]; omega
    have hcast : finCongr (Nat.add_comm b a).symm x = Fin.natAdd b i := by
      ext; simp [i]; omega
    rw [hrev, skewSumPerm_castAdd, hcast, directSumPerm_natAdd]
    simp [Perm.mul_apply, reversePerm_apply]
    omega

/-! ## Separating trees and Bose–Buss–Lubiw decomposition -/

/-- Binary separating tree indexed by the size `n ≥ 1` of the permutation it builds. -/
public inductive SeparatingTree : ℕ → Type
  | leaf : SeparatingTree 1
  | directSum {a b : ℕ} : SeparatingTree a → SeparatingTree b → SeparatingTree (a + b)
  | skewSum {a b : ℕ} : SeparatingTree a → SeparatingTree b → SeparatingTree (a + b)

/-- Permutation realized by a separating tree. -/
public def SeparatingTree.toPerm : {n : ℕ} → SeparatingTree n → Perm (Fin n)
  | _, .leaf => 1
  | _, .directSum t₁ t₂ => directSumPerm t₁.toPerm t₂.toPerm
  | _, .skewSum t₁ t₂ => skewSumPerm t₁.toPerm t₂.toPerm

/-- Transport a separating tree across an equality of sizes. -/
public def SeparatingTree.cast {m n : ℕ} (h : m = n) (t : SeparatingTree m) :
    SeparatingTree n :=
  h ▸ t

public lemma SeparatingTree.toPerm_cast {m n : ℕ} (h : m = n) (t : SeparatingTree m) :
    (t.cast h).toPerm = castPerm h t.toPerm := by
  subst h
  simp [SeparatingTree.cast]

/-- Delete the maximum value `Fin.last m` from a permutation `π ∈ S_{m+1}` to obtain `π' ∈ S_m`. -/
private def deleteMax {m : ℕ} (π : Perm (Fin (m + 1))) : Perm (Fin m) :=
  let p := π.symm (Fin.last m)
  have hne : ∀ i : Fin m, π (p.succAbove i) ≠ Fin.last m := fun i h ↦
    Fin.succAbove_ne p i (π.injective (by simpa [p] using h))
  have hne_inv : ∀ y : Fin m, π.symm y.castSucc ≠ p := fun y h ↦
    Fin.castSucc_ne_last y (by
      have := congrArg π h
      simp [p] at this)
  { toFun := fun i ↦ (π (p.succAbove i)).castPred (hne i)
    invFun := fun y ↦
      if h : (π.symm y.castSucc).val < p.val then
        ⟨(π.symm y.castSucc).val, lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
      else
        ⟨(π.symm y.castSucc).val - 1, by
          have hgt : p.val < (π.symm y.castSucc).val :=
            lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ hne_inv y (Fin.ext heq.symm))
          omega⟩
    left_inv := fun i ↦ by
      ext
      simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
      by_cases hi : i.val < p.val
      · have hi' : i.castSucc < p := hi
        have hval : (p.succAbove i).val = i.val := by
          rw [Fin.succAbove_of_castSucc_lt p i hi']; rfl
        simp [hval, hi]
      · have hle : p ≤ i.castSucc := not_lt.mp hi
        have hval : (p.succAbove i).val = i.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc p i hle]; rfl
        have hnot : ¬ i.val + 1 < p.val := by omega
        simp [hval, hnot]
    right_inv := fun y ↦ by
      ext
      change (π (p.succAbove _)).val = y.val
      by_cases h : (π.symm y.castSucc).val < p.val
      · simp only [h, ↓reduceDIte]
        have hlt : (⟨(π.symm y.castSucc).val,
            lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin m).castSucc < p := h
        have hsucc : p.succAbove ⟨(π.symm y.castSucc).val,
            lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ = π.symm y.castSucc := by
          ext; rw [Fin.succAbove_of_castSucc_lt p _ hlt]; rfl
        rw [hsucc]; simp
      · simp only [h, ↓reduceDIte]
        have hgt : p.val < (π.symm y.castSucc).val :=
          lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ hne_inv y (Fin.ext heq.symm))
        let idx : Fin m := ⟨(π.symm y.castSucc).val - 1, by omega⟩
        have hle : p ≤ idx.castSucc := by
          show p.val ≤ (π.symm y.castSucc).val - 1; omega
        have hsucc : p.succAbove idx = π.symm y.castSucc := by
          ext
          rw [Fin.succAbove_of_le_castSucc p idx hle]
          show (π.symm y.castSucc).val - 1 + 1 = (π.symm y.castSucc).val
          omega
        rw [hsucc]; simp }

private lemma deleteMax_val {m : ℕ} (π : Perm (Fin (m + 1))) (i : Fin m) :
    (deleteMax π i).val = (π ((π.symm (Fin.last m)).succAbove i)).val := rfl

private lemma isSeparable_deleteMax {m : ℕ} {π : Perm (Fin (m + 1))} (h : IsSeparable π) :
    IsSeparable (deleteMax π) := by
  let p := π.symm (Fin.last m)
  have hlift : ∀ {k : ℕ} (τ : Perm (Fin k)),
      ContainsPattern (deleteMax π) τ → ContainsPattern π τ := by
    intro k τ ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.succAboveOrderEmb p), ?_⟩
    intro a b
    rw [← hφ a b]
    change (π (p.succAbove (φ a))).val < (π (p.succAbove (φ b))).val ↔
      (deleteMax π (φ a)).val < (deleteMax π (φ b)).val
    rw [deleteMax_val, deleteMax_val]
  exact ⟨fun hc ↦ h.1 (hlift pattern2413 hc), fun hc ↦ h.2 (hlift pattern3142 hc)⟩

/-- If `π : Perm (Fin n)` maps `{0, …, k-1}` into `{0, …, k-1}` (`k ≤ n`),
then it maps `{k, …, n-1}` into `{k, …, n-1}`. -/
private lemma ge_of_directCut {π : Perm (Fin n)} {k : ℕ} (hkn : k ≤ n)
    (hdir : ∀ t : Fin n, t.val < k → (π t).val < k) :
    ∀ t : Fin n, k ≤ t.val → k ≤ (π t).val := by
  intro t ht
  by_contra hlt
  let A := Finset.univ.filter fun u : Fin n ↦ u.val < k
  let B := Finset.univ.filter fun u : Fin n ↦ (π u).val < k
  have hAB : A ⊆ B := fun u hu ↦ by
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, hdir u hu.2⟩
  have hcardA : A.card = k := calc
    A.card = (Finset.range k).card :=
      Finset.card_bij (fun u _ ↦ u.val)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    _ = k := Finset.card_range k
  have hcardB : B.card = k := calc
    B.card = (Finset.range k).card :=
      Finset.card_bij (fun u _ ↦ (π u).val)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ π.injective (Fin.ext h))
        (fun x hx ↦ ⟨π.symm ⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hkn⟩,
          by simp [B, Finset.mem_range.mp hx], by simp⟩)
    _ = k := Finset.card_range k
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
  have htmem : t ∈ A := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
  have := (Finset.mem_filter.mp htmem).2
  omega

/-- If `π : Perm (Fin n)` maps `{0, …, k-1}` into `{n - k, …, n - 1}` (`k ≤ n`),
then it maps `{k, …, n-1}` into `{0, …, n - k - 1}`. -/
private lemma lt_of_skewCut {π : Perm (Fin n)} {k : ℕ} (hkn : k ≤ n)
    (hskew : ∀ t : Fin n, t.val < k → n - k ≤ (π t).val) :
    ∀ t : Fin n, k ≤ t.val → (π t).val < n - k := by
  intro t ht
  have hdir : ∀ u : Fin n, u.val < k → (((reversePerm : Perm (Fin n)) * π) u).val < k := fun u hu ↦ by
    have := hskew u hu
    simp only [Perm.mul_apply, reversePerm_apply, Fin.val_rev]
    omega
  have hge := ge_of_directCut hkn hdir t ht
  simp only [Perm.mul_apply, reversePerm_apply, Fin.val_rev] at hge
  omega

/-- If `π : Perm (Fin n)` maps every `i < k` strictly below every `j ≥ k`,
then `π` has a direct cut at `k`. -/
public lemma directCut_of_lt_sep {π : Perm (Fin n)} {k : ℕ}
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → π i < π j) :
    ∀ i : Fin n, i.val < k → (π i).val < k := by
  intro i hi
  by_contra hge
  have hk : k ≤ (π i).val := not_lt.mp hge
  let S := Finset.univ.filter fun j : Fin n ↦ j.val < k
  have hcardS : S.card ≤ k := by
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = k := Finset.card_range k
  let T := Finset.univ.filter fun j : Fin n ↦ (π j).val ≤ (π i).val
  have hT_sub_S : T ⊆ S := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hjge
    have hlt := hsep i j hi (not_lt.mp hjge)
    exact not_lt.mpr hj.2 hlt
  have hcardT : (π i).val + 1 ≤ T.card := by
    have hbij : T.card = (Finset.range ((π i).val + 1)).card := by
      refine Finset.card_bij (fun j _ ↦ (π j).val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      · intro j₁ _ j₂ _ heq
        exact π.injective (Fin.ext heq)
      · intro v hv
        rw [Finset.mem_range] at hv
        let vf : Fin n := ⟨v, lt_of_le_of_lt (Nat.le_of_lt_succ hv) (π i).isLt⟩
        refine ⟨π.symm vf, ?_, by simp [vf]⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact Nat.le_of_lt_succ hv
    rw [hbij, Finset.card_range]
  have := le_trans hcardT (le_trans (Finset.card_le_card hT_sub_S) hcardS)
  omega

/-- Mirror of `directCut_of_lt_sep`: if `π` maps every `i < k` strictly above every `j ≥ k`,
then `π` has a skew cut at `k`. -/
private lemma skewCut_of_gt_sep {π : Perm (Fin n)} {k : ℕ}
    (hsep : ∀ i j : Fin n, i.val < k → k ≤ j.val → π j < π i) :
    ∀ i : Fin n, i.val < k → n - k ≤ (π i).val := by
  intro i hi
  have hdir : ∀ i' : Fin n, i'.val < k → (((reversePerm : Perm (Fin n)) * π) i').val < k :=
    directCut_of_lt_sep fun a b ha hb ↦ by
      simpa [Perm.mul_apply, reversePerm_apply, Fin.rev_lt_rev] using hsep a b ha hb
  have h1 := hdir i hi
  simp only [Perm.mul_apply, reversePerm_apply, Fin.val_rev] at h1
  omega

/-- Core Bose–Buss–Lubiw decomposition step: every separable permutation of size `n ≥ 2`
admits either a proper direct-sum cut or a proper skew-sum cut. -/
private theorem exists_directOrSkew_of_separable :
    ∀ {n : ℕ} (π : Perm (Fin n)), 2 ≤ n → IsSeparable π →
      (∃ k, 0 < k ∧ k < n ∧ ∀ i : Fin n, i.val < k → (π i).val < k) ∨
      (∃ k, 0 < k ∧ k < n ∧ ∀ i : Fin n, i.val < k → n - k ≤ (π i).val) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ m ih =>
    intro π hn hsep
    by_cases hm : m = 1
    · subst hm
      have h0lt : (π 0).val < 2 := (π 0).isLt
      have h0 : (π 0).val = 0 ∨ (π 0).val = 1 := by omega
      rcases h0 with h0 | h0
      · refine Or.inl ⟨1, by omega, by omega, fun i hi ↦ ?_⟩
        have : i = 0 := Fin.ext (show i.val = 0 by omega)
        rw [this, h0]; omega
      · refine Or.inr ⟨1, by omega, by omega, fun i hi ↦ ?_⟩
        have : i = 0 := Fin.ext (show i.val = 0 by omega)
        rw [this, h0]
    · have hm2 : 2 ≤ m := by omega
      let p : Fin (m + 1) := π.symm (Fin.last m)
      have hp_val : (π p).val = m := by simp [p]
      have hsep' : IsSeparable (deleteMax π) := isSeparable_deleteMax hsep
      rcases ih (deleteMax π) hm2 hsep' with
        ⟨k, hk0, hkm, hdir⟩ | ⟨k, hk0, hkm, hskew⟩
      · -- Case 1: `deleteMax π` has a direct cut at `k` (`0 < k < m`).
        by_cases hp_ge : k ≤ p.val
        · refine Or.inl ⟨k, hk0, by omega, fun i hi ↦ ?_⟩
          let i' : Fin m := ⟨i.val, by omega⟩
          have hi_lt : i'.castSucc < p := by show i.val < p.val; omega
          have hsucc : p.succAbove i' = i := by
            ext; rw [Fin.succAbove_of_castSucc_lt p i' hi_lt]; rfl
          rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc]]
          exact hdir i' hi
        · by_cases hp0 : p.val = 0
          · refine Or.inr ⟨1, by omega, by omega, fun i hi ↦ ?_⟩
            have hip : i = p := Fin.ext (by omega)
            rw [hip, hp_val]; omega
          · by_cases horder : ∀ i j : Fin (m + 1),
                i.val < p.val → p.val < j.val → j.val ≤ k → π i < π j
            · refine Or.inl ⟨p.val, by omega, by omega, directCut_of_lt_sep fun i j hi hj ↦ ?_⟩
              by_cases hjp : j = p
              · rw [hjp]; exact Fin.lt_def.mpr (by
                  rw [hp_val]
                  exact lt_of_le_of_ne (Nat.le_of_lt_succ (π i).isLt) fun heq ↦
                    (ne_of_lt hi) (congrArg Fin.val (π.injective (by
                      ext; rw [heq, hp_val]))))
              · have hjgt : p.val < j.val :=
                  lt_of_le_of_ne hj fun heq ↦ hjp (Fin.ext heq.symm)
                by_cases hjk : j.val ≤ k
                · exact horder i j hi hjgt hjk
                · let i' : Fin m := ⟨i.val, by omega⟩
                  have hsucc_i : p.succAbove i' = i := by
                    ext; rw [Fin.succAbove_of_castSucc_lt p i' hi]; rfl
                  have hpi : (π i).val < k := by
                    rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc_i]]
                    exact hdir i' (by show i.val < k; omega)
                  let j' : Fin m := ⟨j.val - 1, by omega⟩
                  have hj_le : p ≤ j'.castSucc := by show p.val ≤ j.val - 1; omega
                  have hsucc_j : p.succAbove j' = j := by
                    ext; rw [Fin.succAbove_of_le_castSucc p j' hj_le]
                    show j.val - 1 + 1 = j.val; omega
                  have hpj : k ≤ (π j).val := by
                    rw [show (π j).val = (deleteMax π j').val by rw [deleteMax_val, hsucc_j]]
                    exact ge_of_directCut (le_of_lt hkm) hdir j' (by show k ≤ j.val - 1; omega)
                  exact Fin.lt_def.mpr (lt_of_lt_of_le hpi hpj)
            · push Not at horder
              rcases horder with ⟨i, j, hi, hjp, hjk, hji⟩
              have hne_ij : i ≠ j := fun h ↦ by omega
              have hv1 : π j < π i := lt_of_le_of_ne hji (π.injective.ne hne_ij.symm)
              let l : Fin (m + 1) := ⟨k + 1, by omega⟩
              let i' : Fin m := ⟨i.val, by omega⟩
              have hsucc_i : p.succAbove i' = i := by
                ext; rw [Fin.succAbove_of_castSucc_lt p i' hi]; rfl
              have hpi : (π i).val < k := by
                rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc_i]]
                exact hdir i' (by show i.val < k; omega)
              let l' : Fin m := ⟨k, hkm⟩
              have hl_le : p ≤ l'.castSucc := by show p.val ≤ k; omega
              have hsucc_l : p.succAbove l' = l := by
                ext; rw [Fin.succAbove_of_le_castSucc p l' hl_le]; rfl
              have hpl : k ≤ (π l).val := by
                rw [show (π l).val = (deleteMax π l').val by rw [deleteMax_val, hsucc_l]]
                exact ge_of_directCut (le_of_lt hkm) hdir l' (le_refl k)
              have hpl_lt_m : (π l).val < m := by
                rw [show (π l).val = (deleteMax π l').val by rw [deleteMax_val, hsucc_l]]
                exact (deleteMax π l').isLt
              have hc := containsPattern_2413_of_indices
                (show i < p from hi) (show p < j from hjp) (show j < l by show j.val < k + 1; omega)
                hv1 (Fin.lt_def.mpr (lt_of_lt_of_le hpi hpl))
                (Fin.lt_def.mpr (by rw [hp_val]; exact hpl_lt_m))
              exact (hsep.1 hc).elim
      · -- Case 2: `deleteMax π` has a skew cut at `k` (`0 < k < m`).
        by_cases hp_le : p.val ≤ k
        · refine Or.inr ⟨k + 1, by omega, by omega, fun i hi ↦ ?_⟩
          by_cases hip : i = p
          · rw [hip, hp_val]; omega
          · by_cases hilt : i.val < p.val
            · let i' : Fin m := ⟨i.val, by omega⟩
              have hsucc : p.succAbove i' = i := by
                ext; rw [Fin.succAbove_of_castSucc_lt p i' hilt]; rfl
              rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc]]
              have := hskew i' (by show i.val < k; omega)
              omega
            · have hp_lt_i : p.val < i.val :=
                lt_of_le_of_ne (not_lt.mp hilt) fun h ↦ hip (Fin.ext h.symm)
              let i' : Fin m := ⟨i.val - 1, by omega⟩
              have hle : p ≤ i'.castSucc := by show p.val ≤ i.val - 1; omega
              have hsucc : p.succAbove i' = i := by
                ext; rw [Fin.succAbove_of_le_castSucc p i' hle]
                show i.val - 1 + 1 = i.val; omega
              rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc]]
              have := hskew i' (by show i.val - 1 < k; omega)
              omega
        · by_cases hpm : p.val = m
          · refine Or.inl ⟨m, by omega, by omega, fun i hi ↦ ?_⟩
            have hip : i ≠ p := fun h ↦ by rw [h] at hi; omega
            exact lt_of_le_of_ne (Nat.le_of_lt_succ (π i).isLt) fun heq ↦
              hip (π.injective (by ext; rw [heq, hp_val]))
          · by_cases horder : ∀ i j : Fin (m + 1),
                k ≤ i.val → i.val < p.val → p.val < j.val → π j < π i
            · refine Or.inr ⟨p.val + 1, by omega, by omega, skewCut_of_gt_sep fun i j hi hj ↦ ?_⟩
              have hjp : p.val < j.val := by omega
              by_cases hip : i = p
              · rw [hip]; exact Fin.lt_def.mpr (by
                  rw [hp_val]
                  exact lt_of_le_of_ne (Nat.le_of_lt_succ (π j).isLt) fun heq ↦
                    (ne_of_lt hjp) (congrArg Fin.val (π.injective (by
                      ext; rw [heq, hp_val]))).symm)
              · have hilt : i.val < p.val :=
                  lt_of_le_of_ne (Nat.le_of_lt_succ hi) fun heq ↦ hip (Fin.ext heq)
                by_cases hik : k ≤ i.val
                · exact horder i j hik hilt hjp
                · let i' : Fin m := ⟨i.val, by omega⟩
                  have hsucc_i : p.succAbove i' = i := by
                    ext; rw [Fin.succAbove_of_castSucc_lt p i' hilt]; rfl
                  have hpi : m - k ≤ (π i).val := by
                    rw [show (π i).val = (deleteMax π i').val by rw [deleteMax_val, hsucc_i]]
                    exact hskew i' (not_le.mp hik)
                  let j' : Fin m := ⟨j.val - 1, by omega⟩
                  have hj_le : p ≤ j'.castSucc := by show p.val ≤ j.val - 1; omega
                  have hsucc_j : p.succAbove j' = j := by
                    ext; rw [Fin.succAbove_of_le_castSucc p j' hj_le]
                    show j.val - 1 + 1 = j.val; omega
                  have hpj : (π j).val < m - k := by
                    rw [show (π j).val = (deleteMax π j').val by rw [deleteMax_val, hsucc_j]]
                    exact lt_of_skewCut (le_of_lt hkm) hskew j' (by show k ≤ j.val - 1; omega)
                  exact Fin.lt_def.mpr (lt_of_lt_of_le hpj hpi)
            · push Not at horder
              rcases horder with ⟨i, j, hik, hip, hjp, hij⟩
              have hne_ij : i ≠ j := fun h ↦ by omega
              have hv1 : π i < π j := lt_of_le_of_ne hij (π.injective.ne hne_ij)
              let z : Fin (m + 1) := ⟨0, by omega⟩
              let z' : Fin m := ⟨0, by omega⟩
              have hsucc_z : p.succAbove z' = z := by
                ext; rw [Fin.succAbove_of_castSucc_lt p z' (by show 0 < p.val; omega)]; rfl
              have hpz : m - k ≤ (π z).val := by
                rw [show (π z).val = (deleteMax π z').val by rw [deleteMax_val, hsucc_z]]
                exact hskew z' hk0
              have hpz_lt_m : (π z).val < m := by
                rw [show (π z).val = (deleteMax π z').val by rw [deleteMax_val, hsucc_z]]
                exact (deleteMax π z').isLt
              let j' : Fin m := ⟨j.val - 1, by omega⟩
              have hj_le : p ≤ j'.castSucc := by show p.val ≤ j.val - 1; omega
              have hsucc_j : p.succAbove j' = j := by
                ext; rw [Fin.succAbove_of_le_castSucc p j' hj_le]
                show j.val - 1 + 1 = j.val; omega
              have hpj : (π j).val < m - k := by
                rw [show (π j).val = (deleteMax π j').val by rw [deleteMax_val, hsucc_j]]
                exact lt_of_skewCut (le_of_lt hkm) hskew j' (by show k ≤ j.val - 1; omega)
              have hc := containsPattern_3142_of_indices
                (show z < i by show 0 < i.val; omega) (show i < p from hip) (show p < j from hjp)
                hv1 (Fin.lt_def.mpr (lt_of_lt_of_le hpj hpz))
                (Fin.lt_def.mpr (by rw [hp_val]; exact hpz_lt_m))
              exact (hsep.2 hc).elim

/-- Split a permutation with a direct cut `a` into `α ⊕ β`. -/
public lemma decompose_directCut {a b : ℕ} {π : Perm (Fin (a + b))}
    (hdir : ∀ i : Fin (a + b), i.val < a → (π i).val < a) :
    ∃ (α : Perm (Fin a)) (β : Perm (Fin b)), π = directSumPerm α β := by
  have hge : ∀ i : Fin (a + b), a ≤ i.val → a ≤ (π i).val :=
    ge_of_directCut (Nat.le_add_right a b) hdir
  have hinv_lt : ∀ i : Fin (a + b), i.val < a → (π.symm i).val < a := by
    intro i hi
    by_contra h
    have := hge (π.symm i) (not_lt.mp h)
    simp only [Equiv.apply_symm_apply] at this
    omega
  have hinv_ge : ∀ i : Fin (a + b), a ≤ i.val → a ≤ (π.symm i).val := by
    intro i hi
    by_contra h
    have := hdir (π.symm i) (not_le.mp h)
    simp only [Equiv.apply_symm_apply] at this
    omega
  let α : Perm (Fin a) :=
    { toFun := fun i ↦ ⟨(π (Fin.castAdd b i)).val, hdir _ i.isLt⟩
      invFun := fun i ↦ ⟨(π.symm (Fin.castAdd b i)).val, hinv_lt _ i.isLt⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun i ↦ by ext; simp }
  let β : Perm (Fin b) :=
    { toFun := fun j ↦ ⟨(π (Fin.natAdd a j)).val - a, by
        have := hge (Fin.natAdd a j) (Nat.le_add_right a j.val); omega⟩
      invFun := fun j ↦ ⟨(π.symm (Fin.natAdd a j)).val - a, by
        have := hinv_ge (Fin.natAdd a j) (Nat.le_add_right a j.val); omega⟩
      left_inv := fun j ↦ by
        ext
        have h1 := hge (Fin.natAdd a j) (Nat.le_add_right a j.val)
        have h2 : Fin.natAdd a (⟨(π (Fin.natAdd a j)).val - a, by omega⟩ : Fin b) =
            π (Fin.natAdd a j) := by ext; simp; omega
        change (π.symm (Fin.natAdd a ⟨(π (Fin.natAdd a j)).val - a, _⟩)).val - a = j.val
        rw [h2]; simp
      right_inv := fun j ↦ by
        ext
        have h1 := hinv_ge (Fin.natAdd a j) (Nat.le_add_right a j.val)
        have h2 : Fin.natAdd a (⟨(π.symm (Fin.natAdd a j)).val - a, by omega⟩ : Fin b) =
            π.symm (Fin.natAdd a j) := by ext; simp; omega
        change (π (Fin.natAdd a ⟨(π.symm (Fin.natAdd a j)).val - a, _⟩)).val - a = j.val
        rw [h2]; simp }
  refine ⟨α, β, ?_⟩
  apply Equiv.ext
  intro x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · ext; simp [α]
  · ext
    have := hge (Fin.natAdd a j) (Nat.le_add_right a j.val)
    rw [directSumPerm_natAdd]
    change (π (Fin.natAdd a j)).val = a + ((π (Fin.natAdd a j)).val - a)
    omega

/-- Split a permutation with a skew cut `a` into `α ⊖ β`. -/
private lemma decompose_skewCut {a b : ℕ} {π : Perm (Fin (a + b))}
    (hskew : ∀ i : Fin (a + b), i.val < a → b ≤ (π i).val) :
    ∃ (α : Perm (Fin a)) (β : Perm (Fin b)), π = skewSumPerm α β := by
  have hlt : ∀ i : Fin (a + b), a ≤ i.val → (π i).val < b := by
    have h := lt_of_skewCut (π := π) (Nat.le_add_right a b) (fun t ht ↦ by
      have := hskew t ht; omega)
    intro i hi
    have := h i hi
    omega
  have hinv_ge : ∀ i : Fin (a + b), b ≤ i.val → (π.symm i).val < a := by
    intro i hi
    by_contra h
    have := hlt (π.symm i) (not_lt.mp h)
    simp only [Equiv.apply_symm_apply] at this
    omega
  have hinv_lt : ∀ i : Fin (a + b), i.val < b → a ≤ (π.symm i).val := by
    intro i hi
    by_contra h
    have := hskew (π.symm i) (not_le.mp h)
    simp only [Equiv.apply_symm_apply] at this
    omega
  let α : Perm (Fin a) :=
    { toFun := fun i ↦ ⟨(π (Fin.castAdd b i)).val - b, by
        have := hskew (Fin.castAdd b i) i.isLt; omega⟩
      invFun := fun i ↦ ⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i))).val,
        hinv_ge _ (by simp)⟩
      left_inv := fun i ↦ by
        ext
        have h1 := hskew (Fin.castAdd b i) i.isLt
        have h2 : finCongr (Nat.add_comm b a)
            (Fin.natAdd b (⟨(π (Fin.castAdd b i)).val - b, by omega⟩ : Fin a)) =
            π (Fin.castAdd b i) := by ext; simp; omega
        change (π.symm (finCongr (Nat.add_comm b a)
          (Fin.natAdd b ⟨(π (Fin.castAdd b i)).val - b, _⟩))).val = i.val
        rw [h2]; simp
      right_inv := fun i ↦ by
        ext
        have h1 := hinv_ge (finCongr (Nat.add_comm b a) (Fin.natAdd b i)) (by simp)
        have h2 : Fin.castAdd b (⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i))).val,
            h1⟩ : Fin a) = π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i)) := by ext; rfl
        change (π (Fin.castAdd b ⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.natAdd b i))).val,
          _⟩)).val - b = i.val
        rw [h2]; simp }
  let β : Perm (Fin b) :=
    { toFun := fun j ↦ ⟨(π (Fin.natAdd a j)).val, hlt _ (Nat.le_add_right a j.val)⟩
      invFun := fun j ↦ ⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j))).val - a, by
        have := hinv_lt (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) (by simp); omega⟩
      left_inv := fun j ↦ by
        ext
        have h1 := hlt (Fin.natAdd a j) (Nat.le_add_right a j.val)
        have h2 : finCongr (Nat.add_comm b a)
            (Fin.castAdd a (⟨(π (Fin.natAdd a j)).val, h1⟩ : Fin b)) =
            π (Fin.natAdd a j) := by ext; rfl
        change (π.symm (finCongr (Nat.add_comm b a)
          (Fin.castAdd a ⟨(π (Fin.natAdd a j)).val, _⟩))).val - a = j.val
        rw [h2]; simp
      right_inv := fun j ↦ by
        ext
        have h1 := hinv_lt (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) (by simp)
        have h2 : Fin.natAdd a
            (⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j))).val - a, by omega⟩ : Fin b) =
            π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j)) := by
          ext; change a + ((π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j))).val - a) = _; omega
        change (π (Fin.natAdd a ⟨(π.symm (finCongr (Nat.add_comm b a) (Fin.castAdd a j))).val - a,
          _⟩)).val = j.val
        rw [h2]; simp }
  refine ⟨α, β, ?_⟩
  apply Equiv.ext
  intro x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · ext
    have := hskew (Fin.castAdd b i) i.isLt
    rw [skewSumPerm_castAdd]
    change (π (Fin.castAdd b i)).val = b + ((π (Fin.castAdd b i)).val - b)
    omega
  · ext; simp [β]

private lemma isSeparable_of_directSum_left {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (h : IsSeparable (directSumPerm α β)) : IsSeparable α := by
  have hlift : ∀ {k : ℕ} (τ : Perm (Fin k)),
      ContainsPattern α τ → ContainsPattern (directSumPerm α β) τ := by
    intro k τ ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.castAddOrderEmb b), ?_⟩
    intro x y
    rw [← hφ x y]
    change directSumPerm α β (Fin.castAdd b (φ x)) < directSumPerm α β (Fin.castAdd b (φ y)) ↔ _
    rw [directSumPerm_castAdd, directSumPerm_castAdd]
    rfl
  exact ⟨fun hc ↦ h.1 (hlift pattern2413 hc), fun hc ↦ h.2 (hlift pattern3142 hc)⟩

private lemma isSeparable_of_directSum_right {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (h : IsSeparable (directSumPerm α β)) : IsSeparable β := by
  have hlift : ∀ {k : ℕ} (τ : Perm (Fin k)),
      ContainsPattern β τ → ContainsPattern (directSumPerm α β) τ := by
    intro k τ ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.natAddOrderEmb a), ?_⟩
    intro x y
    rw [← hφ x y]
    change directSumPerm α β (Fin.natAdd a (φ x)) < directSumPerm α β (Fin.natAdd a (φ y)) ↔ _
    rw [directSumPerm_natAdd, directSumPerm_natAdd]
    exact Fin.natAdd_lt_natAdd_iff a
  exact ⟨fun hc ↦ h.1 (hlift pattern2413 hc), fun hc ↦ h.2 (hlift pattern3142 hc)⟩

private lemma isSeparable_of_skewSum_left {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (h : IsSeparable (skewSumPerm α β)) : IsSeparable α := by
  have hlift : ∀ {k : ℕ} (τ : Perm (Fin k)),
      ContainsPattern α τ → ContainsPattern (skewSumPerm α β) τ := by
    intro k τ ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.castAddOrderEmb b), ?_⟩
    intro x y
    rw [← hφ x y]
    change skewSumPerm α β (Fin.castAdd b (φ x)) < skewSumPerm α β (Fin.castAdd b (φ y)) ↔ _
    rw [skewSumPerm_castAdd, skewSumPerm_castAdd]
    change b + (α (φ x)).val < b + (α (φ y)).val ↔ (α (φ x)).val < (α (φ y)).val
    omega
  exact ⟨fun hc ↦ h.1 (hlift pattern2413 hc), fun hc ↦ h.2 (hlift pattern3142 hc)⟩

private lemma isSeparable_of_skewSum_right {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (h : IsSeparable (skewSumPerm α β)) : IsSeparable β := by
  have hlift : ∀ {k : ℕ} (τ : Perm (Fin k)),
      ContainsPattern β τ → ContainsPattern (skewSumPerm α β) τ := by
    intro k τ ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.natAddOrderEmb a), ?_⟩
    intro x y
    rw [← hφ x y]
    change skewSumPerm α β (Fin.natAdd a (φ x)) < skewSumPerm α β (Fin.natAdd a (φ y)) ↔ _
    rw [skewSumPerm_natAdd, skewSumPerm_natAdd]
    rfl
  exact ⟨fun hc ↦ h.1 (hlift pattern2413 hc), fun hc ↦ h.2 (hlift pattern3142 hc)⟩

private lemma isSeparable_castPerm {m n : ℕ} (heq : m = n) {π : Perm (Fin m)}
    (h : IsSeparable π) : IsSeparable (castPerm heq π) := by
  subst heq
  simpa using h

/-- **Bose–Buss–Lubiw theorem**: every nonempty separable permutation arises from a
separating tree built via direct and skew sums. -/
public theorem exists_separatingTree {π : Perm (Fin n)} (hn : 0 < n) (h : IsSeparable π) :
    ∃ t : SeparatingTree n, t.toPerm = π := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨.leaf, Subsingleton.elim _ _⟩
    · have hn2 : 2 ≤ n := by omega
      rcases exists_directOrSkew_of_separable π hn2 h with
        ⟨k, hk0, hkn, hdir⟩ | ⟨k, hk0, hkn, hskew⟩
      · have hsum : k + (n - k) = n := Nat.add_sub_of_le (le_of_lt hkn)
        let π' : Perm (Fin (k + (n - k))) := castPerm hsum.symm π
        have hsep' : IsSeparable π' := isSeparable_castPerm hsum.symm h
        have hdir' : ∀ i : Fin (k + (n - k)), i.val < k → (π' i).val < k := fun i hi ↦ by
          simpa [π', castPerm_apply] using hdir (finCongr hsum i) hi
        rcases decompose_directCut hdir' with ⟨α, β, hπ'⟩
        have hα : IsSeparable α := isSeparable_of_directSum_left (hπ' ▸ hsep')
        have hβ : IsSeparable β := isSeparable_of_directSum_right (hπ' ▸ hsep')
        rcases ih k hkn hk0 hα with ⟨t₁, ht₁⟩
        rcases ih (n - k) (by omega) (by omega) hβ with ⟨t₂, ht₂⟩
        refine ⟨(SeparatingTree.directSum t₁ t₂).cast hsum, ?_⟩
        rw [SeparatingTree.toPerm_cast]
        ext x
        simp only [SeparatingTree.toPerm, ht₁, ht₂, ← hπ', π', castPerm_apply]
        have hx : finCongr hsum (finCongr hsum.symm x) = x := by ext; simp
        rw [hx]
      · have hsum : k + (n - k) = n := Nat.add_sub_of_le (le_of_lt hkn)
        let π' : Perm (Fin (k + (n - k))) := castPerm hsum.symm π
        have hsep' : IsSeparable π' := isSeparable_castPerm hsum.symm h
        have hskew' : ∀ i : Fin (k + (n - k)), i.val < k → n - k ≤ (π' i).val := fun i hi ↦ by
          simpa [π', castPerm_apply] using hskew (finCongr hsum i) hi
        rcases decompose_skewCut hskew' with ⟨α, β, hπ'⟩
        have hα : IsSeparable α := isSeparable_of_skewSum_left (hπ' ▸ hsep')
        have hβ : IsSeparable β := isSeparable_of_skewSum_right (hπ' ▸ hsep')
        rcases ih k hkn hk0 hα with ⟨t₁, ht₁⟩
        rcases ih (n - k) (by omega) (by omega) hβ with ⟨t₂, ht₂⟩
        refine ⟨(SeparatingTree.skewSum t₁ t₂).cast hsum, ?_⟩
        rw [SeparatingTree.toPerm_cast]
        ext x
        simp only [SeparatingTree.toPerm, ht₁, ht₂, ← hπ', π', castPerm_apply]
        have hx : finCongr hsum (finCongr hsum.symm x) = x := by ext; simp
        rw [hx]

end WeakBruhat
