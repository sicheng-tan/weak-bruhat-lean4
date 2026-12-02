/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import WeakBruhat.TypeB.Basic

/-!
# Problem 26(d): Type-`B` Separating Trees and Multiplicative Decomposition

This file solves the Type-`B_n` generalization of Fan Wei's multiplicative decomposition theorem
(Problem **26(d)** in F. Wei, *EJC* 33 (2012)):

* `directSumB : PermB a → Perm (Fin b) → PermB (a + b)` and
  `skewSumB : PermB a → Perm (Fin b) → PermB (a + b)` — the two Type-`B` block-sum constructors
  whose iteration from `B_0` with Type-`A` separable blocks `v ∈ S_b` generates all centrally
  symmetric separable signed permutations (`r_n = 2, 6, 22, 90, 394, …`, Large Schröder numbers).
* `crossPolyB a b` — the Type-`B` signed cross-inversion polynomial satisfying the Type-`B`
  Pascal recurrence
  `crossPolyB (a + 1) (b + 1) = X^(b+1) * crossPolyB a (b+1) + (1 + X^(2(a+1)+(b+1))) * crossPolyB (a+1) b`
  and exact factorization
  `crossPolyB a b * poincareB a * qFact b = poincareB (a + b)`.
* Exact rank generating function product laws:
  * `rankGenLowerB_directSumB`: `F(Λ_{u ⊕_B v}, q) = F(Λ_u, q) * F(Λ_v, q)`
  * `rankGenLowerB_skewSumB`: `F(Λ_{u ⊖_B v}, q) = F(Λ_u, q) * F(Λ_v, q) * crossPolyB a b`
  * `rankGenLowerB_w0B`: `F(Λ_{w₀^B}, q) = W_{B_n}(q) = ∏_{i=1}^n [2i]_q`.
* **Problem 26(d) Main Theorem (`rankGenB_mul_eq_poincareB_of_separatingTreeB`)**:
  for every Type-`B` separating tree `t : SeparatingTreeB n`, letting `w = t.toPermB`,
  $$F(\Lambda_w, q) \cdot F(V_w, q) = W_{B_n}(q) = \prod_{i=1}^n [2i]_q,$$
  hence `SplitsB w`, `DividesPoincareB w`, `IsCyclotomicProduct (rankGenLowerB w)`,
  `IsRankSymmetricB w`, and `IsCSSeparableB w` (`toCSPerm w` avoids `2413` and `3142`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Type-`B` direct sum `⊕_B` and skew sum `⊖_B` -/

/-- Type-`B` direct sum `u ⊕_B v ∈ B_{a+b}`: places `u ∈ B_a` on positions `0..a-1`
and positive shifted `v ∈ S_b` on positions `a..a+b-1`. -/
public def directSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) : PermB (a + b) where
  absPerm := directSumPerm u.absPerm v
  isNeg := Fin.addCases u.isNeg (fun _ ↦ false)

/-- Type-`B` skew sum `u ⊖_B v ∈ B_{a+b}`: places `u ∈ B_a` on positions `0..a-1`
and negated reversed shifted `v ∈ S_b` (`-(a + v(rev j))`) on positions `a..a+b-1`. -/
public def skewSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) : PermB (a + b) where
  absPerm := directSumPerm u.absPerm (v * reversePerm)
  isNeg := Fin.addCases u.isNeg (fun _ ↦ true)

@[simp] public lemma directSumB_absPerm {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    (directSumB u v).absPerm = directSumPerm u.absPerm v := rfl

@[simp] public lemma skewSumB_absPerm {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    (skewSumB u v).absPerm = directSumPerm u.absPerm (v * reversePerm) := rfl

@[simp] public lemma directSumB_isNeg_castAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b))
    (i : Fin a) : (directSumB u v).isNeg (Fin.castAdd b i) = u.isNeg i := by
  simp [directSumB]

@[simp] public lemma directSumB_isNeg_natAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b))
    (j : Fin b) : (directSumB u v).isNeg (Fin.natAdd a j) = false := by
  simp [directSumB]

@[simp] public lemma skewSumB_isNeg_castAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b))
    (i : Fin a) : (skewSumB u v).isNeg (Fin.castAdd b i) = u.isNeg i := by
  simp [skewSumB]

@[simp] public lemma skewSumB_isNeg_natAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b))
    (j : Fin b) : (skewSumB u v).isNeg (Fin.natAdd a j) = true := by
  simp [skewSumB]

public lemma entry_directSumB_castAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) (i : Fin a) :
    (directSumB u v).entry (Fin.castAdd b i) = u.entry i := by
  unfold PermB.entry
  simp [directSumB]

public lemma entry_directSumB_natAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) (j : Fin b) :
    (directSumB u v).entry (Fin.natAdd a j) = ((a + (v j).val + 1 : ℕ) : ℤ) := by
  unfold PermB.entry
  simp [directSumB]

public lemma entry_skewSumB_castAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) (i : Fin a) :
    (skewSumB u v).entry (Fin.castAdd b i) = u.entry i := by
  unfold PermB.entry
  simp [skewSumB]

public lemma entry_skewSumB_natAdd {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) (j : Fin b) :
    (skewSumB u v).entry (Fin.natAdd a j) = -((a + (v (Fin.rev j)).val + 1 : ℕ) : ℤ) := by
  unfold PermB.entry
  simp [skewSumB, Perm.mul_apply, reversePerm_apply]

public lemma directSumB_inv {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    (directSumB u v)⁻¹ = directSumB u⁻¹ v⁻¹ := by
  apply PermB.ext
  · apply Equiv.ext
    intro x
    induction x using Fin.addCases with
    | left i =>
      change (directSumPerm u.absPerm v).symm (Fin.castAdd b i) =
        directSumPerm u.absPerm⁻¹ v⁻¹ (Fin.castAdd b i)
      rw [directSumPerm_symm, directSumPerm_castAdd, directSumPerm_castAdd]; rfl
    | right j =>
      change (directSumPerm u.absPerm v).symm (Fin.natAdd a j) =
        directSumPerm u.absPerm⁻¹ v⁻¹ (Fin.natAdd a j)
      rw [directSumPerm_symm, directSumPerm_natAdd, directSumPerm_natAdd]; rfl
  · funext x
    induction x using Fin.addCases with
    | left i =>
      change (directSumB u v).isNeg ((directSumPerm u.absPerm v).symm (Fin.castAdd b i)) = _
      rw [directSumPerm_symm, directSumPerm_castAdd]
      simp
    | right j =>
      change (directSumB u v).isNeg ((directSumPerm u.absPerm v).symm (Fin.natAdd a j)) = _
      rw [directSumPerm_symm, directSumPerm_natAdd]
      simp

public lemma skewSumB_inv {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    (skewSumB u v)⁻¹ = skewSumB u⁻¹ (reversePerm * v⁻¹ * reversePerm) := by
  have hmul : reversePerm * v⁻¹ * reversePerm * reversePerm = reversePerm * v⁻¹ := by
    simp [mul_assoc]
  have hinv_r : (v * reversePerm)⁻¹ = reversePerm * v⁻¹ := by
    rw [mul_inv_rev, reversePerm_inv]
  apply PermB.ext
  · apply Equiv.ext
    intro x
    induction x using Fin.addCases with
    | left i =>
      change (directSumPerm u.absPerm (v * reversePerm)).symm (Fin.castAdd b i) = _
      rw [directSumPerm_symm, directSumPerm_castAdd]
      simp [skewSumB]
    | right j =>
      change (directSumPerm u.absPerm (v * reversePerm)).symm (Fin.natAdd a j) = _
      rw [directSumPerm_symm, directSumPerm_natAdd]
      simp only [skewSumB_absPerm, PermB.inv_absPerm, hmul, directSumPerm_natAdd]
      change Fin.natAdd a ((v * reversePerm : Perm (Fin b))⁻¹ j) =
        Fin.natAdd a ((reversePerm * v⁻¹ : Perm (Fin b)) j)
      rw [hinv_r]
  · funext x
    induction x using Fin.addCases with
    | left i =>
      change (skewSumB u v).isNeg ((directSumPerm u.absPerm (v * reversePerm)).symm (Fin.castAdd b i)) = _
      rw [directSumPerm_symm, directSumPerm_castAdd]
      simp
    | right j =>
      change (skewSumB u v).isNeg ((directSumPerm u.absPerm (v * reversePerm)).symm (Fin.natAdd a j)) = _
      rw [directSumPerm_symm, directSumPerm_natAdd]
      simp

public lemma w0B_mul_directSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    PermB.w0B * directSumB u v = skewSumB (PermB.w0B * u) (v * reversePerm) := by
  apply PermB.ext
  · simp [directSumB, skewSumB, mul_assoc]
  · funext x
    induction x using Fin.addCases with
    | left i => simp [PermB.mul_isNeg, directSumB, skewSumB]
    | right j => simp [PermB.mul_isNeg, directSumB, skewSumB]

public lemma w0B_mul_skewSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    PermB.w0B * skewSumB u v = directSumB (PermB.w0B * u) (v * reversePerm) := by
  apply PermB.ext
  · simp [directSumB, skewSumB]
  · funext x
    induction x using Fin.addCases with
    | left i => simp [PermB.mul_isNeg, directSumB, skewSumB]
    | right j => simp [PermB.mul_isNeg, directSumB, skewSumB]

/-! ## Rank generating function of `directSumB`: `F(Λ_{u ⊕_B v}) = F(Λ_u) * F(Λ_v)` -/

public lemma lengthB_directSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    lengthB (directSumB u v) = lengthB u + length v := by
  have hshort : (shortInvSetB (directSumB u v)).card = (shortInvSetB u).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.val, by
        have hlt : (directSumB u v)⁻¹.entry x < 0 := mem_shortInvSetB.mp ‹_›
        rw [directSumB_inv] at hlt
        by_contra hge
        have hx : x = Fin.natAdd a ⟨x.val - a, by omega⟩ := by ext; simp; omega
        rw [hx, entry_directSumB_natAdd] at hlt
        omega⟩) ?_ ?_ ?_
    · intro x hx
      have hlt := mem_shortInvSetB.mp hx
      rw [directSumB_inv] at hlt
      have hxlt : x.val < a := by
        by_contra hge
        have hx' : x = Fin.natAdd a ⟨x.val - a, by omega⟩ := by ext; simp; omega
        rw [hx', entry_directSumB_natAdd] at hlt
        omega
      have hx' : x = Fin.castAdd b ⟨x.val, hxlt⟩ := by ext; simp
      rw [hx', entry_directSumB_castAdd] at hlt
      exact mem_shortInvSetB.mpr hlt
    · intro x₁ _ x₂ _ heq
      exact Fin.ext (congrArg (fun z : Fin a ↦ z.val) heq)
    · intro i hi
      refine ⟨Fin.castAdd b i, ?_, by ext; simp⟩
      rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_castAdd]
      exact mem_shortInvSetB.mp hi
  have hsum : (sumInvSetB (directSumB u v)).card = (sumInvSetB u).card := by
    let f : Fin a × Fin a → Fin (a + b) × Fin (a + b) :=
      fun p ↦ (Fin.castAdd b p.1, Fin.castAdd b p.2)
    symm
    refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
    · intro ⟨i₁, i₂⟩ h
      rcases mem_sumInvSetB_mk.mp h with ⟨hlt, hs⟩
      rw [mem_sumInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_castAdd]
      exact ⟨by rw [Fin.lt_def]; simpa using hlt, hs⟩
    · intro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) heq))
        (Fin.ext (congrArg (fun p ↦ p.2.val) heq))
    · intro ⟨x, y⟩ hxy
      rcases mem_sumInvSetB_mk.mp hxy with ⟨hlt, hs⟩
      rw [directSumB_inv] at hs
      have hylt : y.val < a := by
        by_contra hge
        have hy : y = Fin.natAdd a ⟨y.val - a, by omega⟩ := by ext; simp; omega
        rw [hy, entry_directSumB_natAdd] at hs
        by_cases hx : x.val < a
        · have hx' : x = Fin.castAdd b ⟨x.val, hx⟩ := by ext; simp
          rw [hx', entry_directSumB_castAdd] at hs
          have hbound : -(a : ℤ) ≤ u⁻¹.entry ⟨x.val, hx⟩ := by
            unfold PermB.entry; split_ifs <;> omega
          omega
        · have hx' : x = Fin.natAdd a ⟨x.val - a, by omega⟩ := by ext; simp; omega
          rw [hx', entry_directSumB_natAdd] at hs
          omega
      have hxlt : x.val < a := lt_trans hlt hylt
      refine ⟨(⟨x.val, hxlt⟩, ⟨y.val, hylt⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      have hx' : x = Fin.castAdd b ⟨x.val, hxlt⟩ := by ext; simp
      have hy' : y = Fin.castAdd b ⟨y.val, hylt⟩ := by ext; simp
      rw [hx', hy', entry_directSumB_castAdd, entry_directSumB_castAdd] at hs
      exact mem_sumInvSetB_mk.mpr ⟨hlt, hs⟩
  have hdiff : (diffInvSetB (directSumB u v)).card = (diffInvSetB u).card + (invSet v).card := by
    let embL : Fin a × Fin a ↪ Fin (a + b) × Fin (a + b) :=
      ⟨fun p ↦ (Fin.castAdd b p.1, Fin.castAdd b p.2),
       fun _ _ h ↦ Prod.ext (Fin.ext (congrArg (fun q ↦ q.1.val) h))
         (Fin.ext (congrArg (fun q ↦ q.2.val) h))⟩
    let embR : Fin b × Fin b ↪ Fin (a + b) × Fin (a + b) :=
      ⟨fun p ↦ (Fin.natAdd a p.1, Fin.natAdd a p.2),
       fun _ _ h ↦ Prod.ext
         (Fin.ext (by have := congrArg (fun q ↦ q.1.val) h; simp at this; omega))
         (Fin.ext (by have := congrArg (fun q ↦ q.2.val) h; simp at this; omega))⟩
    have hsplit : diffInvSetB (directSumB u v) =
        (diffInvSetB u).map embL ∪ (invSet v).map embR := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_map, embL, embR]
      rw [mem_diffInvSetB_mk, directSumB_inv]
      induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left i' =>
          rw [entry_directSumB_castAdd, entry_directSumB_castAdd]
          constructor
          · rintro ⟨hlt, hgt⟩
            exact Or.inl ⟨(i, i'), mem_diffInvSetB_mk.mpr ⟨hlt, hgt⟩, rfl⟩
          · rintro (⟨⟨p1, p2⟩, hp, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
            · have hp1 : p1 = i := Fin.ext (congrArg (fun q ↦ q.1.val) h)
              have hp2 : p2 = i' := Fin.ext (congrArg (fun q ↦ q.2.val) h)
              subst hp1; subst hp2
              rcases mem_diffInvSetB_mk.mp hp with ⟨h1, h2⟩
              exact ⟨h1, h2⟩
            · have h1 : a + p1.val = i.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
              omega
        | right j' =>
          rw [entry_directSumB_castAdd, entry_directSumB_natAdd]
          constructor
          · rintro ⟨_, hgt⟩
            have hbound : u⁻¹.entry i ≤ (a : ℤ) := by
              unfold PermB.entry; split_ifs <;> omega
            omega
          · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
            · have h2 : p2.val = a + j'.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
              omega
            · have h1 : a + p1.val = i.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
              omega
      | right j =>
        induction y using Fin.addCases with
        | left i' =>
          constructor
          · rintro ⟨hlt, _⟩
            have : a + j.val < i'.val := hlt
            omega
          · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, _, h⟩)
            · have h1 : p1.val = a + j.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
              omega
            · have h2 : a + p2.val = i'.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
              omega
        | right j' =>
          rw [entry_directSumB_natAdd, entry_directSumB_natAdd]
          constructor
          · rintro ⟨hlt, hgt⟩
            have h1 : j < j' := by
              have : a + j.val < a + j'.val := hlt
              rw [Fin.lt_def]; omega
            have h2 : v.symm j' < v.symm j := by
              have : (v⁻¹ j').val < (v⁻¹ j).val := by omega
              exact this
            exact Or.inr ⟨(j, j'), mem_invSet_mk.mpr ⟨h1, h2⟩, rfl⟩
          · rintro (⟨⟨p1, p2⟩, _, h⟩ | ⟨⟨p1, p2⟩, hp, h⟩)
            · have h1 : p1.val = a + j.val :=
                congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
              omega
            · have hp1 : p1 = j := Fin.ext (by
                have h1 : a + p1.val = a + j.val :=
                  congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
                omega)
              have hp2 : p2 = j' := Fin.ext (by
                have h2 : a + p2.val = a + j'.val :=
                  congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.2.val) h
                omega)
              subst hp1; subst hp2
              rcases mem_invSet_mk.mp hp with ⟨h1, h2⟩
              have h2v : (v⁻¹ p2).val < (v⁻¹ p1).val := h2
              exact ⟨by rw [Fin.lt_def]; simp; exact h1, by omega⟩
    have hdisj : Disjoint ((diffInvSetB u).map embL) ((invSet v).map embR) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨⟨i, _⟩, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨⟨j, _⟩, _, h⟩
      have h1' : a + j.val = i.val := congrArg (fun q : Fin (a + b) × Fin (a + b) ↦ q.1.val) h
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [lengthB, hshort, hdiff, hsum, lengthB, length]
  omega

public lemma directSumB_weakLEB_directSumB {a b : ℕ} {u' u : PermB a} {v' v : Perm (Fin b)} :
    directSumB u' v' ≤ᴮ directSumB u v ↔ u' ≤ᴮ u ∧ v' ≤ᵂ v := by
  rw [weakLEB_iff_rootInvSetB, weakLEB_iff_rootInvSetB]
  constructor
  · rintro ⟨hs, hd, hsum⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have h1 : Fin.castAdd b i ∈ shortInvSetB (directSumB u' v') := by
        rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_castAdd]
        exact mem_shortInvSetB.mp hi
      have h2 := hs h1
      rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_castAdd] at h2
      exact mem_shortInvSetB.mpr h2
    · intro ⟨i₁, i₂⟩ hi
      have h1 : (Fin.castAdd b i₁, Fin.castAdd b i₂) ∈ diffInvSetB (directSumB u' v') := by
        rw [mem_diffInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_castAdd]
        rcases mem_diffInvSetB_mk.mp hi with ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      have h2 := hd h1
      rw [mem_diffInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_castAdd] at h2
      exact mem_diffInvSetB_mk.mpr ⟨h2.1, h2.2⟩
    · intro ⟨i₁, i₂⟩ hi
      have h1 : (Fin.castAdd b i₁, Fin.castAdd b i₂) ∈ sumInvSetB (directSumB u' v') := by
        rw [mem_sumInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_castAdd]
        rcases mem_sumInvSetB_mk.mp hi with ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      have h2 := hsum h1
      rw [mem_sumInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_castAdd] at h2
      exact mem_sumInvSetB_mk.mpr ⟨h2.1, h2.2⟩
    · intro ⟨j₁, j₂⟩ hj
      rcases mem_invSet_mk.mp hj with ⟨h1, h2⟩
      have h2v : (v'⁻¹ j₂).val < (v'⁻¹ j₁).val := h2
      have hm : (Fin.natAdd a j₁, Fin.natAdd a j₂) ∈ diffInvSetB (directSumB u' v') := by
        rw [mem_diffInvSetB_mk, directSumB_inv, entry_directSumB_natAdd, entry_directSumB_natAdd]
        exact ⟨by rw [Fin.lt_def]; simp; exact h1, by omega⟩
      have hm2 := hd hm
      rw [mem_diffInvSetB_mk, directSumB_inv, entry_directSumB_natAdd, entry_directSumB_natAdd] at hm2
      exact mem_invSet_mk.mpr ⟨h1, by rw [Fin.lt_def]; change (v⁻¹ j₂).val < (v⁻¹ j₁).val; omega⟩
  · rintro ⟨⟨hs, hd, hsum⟩, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      induction x using Fin.addCases with
      | left i =>
        rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_castAdd] at hx ⊢
        exact mem_shortInvSetB.mp (hs (mem_shortInvSetB.mpr hx))
      | right j =>
        rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_natAdd] at hx; omega
    · intro ⟨x, y⟩ hxy
      rw [mem_diffInvSetB_mk, directSumB_inv] at hxy ⊢
      induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left i' =>
          rw [entry_directSumB_castAdd, entry_directSumB_castAdd] at hxy ⊢
          have := mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr ⟨hxy.1, hxy.2⟩))
          exact ⟨this.1, this.2⟩
        | right j' =>
          rw [entry_directSumB_castAdd, entry_directSumB_natAdd] at hxy
          have hbound : u'⁻¹.entry i ≤ (a : ℤ) := by unfold PermB.entry; split_ifs <;> omega
          omega
      | right j =>
        induction y using Fin.addCases with
        | left i' =>
          have : a + j.val < i'.val := hxy.1; omega
        | right j' =>
          rw [entry_directSumB_natAdd, entry_directSumB_natAdd] at hxy ⊢
          have hj : j < j' := by have : a + j.val < a + j'.val := hxy.1; rw [Fin.lt_def]; omega
          have hinv : (j, j') ∈ invSet v' :=
            mem_invSet_mk.mpr ⟨hj, by change (v'⁻¹ j').val < (v'⁻¹ j).val; omega⟩
          have hinv2 := (mem_invSet_mk.mp (hv hinv)).2
          have hinv2v : (v⁻¹ j').val < (v⁻¹ j).val := hinv2
          exact ⟨hxy.1, by omega⟩
    · intro ⟨x, y⟩ hxy
      rw [mem_sumInvSetB_mk, directSumB_inv] at hxy ⊢
      induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left i' =>
          rw [entry_directSumB_castAdd, entry_directSumB_castAdd] at hxy ⊢
          have := mem_sumInvSetB_mk.mp (hsum (mem_sumInvSetB_mk.mpr ⟨hxy.1, hxy.2⟩))
          exact ⟨this.1, this.2⟩
        | right j' =>
          rw [entry_directSumB_castAdd, entry_directSumB_natAdd] at hxy
          have hbound : -(a : ℤ) ≤ u'⁻¹.entry i := by unfold PermB.entry; split_ifs <;> omega
          omega
      | right j =>
        induction y using Fin.addCases with
        | left i' =>
          have : a + j.val < i'.val := hxy.1; omega
        | right j' =>
          rw [entry_directSumB_natAdd, entry_directSumB_natAdd] at hxy; omega

/-- Every `x ≤ᴮ directSumB u v` splits uniquely as `directSumB u' v'` with `u' ≤ᴮ u` and `v' ≤ᵂ v`. -/
public lemma exists_directSumB_of_weakLEB_directSumB {a b : ℕ} {u : PermB a} {v : Perm (Fin b)}
    {x : PermB (a + b)} (hx : x ≤ᴮ directSumB u v) :
    ∃ u' : PermB a, ∃ v' : Perm (Fin b), u' ≤ᴮ u ∧ v' ≤ᵂ v ∧ x = directSumB u' v' := by
  rcases weakLEB_iff_rootInvSetB.mp hx with ⟨hs, hd, hsum⟩
  have hnat_pos : ∀ j : Fin b, 0 < x⁻¹.entry (Fin.natAdd a j) := by
    intro j
    by_contra hle
    have hne := x⁻¹.entry_ne_zero (Fin.natAdd a j)
    have hlt : x⁻¹.entry (Fin.natAdd a j) < 0 := by omega
    have hmem := hs (mem_shortInvSetB.mpr hlt)
    rw [mem_shortInvSetB, directSumB_inv, entry_directSumB_natAdd] at hmem
    omega
  have hcross_abs : ∀ (i : Fin a) (j : Fin b),
      (x⁻¹.absPerm (Fin.castAdd b i)).val < (x⁻¹.absPerm (Fin.natAdd a j)).val := by
    intro i j
    have hlt_idx : Fin.castAdd b i < Fin.natAdd a j := by rw [Fin.lt_def]; simp; omega
    have hnot_diff : ¬ (x⁻¹.entry (Fin.natAdd a j) < x⁻¹.entry (Fin.castAdd b i)) := by
      intro hlt
      have hm := hd (mem_diffInvSetB_mk.mpr ⟨hlt_idx, hlt⟩)
      rw [mem_diffInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_natAdd] at hm
      have hbound : u⁻¹.entry i ≤ (a : ℤ) := by unfold PermB.entry; split_ifs <;> omega
      omega
    have hnot_sum : ¬ (x⁻¹.entry (Fin.castAdd b i) + x⁻¹.entry (Fin.natAdd a j) < 0) := by
      intro hlt
      have hm := hsum (mem_sumInvSetB_mk.mpr ⟨hlt_idx, hlt⟩)
      rw [mem_sumInvSetB_mk, directSumB_inv, entry_directSumB_castAdd, entry_directSumB_natAdd] at hm
      have hbound : -(a : ℤ) ≤ u⁻¹.entry i := by unfold PermB.entry; split_ifs <;> omega
      omega
    have hjpos := hnat_pos j
    have hne : x⁻¹.absPerm (Fin.castAdd b i) ≠ x⁻¹.absPerm (Fin.natAdd a j) := by
      intro h; have := x⁻¹.absPerm.injective h
      have := congrArg Fin.val this; simp at this; omega
    have hj_eq : x⁻¹.entry (Fin.natAdd a j) = ((x⁻¹.absPerm (Fin.natAdd a j)).val + 1 : ℤ) := by
      have hf : x⁻¹.isNeg (Fin.natAdd a j) = false := (PermB.entry_pos_iff _ _).mp hjpos
      simp [PermB.entry, hf]
    have hi_abs := x⁻¹.entry_natAbs (Fin.castAdd b i)
    have hi_le : (x⁻¹.absPerm (Fin.castAdd b i)).val + 1 ≤ (x⁻¹.absPerm (Fin.natAdd a j)).val + 1 := by
      unfold PermB.entry at hnot_diff hnot_sum
      split_ifs at hnot_diff hnot_sum <;> omega
    have hne_val : (x⁻¹.absPerm (Fin.castAdd b i)).val ≠ (x⁻¹.absPerm (Fin.natAdd a j)).val :=
      fun h ↦ hne (Fin.ext h)
    omega
  -- Hence `x⁻¹.absPerm` maps `castAdd` into `< a` and `natAdd` into `≥ a`
  have hcast_lt : ∀ i : Fin a, (x⁻¹.absPerm (Fin.castAdd b i)).val < a := by
    intro i
    by_contra hge
    -- Count elements of `Fin (a + b)` strictly larger than `x⁻¹.absPerm (castAdd b i)`: at most `b - 1`
    let m := (x⁻¹.absPerm (Fin.castAdd b i)).val
    let S : Finset (Fin (a + b)) := Finset.univ.image fun j : Fin b ↦ x⁻¹.absPerm (Fin.natAdd a j)
    let T : Finset (Fin (a + b)) := Finset.univ.filter fun k ↦ m < k.val
    have hST : S ⊆ T := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross_abs i j⟩
    have hScard : S.card = b := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have := x⁻¹.absPerm.injective h
        exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have hTcard : T.card ≤ b - 1 := by
      have hsub : T.image Fin.val ⊆ Finset.Ico (m + 1) (a + b) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        have hkm := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
      have hc1 : T.card = (T.image Fin.val).card :=
        (Finset.card_image_of_injective T Fin.val_injective).symm
      have hc2 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc2
      omega
    have hle := Finset.card_le_card hST
    have hbpos : 0 < b := by omega
    omega
  have hnat_ge : ∀ j : Fin b, a ≤ (x⁻¹.absPerm (Fin.natAdd a j)).val := by
    intro j
    by_contra hlt
    let y : Fin (a + b) := x⁻¹.absPerm (Fin.natAdd a j)
    -- `x⁻¹.absPerm` maps `castAdd` injectively into `{k : Fin (a+b) | k.val < a}`, which has size `a`,
    -- so `y` must be in its image, contradicting injectivity of `x⁻¹.absPerm`!
    let S : Finset (Fin (a + b)) := Finset.univ.image fun i : Fin a ↦ x⁻¹.absPerm (Fin.castAdd b i)
    let T : Finset (Fin (a + b)) := Finset.univ.filter fun k ↦ k.val < a
    have hST : S ⊆ T := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast_lt i⟩
    have hScard : S.card = a := by
      rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ by
        have h' := x⁻¹.absPerm.injective h
        exact Fin.ext (by have := congrArg Fin.val h'; simpa using this)),
        Finset.card_univ, Fintype.card_fin]
    have hTcard : T.card = a := by
      rw [← Finset.card_image_of_injective T Fin.val_injective]
      have himg : T.image Fin.val = Finset.range a := by
        ext t
        simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨k, hk, hkt⟩ ↦ hkt ▸ hk, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
      rw [himg, Finset.card_range]
    have hSeqT : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← hSeqT] at hyT
    rcases Finset.mem_image.mp hyT with ⟨i, _, hi⟩
    have := x⁻¹.absPerm.injective hi
    have := congrArg Fin.val this; simp at this; omega
  -- Construct `u'⁻¹` and `v'⁻¹`
  have hfA_bij : Function.Bijective (fun i : Fin a ↦ (⟨(x⁻¹.absPerm (Fin.castAdd b i)).val, hcast_lt i⟩ : Fin a)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h ↦ ?_, rfl⟩
    have hv : (x⁻¹.absPerm (Fin.castAdd b i₁)).val = (x⁻¹.absPerm (Fin.castAdd b i₂)).val :=
      congrArg (fun z : Fin a ↦ z.val) h
    have h' := x⁻¹.absPerm.injective (Fin.ext hv)
    exact Fin.ext (by have := congrArg (fun z : Fin (a + b) ↦ z.val) h'; simpa using this)
  have hfB_bij : Function.Bijective (fun j : Fin b ↦ (⟨(x⁻¹.absPerm (Fin.natAdd a j)).val - a, by
      have hlt := (x⁻¹.absPerm (Fin.natAdd a j)).isLt
      have hge := hnat_ge j
      omega⟩ : Fin b)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
    have hv : (x⁻¹.absPerm (Fin.natAdd a j₁)).val - a = (x⁻¹.absPerm (Fin.natAdd a j₂)).val - a :=
      congrArg (fun z : Fin b ↦ z.val) h
    have h1 := hnat_ge j₁
    have h2 := hnat_ge j₂
    have heq_abs : x⁻¹.absPerm (Fin.natAdd a j₁) = x⁻¹.absPerm (Fin.natAdd a j₂) :=
      Fin.ext (by omega)
    have h' := x⁻¹.absPerm.injective heq_abs
    exact Fin.ext (by
      have := congrArg (fun z : Fin (a + b) ↦ z.val) h'
      simp only [Fin.val_natAdd] at this; omega)
  let uInv : PermB a := ⟨Equiv.ofBijective _ hfA_bij, fun i ↦ x⁻¹.isNeg (Fin.castAdd b i)⟩
  let vInv : Perm (Fin b) := Equiv.ofBijective _ hfB_bij
  have hxinv : x⁻¹ = directSumB uInv vInv := by
    apply PermB.ext
    · apply Equiv.ext
      intro k
      induction k using Fin.addCases with
      | left i =>
        apply Fin.ext
        simp [directSumB, uInv]
      | right j =>
        apply Fin.ext
        have hge := hnat_ge j
        simp only [directSumB_absPerm, directSumPerm_natAdd, Fin.val_natAdd, vInv,
          Equiv.ofBijective_apply]
        change (x⁻¹.absPerm (Fin.natAdd a j)).val = a + ((x⁻¹.absPerm (Fin.natAdd a j)).val - a)
        omega
    · funext k
      induction k using Fin.addCases with
      | left i => simp [directSumB, uInv]
      | right j =>
        simp only [directSumB_isNeg_natAdd]
        exact (PermB.entry_pos_iff _ _).mp (hnat_pos j)
  have hx_eq : x = directSumB uInv⁻¹ vInv⁻¹ := by
    rw [← inv_inv x, hxinv, directSumB_inv]
  have hle := directSumB_weakLEB_directSumB.mp (hx_eq ▸ hx)
  exact ⟨uInv⁻¹, vInv⁻¹, hle.1, hle.2, hx_eq⟩

/-- **Type-`B` direct-sum product formula**:
`F(Λ_{u ⊕_B v}, q) = F(Λ_u, q) * F(Λ_v, q)`. -/
public theorem rankGenLowerB_directSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    rankGenLowerB (directSumB u v) = rankGenLowerB u * rankGenLower v := by
  rw [rankGenLowerB, rankGenLowerB, rankGenLower, Finset.sum_mul_sum,
    ← Finset.sum_product' (s := lowerIntervalB u) (t := lowerInterval v)]
  symm
  refine Finset.sum_bij (fun p _ ↦ directSumB p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨u', v'⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hu', hv'⟩
    rw [mem_lowerIntervalB, directSumB_weakLEB_directSumB]
    exact ⟨mem_lowerIntervalB.mp hu', mem_lowerInterval.mp hv'⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    have habs := congrArg PermB.absPerm heq
    have hneg := congrArg PermB.isNeg heq
    refine Prod.ext (PermB.ext ?_ ?_) ?_
    · apply Equiv.ext; intro i
      have := congrArg (fun f : Perm (Fin (a + b)) ↦ (f (Fin.castAdd b i)).val) habs
      simpa [directSumB] using Fin.ext this
    · funext i
      have := congrFun hneg (Fin.castAdd b i)
      simpa [directSumB] using this
    · apply Equiv.ext; intro j
      have := congrArg (fun f : Perm (Fin (a + b)) ↦ (f (Fin.natAdd a j)).val) habs
      simp [directSumB] at this
      exact Fin.ext this
  · intro x hx
    rcases exists_directSumB_of_weakLEB_directSumB (mem_lowerIntervalB.mp hx) with
      ⟨u', v', hu', hv', rfl⟩
    exact ⟨(u', v'), Finset.mem_product.mpr ⟨mem_lowerIntervalB.mpr hu', mem_lowerInterval.mpr hv'⟩,
      rfl⟩
  · intro ⟨u', v'⟩ _
    rw [lengthB_directSumB, pow_add]

/-! ## Signed cross-inversion polynomial `crossPolyB` and Type-`B` Pascal recurrence -/

/-- Set of signed `b`-subsets `(A, N)` of `Fin (a + b)` (`A.card = b`, `N ⊆ A`). -/
public def crossSetB (a b : ℕ) : Finset (Finset (Fin (a + b)) × Finset (Fin (a + b))) :=
  ((Finset.univ : Finset (Fin (a + b))).powersetCard b).biUnion fun A ↦
    A.powerset.image fun N ↦ (A, N)

public lemma mem_crossSetB {a b : ℕ} {p : Finset (Fin (a + b)) × Finset (Fin (a + b))} :
    p ∈ crossSetB a b ↔ p.1.card = b ∧ p.2 ⊆ p.1 := by
  simp only [crossSetB, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨A, hA, N, hN, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨hA, hN⟩
  · rintro ⟨hA, hN⟩
    exact ⟨p.1, hA, p.2, hN, rfl⟩

/-- Signed cross-inversion weight of `(A, N)` (`A ⊆ Fin m`, `N ⊆ A`). -/
public def crossWeightB {m : ℕ} (A N : Finset (Fin m)) : ℕ :=
  N.card +
  ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card +
  ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card +
  2 * ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card

/-- Type-`B` signed cross-inversion generating polynomial `crossPolyB a b`. -/
public noncomputable def crossPolyB (a b : ℕ) : Polynomial ℤ :=
  ∑ p ∈ crossSetB a b, Polynomial.X ^ crossWeightB p.1 p.2

public lemma crossPolyB_zero_right (a : ℕ) : crossPolyB a 0 = 1 := by
  have h : crossSetB a 0 = {(∅, ∅)} := by
    ext ⟨A, N⟩
    rw [mem_crossSetB, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hA, hN⟩
      have hAe : A = ∅ := Finset.card_eq_zero.mp hA
      subst hAe
      exact ⟨rfl, Finset.subset_empty.mp hN⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Finset.card_empty, Finset.Subset.rfl⟩
  simp [crossPolyB, h, crossWeightB]

public lemma qInt_add (r s : ℕ) : qInt (r + s) = qInt r + Polynomial.X ^ r * qInt s := by
  rw [qInt, qInt, qInt, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]

public lemma qInt_two_mul (k : ℕ) : qInt (2 * k) = qInt k * (1 + Polynomial.X ^ k) := by
  have h2 : 2 * k = k + k := by omega
  rw [h2, qInt_add]
  ring

public lemma crossPolyB_zero_left (b : ℕ) :
    crossPolyB 0 b * qFact b = poincareB b := by
  induction b with
  | zero => simp [crossPolyB_zero_right, qFact, poincareB]
  | succ m ih =>
    have hset : crossSetB 0 (m + 1) =
        (Finset.univ : Finset (Fin (0 + (m + 1)))).powerset.image fun N ↦ (Finset.univ, N) := by
      ext ⟨A, N⟩
      rw [mem_crossSetB, Finset.mem_image]
      constructor
      · rintro ⟨hA, _⟩
        have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
        exact ⟨N, Finset.mem_powerset.mpr (Finset.subset_univ _), by rw [hAu]⟩
      · rintro ⟨N', _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨by simp, Finset.subset_univ _⟩
    have hweight : ∀ N : Finset (Fin (0 + (m + 1))),
        crossWeightB (Finset.univ : Finset (Fin (0 + (m + 1)))) N = ∑ i ∈ N, (i.val + 1) := by
      intro N
      have hcompl : (Finset.univ : Finset (Fin (0 + (m + 1))))ᶜ = ∅ := Finset.compl_univ
      unfold crossWeightB
      rw [hcompl, Finset.product_empty, Finset.filter_empty, Finset.card_empty]
      have hpair : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (0 + (m + 1)) × Fin (0 + (m + 1)) ↦
          p.1 < p.2 ∧ p.2 ∈ N).card = ∑ i ∈ N, i.val := by
        let f : Fin (0 + (m + 1)) → Finset (Fin (0 + (m + 1)) × Fin (0 + (m + 1))) :=
          fun j ↦ (Finset.univ.filter fun i ↦ i < j).image fun i ↦ (i, j)
        have hbi : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (0 + (m + 1)) × Fin (0 + (m + 1)) ↦
            p.1 < p.2 ∧ p.2 ∈ N) = N.biUnion f := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_image, f]
          constructor
          · rintro ⟨hlt, hj⟩
            exact ⟨j, hj, i, hlt, rfl⟩
          · rintro ⟨j', hj', i', hi', hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨hi', hj'⟩
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)]
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_ |>.trans (Finset.card_range j.val)
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ h; exact Fin.ext h
          · intro t ht
            exact ⟨⟨t, lt_trans (Finset.mem_range.mp ht) j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
        · intro j₁ _ j₂ _ hne
          change Disjoint (f j₁) (f j₂)
          rw [Finset.disjoint_left]
          intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).2.symm
      rw [hpair, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hprod : crossPolyB 0 (m + 1) =
        ∏ i : Fin (0 + (m + 1)), (1 + Polynomial.X ^ (i.val + 1)) := by
      rw [crossPolyB, hset, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      have h1 : (∑ N ∈ (Finset.univ : Finset (Fin (0 + (m + 1)))).powerset,
          (Polynomial.X : Polynomial ℤ) ^ crossWeightB Finset.univ N) =
          ∑ N ∈ (Finset.univ : Finset (Fin (0 + (m + 1)))).powerset,
            ∏ i ∈ N, (Polynomial.X : Polynomial ℤ) ^ (i.val + 1) := by
        apply Finset.sum_congr rfl
        intro N _
        rw [hweight N, Finset.prod_pow_eq_pow_sum]
      rw [h1, ← Finset.prod_one_add]
    have hprod_split : (∏ i : Fin (0 + (m + 1)), (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1))) =
        (∏ i : Fin (0 + m), (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1))) *
          (1 + (Polynomial.X : Polynomial ℤ) ^ (m + 1)) := by
      have hL : (∏ i : Fin (0 + (m + 1)), (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1))) =
          ∏ i : Fin (m + 1), (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1)) :=
        Fintype.prod_equiv (finCongr (Nat.zero_add (m + 1))) _ _ (fun _ ↦ rfl)
      have hR : (∏ i : Fin (0 + m), (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1))) =
          ∏ i : Fin m, (1 + (Polynomial.X : Polynomial ℤ) ^ (i.val + 1)) :=
        Fintype.prod_equiv (finCongr (Nat.zero_add m)) _ _ (fun _ ↦ rfl)
      rw [hL, hR, Fin.prod_univ_castSucc]
      simp
    -- Similarly express `crossPolyB 0 m`
    have hbase : ∀ k : ℕ, crossPolyB 0 k = ∏ i : Fin (0 + k), (1 + Polynomial.X ^ (i.val + 1)) := by
      intro k
      have hsetk : crossSetB 0 k =
          (Finset.univ : Finset (Fin (0 + k))).powerset.image fun N ↦ (Finset.univ, N) := by
        ext ⟨A, N⟩
        rw [mem_crossSetB, Finset.mem_image]
        constructor
        · rintro ⟨hA, _⟩
          have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
          exact ⟨N, Finset.mem_powerset.mpr (Finset.subset_univ _), by rw [hAu]⟩
        · rintro ⟨N', _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨by simp, Finset.subset_univ _⟩
      rw [crossPolyB, hsetk, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      have hw : ∀ N : Finset (Fin (0 + k)),
          crossWeightB (Finset.univ : Finset (Fin (0 + k))) N = ∑ i ∈ N, (i.val + 1) := by
        intro N
        have hcompl : (Finset.univ : Finset (Fin (0 + k)))ᶜ = ∅ := Finset.compl_univ
        unfold crossWeightB
        rw [hcompl, Finset.product_empty, Finset.filter_empty, Finset.card_empty]
        have hpair : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (0 + k) × Fin (0 + k) ↦
            p.1 < p.2 ∧ p.2 ∈ N).card = ∑ i ∈ N, i.val := by
          let f : Fin (0 + k) → Finset (Fin (0 + k) × Fin (0 + k)) :=
            fun j ↦ (Finset.univ.filter fun i ↦ i < j).image fun i ↦ (i, j)
          have hbi : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (0 + k) × Fin (0 + k) ↦
              p.1 < p.2 ∧ p.2 ∈ N) = N.biUnion f := by
            ext ⟨i, j⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image, f]
            constructor
            · rintro ⟨hlt, hj⟩; exact ⟨j, hj, i, hlt, rfl⟩
            · rintro ⟨j', hj', i', hi', hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨hi', hj'⟩
          rw [hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro j _
            rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)]
            refine (Finset.card_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun a _ b _ h ↦ Fin.ext h)
              (fun t ht ↦ ⟨⟨t, lt_trans (Finset.mem_range.mp ht) j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)).trans
              (Finset.card_range j.val)
          · intro j₁ _ j₂ _ hne
            change Disjoint (f j₁) (f j₂)
            rw [Finset.disjoint_left]
            intro p h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
            exact hne (Prod.mk.inj hEq).2.symm
        rw [hpair, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
          Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      calc (∑ N ∈ (Finset.univ : Finset (Fin (0 + k))).powerset,
              Polynomial.X ^ crossWeightB Finset.univ N)
          = ∑ N ∈ (Finset.univ : Finset (Fin (0 + k))).powerset,
              ∏ i ∈ N, Polynomial.X ^ (i.val + 1) := by
              apply Finset.sum_congr rfl; intro N _; rw [hw N, Finset.prod_pow_eq_pow_sum]
        _ = ∏ i : Fin (0 + k), (1 + Polynomial.X ^ (i.val + 1)) := (Finset.prod_one_add _).symm
    rw [hprod, hprod_split, ← hbase m]
    calc crossPolyB 0 m * (1 + Polynomial.X ^ (m + 1)) * qFact (m + 1)
        = (crossPolyB 0 m * qFact m) * (qInt (m + 1) * (1 + Polynomial.X ^ (m + 1))) := by
            rw [qFact]; ring
      _ = poincareB m * qInt (2 * (m + 1)) := by rw [ih, ← qInt_two_mul]
      _ = poincareB (m + 1) := rfl

/-! ### Helper for the Type-`B` Pascal recurrence on `crossSetB (a + 1) (b + 1)` -/

private def liftEmb {m n : ℕ} (h : m + 1 = n) : Fin m ↪ Fin n :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b heq ↦ Fin.ext (congrArg (fun z : Fin n ↦ z.val) heq)⟩

@[simp] private lemma liftEmb_val {m n : ℕ} (h : m + 1 = n) (i : Fin m) :
    (liftEmb h i).val = i.val := rfl

private lemma liftEmb_lt_iff {m n : ℕ} (h : m + 1 = n) (i j : Fin m) :
    liftEmb h i < liftEmb h j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, liftEmb_val, liftEmb_val]

private lemma liftEmb_lt_last {m n : ℕ} (h : m + 1 = n) (i : Fin m) :
    liftEmb h i < ⟨m, by omega⟩ := by
  rw [Fin.lt_def, liftEmb_val]; exact i.isLt

private lemma liftEmb_compl_not_insert {m n : ℕ} (h : m + 1 = n) (A : Finset (Fin m)) :
    (A.map (liftEmb h))ᶜ = insert ⟨m, by omega⟩ (Aᶜ.map (liftEmb h)) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map]
  by_cases hx : x.val = m
  · have hxeq : x = ⟨m, by omega⟩ := Fin.ext hx
    rw [hxeq]
    simp only [true_or, iff_true, not_exists, not_and]
    intro i _ hi
    have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp at this; omega
  · have hlt : x.val < m := by omega
    have hne : x ≠ ⟨m, by omega⟩ := fun heq ↦ hx (congrArg Fin.val heq)
    simp only [hne, false_or]
    constructor
    · intro hnot
      refine ⟨⟨x.val, hlt⟩, ?_, by ext; rfl⟩
      intro hmem
      exact hnot ⟨⟨x.val, hlt⟩, hmem, by ext; rfl⟩
    · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      have : j = i := (liftEmb h).injective hji
      exact hi (this ▸ hj)

private lemma liftEmb_compl_insert {m n : ℕ} (h : m + 1 = n) (A : Finset (Fin m)) :
    (insert ⟨m, by omega⟩ (A.map (liftEmb h)))ᶜ = Aᶜ.map (liftEmb h) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map]
  by_cases hx : x.val = m
  · have hxeq : x = ⟨m, by omega⟩ := Fin.ext hx
    rw [hxeq]
    simp only [true_or, not_true_eq_false, false_iff, not_exists, not_and]
    intro i _ hi
    have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp at this; omega
  · have hlt : x.val < m := by omega
    have hne : x ≠ ⟨m, by omega⟩ := fun heq ↦ hx (congrArg Fin.val heq)
    simp only [hne, false_or]
    constructor
    · intro hnot
      refine ⟨⟨x.val, hlt⟩, ?_, by ext; rfl⟩
      intro hmem
      exact hnot ⟨⟨x.val, hlt⟩, hmem, by ext; rfl⟩
    · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      have : j = i := (liftEmb h).injective hji
      exact hi (this ▸ hj)

private lemma crossWeightB_case1 {m n : ℕ} (h : m + 1 = n) (A N : Finset (Fin m)) :
    crossWeightB (A.map (liftEmb h)) (N.map (liftEmb h)) = crossWeightB A N + A.card := by
  unfold crossWeightB
  have h1 : (N.map (liftEmb h)).card = N.card := Finset.card_map _
  have h2 : (((A.map (liftEmb h)) ×ˢ (A.map (liftEmb h))).filter
      fun p ↦ p.1 < p.2 ∧ p.2 ∈ N.map (liftEmb h)).card =
      ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp ⊢
      exact ⟨⟨⟨i, hp.1.1, rfl⟩, ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hp.2.1,
        ⟨j, hp.2.2, rfl⟩⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hxy
      rcases hxy with ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt, ⟨k, hk, hkj⟩⟩
      have hkj' : k = j := (liftEmb h).injective hkj
      subst hkj'
      exact ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
        (liftEmb_lt_iff h i k).mp hlt, hk⟩, rfl⟩
  have h3 : (((A.map (liftEmb h)) ×ˢ (A.map (liftEmb h))ᶜ).filter fun p ↦ p.1 < p.2).card =
      ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card + A.card := by
    rw [liftEmb_compl_not_insert h A]
    let S1 := ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).image
      fun p ↦ (liftEmb h p.1, liftEmb h p.2)
    let S2 := A.image fun i ↦ (liftEmb h i, (⟨m, by omega⟩ : Fin n))
    have hU : (((A.map (liftEmb h)) ×ˢ insert ⟨m, by omega⟩ (Aᶜ.map (liftEmb h))).filter
        fun p ↦ p.1 < p.2) = S1 ∪ S2 := by
      ext ⟨x, y⟩
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨i, hi, rfl⟩, rfl | ⟨j, hj, rfl⟩⟩, hlt⟩
        · exact Or.inr ⟨i, hi, rfl⟩
        · exact Or.inl ⟨(i, j), ⟨⟨hi, hj⟩, (liftEmb_lt_iff h i j).mp hlt⟩, rfl⟩
      · rintro (⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hlt⟩, hEq⟩ | ⟨i, hi, hEq⟩)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨i, hi, rfl⟩, Or.inr ⟨j, hj, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hlt⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨i, hi, rfl⟩, Or.inl rfl⟩, liftEmb_lt_last h i⟩
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨⟨_, j⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have hval := congrArg Fin.val (Prod.mk.inj hEq).2
      rw [liftEmb_val] at hval; dsimp at hval; omega
    rw [hU, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b hEq ↦
        Prod.ext ((liftEmb h).injective (Prod.mk.inj hEq).1)
          ((liftEmb h).injective (Prod.mk.inj hEq).2)),
      Finset.card_image_of_injective _ (fun a b hEq ↦ (liftEmb h).injective (Prod.mk.inj hEq).1)]
  have h4 : (((N.map (liftEmb h)) ×ˢ (A.map (liftEmb h))ᶜ).filter fun p ↦ p.2 < p.1).card =
      ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card := by
    rw [liftEmb_compl_not_insert h A]
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_insert] at hp ⊢
      exact ⟨⟨⟨i, hp.1.1, rfl⟩, Or.inr ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h j i).mpr hp.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_insert] at hxy
      rcases hxy with ⟨⟨⟨i, hi, rfl⟩, rfl | ⟨j, hj, rfl⟩⟩, hlt⟩
      · exact absurd hlt (lt_asymm (liftEmb_lt_last h i))
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
          (liftEmb_lt_iff h j i).mp hlt⟩, rfl⟩
  rw [h1, h2, h3, h4]
  omega

private lemma crossWeightB_case2 {m n : ℕ} (h : m + 1 = n) (A N : Finset (Fin m)) :
    crossWeightB (insert ⟨m, by omega⟩ (A.map (liftEmb h))) (N.map (liftEmb h)) =
      crossWeightB A N := by
  unfold crossWeightB
  have h1 : (N.map (liftEmb h)).card = N.card := Finset.card_map _
  have h2 : (((insert ⟨m, by omega⟩ (A.map (liftEmb h))) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))).filter
      fun p ↦ p.1 < p.2 ∧ p.2 ∈ N.map (liftEmb h)).card =
      ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hp ⊢
      exact ⟨⟨Or.inr ⟨i, hp.1.1, rfl⟩, Or.inr ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hp.2.1,
        ⟨j, hp.2.2, rfl⟩⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hxy
      rcases hxy with ⟨⟨hx, hy⟩, hlt, ⟨k, hk, rfl⟩⟩
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact absurd hlt (lt_asymm (liftEmb_lt_last h k))
      · rcases hy with hlast | ⟨j, hj, hjk⟩
        · have hval := congrArg Fin.val hlast; rw [liftEmb_val] at hval; dsimp at hval; omega
        · have : j = k := (liftEmb h).injective hjk
          subst this
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
            (liftEmb_lt_iff h i j).mp hlt, hk⟩, rfl⟩
  have h3 : (((insert ⟨m, by omega⟩ (A.map (liftEmb h))) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))ᶜ).filter fun p ↦ p.1 < p.2).card =
      ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card := by
    rw [liftEmb_compl_insert h A]
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hp ⊢
      exact ⟨⟨Or.inr ⟨i, hp.1.1, rfl⟩, ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hp.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hxy
      rcases hxy with ⟨⟨rfl | ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt⟩
      · exact absurd hlt (lt_asymm (liftEmb_lt_last h j))
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
          (liftEmb_lt_iff h i j).mp hlt⟩, rfl⟩
  have h4 : (((N.map (liftEmb h)) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))ᶜ).filter fun p ↦ p.2 < p.1).card =
      ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card := by
    rw [liftEmb_compl_insert h A]
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hp ⊢
      exact ⟨⟨⟨i, hp.1.1, rfl⟩, ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h j i).mpr hp.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hxy
      rcases hxy with ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
        (liftEmb_lt_iff h j i).mp hlt⟩, rfl⟩
  rw [h1, h2, h3, h4]

private lemma crossWeightB_case3 {m n : ℕ} (h : m + 1 = n) (A N : Finset (Fin m)) :
    crossWeightB (insert ⟨m, by omega⟩ (A.map (liftEmb h)))
      (insert ⟨m, by omega⟩ (N.map (liftEmb h))) =
      crossWeightB A N + 1 + A.card + 2 * Aᶜ.card := by
  unfold crossWeightB
  have hnotN : (⟨m, by omega⟩ : Fin n) ∉ N.map (liftEmb h) := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro i _ hi
    have hval := congrArg Fin.val hi; rw [liftEmb_val] at hval; dsimp at hval; omega
  have h1 : (insert ⟨m, by omega⟩ (N.map (liftEmb h))).card = N.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotN, Finset.card_map]
  have h2 : (((insert ⟨m, by omega⟩ (A.map (liftEmb h))) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))).filter
      fun p ↦ p.1 < p.2 ∧ p.2 ∈ insert ⟨m, by omega⟩ (N.map (liftEmb h))).card =
      ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card + A.card := by
    let S1 := ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).image
      fun p ↦ (liftEmb h p.1, liftEmb h p.2)
    let S2 := A.image fun i ↦ (liftEmb h i, (⟨m, by omega⟩ : Fin n))
    have hU : (((insert ⟨m, by omega⟩ (A.map (liftEmb h))) ×ˢ
        (insert ⟨m, by omega⟩ (A.map (liftEmb h)))).filter
        fun p ↦ p.1 < p.2 ∧ p.2 ∈ insert ⟨m, by omega⟩ (N.map (liftEmb h))) = S1 ∪ S2 := by
      ext ⟨x, y⟩
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hlt, rfl | ⟨k, hk, rfl⟩⟩
        · rcases hx with hlast | ⟨i, hi, rfl⟩
          · exact absurd hlt (by rw [hlast]; exact lt_irrefl _)
          · exact Or.inr ⟨i, hi, rfl⟩
        · rcases hx with rfl | ⟨i, hi, rfl⟩
          · exact absurd hlt (lt_asymm (liftEmb_lt_last h k))
          · rcases hy with hlast | ⟨j, hj, hjk⟩
            · have hval := congrArg Fin.val hlast; rw [liftEmb_val] at hval; dsimp at hval; omega
            · have : j = k := (liftEmb h).injective hjk
              subst this
              exact Or.inl ⟨(i, j), ⟨⟨hi, hj⟩, (liftEmb_lt_iff h i j).mp hlt, hk⟩, rfl⟩
      · rintro (⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hlt, hjN⟩, hEq⟩ | ⟨i, hi, hEq⟩)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr ⟨i, hi, rfl⟩, Or.inr ⟨j, hj, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hlt,
            Or.inr ⟨j, hjN, rfl⟩⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr ⟨i, hi, rfl⟩, Or.inl rfl⟩, liftEmb_lt_last h i, Or.inl rfl⟩
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨⟨_, j⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have hval := congrArg Fin.val (Prod.mk.inj hEq).2
      rw [liftEmb_val] at hval; dsimp at hval; omega
    rw [hU, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b hEq ↦
        Prod.ext ((liftEmb h).injective (Prod.mk.inj hEq).1)
          ((liftEmb h).injective (Prod.mk.inj hEq).2)),
      Finset.card_image_of_injective _ (fun a b hEq ↦ (liftEmb h).injective (Prod.mk.inj hEq).1)]
  have h3 : (((insert ⟨m, by omega⟩ (A.map (liftEmb h))) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))ᶜ).filter fun p ↦ p.1 < p.2).card =
      ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card := by
    rw [liftEmb_compl_insert h A]
    symm
    refine Finset.card_bij (fun p _ ↦ (liftEmb h p.1, liftEmb h p.2)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hp ⊢
      exact ⟨⟨Or.inr ⟨i, hp.1.1, rfl⟩, ⟨j, hp.1.2, rfl⟩⟩, (liftEmb_lt_iff h i j).mpr hp.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      exact Prod.ext ((liftEmb h).injective (Prod.mk.inj heq).1)
        ((liftEmb h).injective (Prod.mk.inj heq).2)
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map] at hxy
      rcases hxy with ⟨⟨rfl | ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt⟩
      · exact absurd hlt (lt_asymm (liftEmb_lt_last h j))
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
          (liftEmb_lt_iff h i j).mp hlt⟩, rfl⟩
  have h4 : (((insert ⟨m, by omega⟩ (N.map (liftEmb h))) ×ˢ
      (insert ⟨m, by omega⟩ (A.map (liftEmb h)))ᶜ).filter fun p ↦ p.2 < p.1).card =
      ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card + Aᶜ.card := by
    rw [liftEmb_compl_insert h A]
    let S1 := ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).image
      fun p ↦ (liftEmb h p.1, liftEmb h p.2)
    let S2 := Aᶜ.image fun j ↦ ((⟨m, by omega⟩ : Fin n), liftEmb h j)
    have hU : (((insert ⟨m, by omega⟩ (N.map (liftEmb h))) ×ˢ (Aᶜ.map (liftEmb h))).filter
        fun p ↦ p.2 < p.1) = S1 ∪ S2 := by
      ext ⟨x, y⟩
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨⟨rfl | ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hlt⟩
        · exact Or.inr ⟨j, hj, rfl⟩
        · exact Or.inl ⟨(i, j), ⟨⟨hi, hj⟩, (liftEmb_lt_iff h j i).mp hlt⟩, rfl⟩
      · rintro (⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hlt⟩, hEq⟩ | ⟨j, hj, hEq⟩)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, (liftEmb_lt_iff h j i).mpr hlt⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inl rfl, ⟨j, hj, rfl⟩⟩, liftEmb_lt_last h j⟩
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨⟨i, _⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      have hval := congrArg Fin.val (Prod.mk.inj hEq).1
      rw [liftEmb_val] at hval; dsimp at hval; omega
    rw [hU, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b hEq ↦
        Prod.ext ((liftEmb h).injective (Prod.mk.inj hEq).1)
          ((liftEmb h).injective (Prod.mk.inj hEq).2)),
      Finset.card_image_of_injective _ (fun a b hEq ↦ (liftEmb h).injective (Prod.mk.inj hEq).2)]
  rw [h1, h2, h3, h4]
  omega

/-- **Type-`B` Pascal recurrence for `crossPolyB`**:
`crossPolyB (a+1) (b+1) = X^(b+1) * crossPolyB a (b+1) + (1 + X^(2(a+1)+(b+1))) * crossPolyB (a+1) b`. -/
public theorem crossPolyB_succ_succ (a b : ℕ) :
    crossPolyB (a + 1) (b + 1) =
      Polynomial.X ^ (b + 1) * crossPolyB a (b + 1) +
        (1 + Polynomial.X ^ (2 * (a + 1) + (b + 1))) * crossPolyB (a + 1) b := by
  have h1 : a + (b + 1) + 1 = (a + 1) + (b + 1) := by omega
  have h2 : (a + 1) + b + 1 = (a + 1) + (b + 1) := by omega
  let last1 : Fin ((a + 1) + (b + 1)) := ⟨a + (b + 1), by omega⟩
  let last2 : Fin ((a + 1) + (b + 1)) := ⟨(a + 1) + b, by omega⟩
  have hlast : last1 = last2 := Fin.ext (by dsimp [last1, last2]; omega)
  let C1 := (crossSetB a (b + 1)).image fun p ↦ (p.1.map (liftEmb h1), p.2.map (liftEmb h1))
  let C2 := (crossSetB (a + 1) b).image fun p ↦
    (insert last2 (p.1.map (liftEmb h2)), p.2.map (liftEmb h2))
  let C3 := (crossSetB (a + 1) b).image fun p ↦
    (insert last2 (p.1.map (liftEmb h2)), insert last2 (p.2.map (liftEmb h2)))
  have hU : crossSetB (a + 1) (b + 1) = C1 ∪ C2 ∪ C3 := by
    ext ⟨A, N⟩
    simp only [C1, C2, C3, Finset.mem_union, Finset.mem_image, mem_crossSetB]
    constructor
    · rintro ⟨hAc, hNA⟩
      by_cases hlastA : last2 ∈ A
      · let A' : Finset (Fin ((a + 1) + b)) :=
          Finset.univ.filter fun i ↦ liftEmb h2 i ∈ A
        let N' : Finset (Fin ((a + 1) + b)) :=
          Finset.univ.filter fun i ↦ liftEmb h2 i ∈ N
        have hAeq : A = insert last2 (A'.map (liftEmb h2)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, A', Finset.mem_filter, Finset.mem_univ,
            true_and]
          by_cases hx : x = last2
          · subst hx; simp [hlastA]
          · have hlt : x.val < (a + 1) + b := by
              have hne : x.val ≠ (a + 1) + b := fun he ↦ hx (Fin.ext he)
              have := x.isLt; omega
            constructor
            · intro hxA; exact Or.inr ⟨⟨x.val, hlt⟩, hxA, by ext; rfl⟩
            · rintro (rfl | ⟨i, hi, rfl⟩); exact absurd rfl hx; exact hi
        have hA'c : A'.card = b := by
          have hnot : last2 ∉ A'.map (liftEmb h2) := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
          have := congrArg Finset.card hAeq
          rw [hAc, Finset.card_insert_of_notMem hnot, Finset.card_map] at this
          omega
        have hN'sub : N' ⊆ A' := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNA (Finset.mem_filter.mp hi).2⟩
        by_cases hlastN : last2 ∈ N
        · right
          refine ⟨(A', N'), ⟨hA'c, hN'sub⟩, Prod.ext hAeq.symm ?_⟩
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, N', Finset.mem_filter, Finset.mem_univ,
            true_and]
          by_cases hx : x = last2
          · subst hx; simp [hlastN]
          · have hlt : x.val < (a + 1) + b := by
              have hne : x.val ≠ (a + 1) + b := fun he ↦ hx (Fin.ext he)
              have := x.isLt; omega
            constructor
            · rintro (rfl | ⟨i, hi, rfl⟩); exact absurd rfl hx; exact hi
            · intro hxN; exact Or.inr ⟨⟨x.val, hlt⟩, hxN, by ext; rfl⟩
        · left; right
          refine ⟨(A', N'), ⟨hA'c, hN'sub⟩, Prod.ext hAeq.symm ?_⟩
          ext x
          simp only [Finset.mem_map, N', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x = last2
          · subst hx
            simp only [hlastN, iff_false, not_exists, not_and]
            intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
          · have hlt : x.val < (a + 1) + b := by
              have hne : x.val ≠ (a + 1) + b := fun he ↦ hx (Fin.ext he)
              have := x.isLt; omega
            exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hxN ↦ ⟨⟨x.val, hlt⟩, hxN, by ext; rfl⟩⟩
      · left; left
        let A' : Finset (Fin (a + (b + 1))) := Finset.univ.filter fun i ↦ liftEmb h1 i ∈ A
        let N' : Finset (Fin (a + (b + 1))) := Finset.univ.filter fun i ↦ liftEmb h1 i ∈ N
        have hAeq : A = A'.map (liftEmb h1) := by
          ext x
          simp only [Finset.mem_map, A', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x = last2
          · subst hx
            simp only [hlastA, false_iff, not_exists, not_and]
            intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
          · have hlt : x.val < a + (b + 1) := by
              have hne : x.val ≠ (a + 1) + b := fun he ↦ hx (Fin.ext he)
              have := x.isLt; omega
            exact ⟨fun hxA ↦ ⟨⟨x.val, hlt⟩, hxA, by ext; rfl⟩, fun ⟨i, hi, hix⟩ ↦ hix ▸ hi⟩
        have hNeq : N = N'.map (liftEmb h1) := by
          ext x
          simp only [Finset.mem_map, N', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x = last2
          · subst hx
            have hnotN : last2 ∉ N := fun h ↦ hlastA (hNA h)
            simp only [hnotN, false_iff, not_exists, not_and]
            intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
          · have hlt : x.val < a + (b + 1) := by
              have hne : x.val ≠ (a + 1) + b := fun he ↦ hx (Fin.ext he)
              have := x.isLt; omega
            exact ⟨fun hxN ↦ ⟨⟨x.val, hlt⟩, hxN, by ext; rfl⟩, fun ⟨i, hi, hix⟩ ↦ hix ▸ hi⟩
        have hA'c : A'.card = b + 1 := by
          have := congrArg Finset.card hAeq; rw [hAc, Finset.card_map] at this; exact this.symm
        have hN'sub : N' ⊆ A' := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNA (Finset.mem_filter.mp hi).2⟩
        exact ⟨(A', N'), ⟨hA'c, hN'sub⟩, Prod.ext hAeq.symm hNeq.symm⟩
    · rintro ((⟨⟨A', N'⟩, ⟨hA'c, hN'sub⟩, hEq⟩ | ⟨⟨A', N'⟩, ⟨hA'c, hN'sub⟩, hEq⟩) |
          ⟨⟨A', N'⟩, ⟨hA'c, hN'sub⟩, hEq⟩)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨by rw [Finset.card_map, hA'c], Finset.map_subset_map.mpr hN'sub⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hnot : last2 ∉ A'.map (liftEmb h2) := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
        exact ⟨by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hA'c],
          Finset.Subset.trans (Finset.map_subset_map.mpr hN'sub) (Finset.subset_insert _ _)⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hnot : last2 ∉ A'.map (liftEmb h2) := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
        exact ⟨by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hA'c],
          Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hN'sub)⟩
  have hnotMap : ∀ (S : Finset (Fin ((a + 1) + b))), last2 ∉ S.map (liftEmb h2) := by
    intro S; simp only [Finset.mem_map, not_exists, not_and]
    intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
  have hnotMap1 : ∀ (S : Finset (Fin (a + (b + 1)))), last2 ∉ S.map (liftEmb h1) := by
    intro S; simp only [Finset.mem_map, not_exists, not_and]
    intro i _ hi; have := congrArg Fin.val hi; rw [liftEmb_val] at this; dsimp [last2] at this; omega
  have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rcases Finset.mem_image.mp hp1 with ⟨⟨A₁, _⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨⟨A₂, _⟩, _, hEq⟩
    have hmem : last2 ∈ A₁.map (liftEmb h1) := (Prod.mk.inj hEq).1 ▸ Finset.mem_insert_self _ _
    exact hnotMap1 A₁ hmem
  have hd123 : Disjoint (C1 ∪ C2) C3 := Finset.disjoint_left.mpr fun p hp12 hp3 ↦ by
    rcases Finset.mem_image.mp hp3 with ⟨⟨A₃, N₃⟩, _, rfl⟩
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨⟨A₁, _⟩, _, hEq⟩
      have hmem : last2 ∈ A₁.map (liftEmb h1) := (Prod.mk.inj hEq).1 ▸ Finset.mem_insert_self _ _
      exact hnotMap1 A₁ hmem
    · rcases Finset.mem_image.mp hp2 with ⟨⟨_, N₂⟩, _, hEq⟩
      have hmem : last2 ∈ N₂.map (liftEmb h2) := (Prod.mk.inj hEq).2 ▸ Finset.mem_insert_self _ _
      exact hnotMap N₂ hmem
  have hinj1 : Set.InjOn (fun p : Finset (Fin (a + (b + 1))) × Finset (Fin (a + (b + 1))) ↦
      (p.1.map (liftEmb h1), p.2.map (liftEmb h1))) (crossSetB a (b + 1)) := by
    intro ⟨A₁, N₁⟩ _ ⟨A₂, N₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨hA, hN⟩
    exact Prod.ext (Finset.map_injective (liftEmb h1) hA) (Finset.map_injective (liftEmb h1) hN)
  have hinj2 : Set.InjOn (fun p : Finset (Fin ((a + 1) + b)) × Finset (Fin ((a + 1) + b)) ↦
      (insert last2 (p.1.map (liftEmb h2)), p.2.map (liftEmb h2))) (crossSetB (a + 1) b) := by
    intro ⟨A₁, N₁⟩ _ ⟨A₂, N₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨hA, hN⟩
    have hA' : A₁.map (liftEmb h2) = A₂.map (liftEmb h2) := by
      have := congrArg (fun S ↦ S.erase last2) hA
      simpa [Finset.erase_insert (hnotMap A₁), Finset.erase_insert (hnotMap A₂)] using this
    exact Prod.ext (Finset.map_injective (liftEmb h2) hA') (Finset.map_injective (liftEmb h2) hN)
  have hinj3 : Set.InjOn (fun p : Finset (Fin ((a + 1) + b)) × Finset (Fin ((a + 1) + b)) ↦
      (insert last2 (p.1.map (liftEmb h2)), insert last2 (p.2.map (liftEmb h2))))
      (crossSetB (a + 1) b) := by
    intro ⟨A₁, N₁⟩ _ ⟨A₂, N₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨hA, hN⟩
    have hA' : A₁.map (liftEmb h2) = A₂.map (liftEmb h2) := by
      have := congrArg (fun S ↦ S.erase last2) hA
      simpa [Finset.erase_insert (hnotMap A₁), Finset.erase_insert (hnotMap A₂)] using this
    have hN' : N₁.map (liftEmb h2) = N₂.map (liftEmb h2) := by
      have := congrArg (fun S ↦ S.erase last2) hN
      simpa [Finset.erase_insert (hnotMap N₁), Finset.erase_insert (hnotMap N₂)] using this
    exact Prod.ext (Finset.map_injective (liftEmb h2) hA') (Finset.map_injective (liftEmb h2) hN')
  have hsum1 : ∑ p ∈ C1, Polynomial.X ^ crossWeightB p.1 p.2 =
      Polynomial.X ^ (b + 1) * crossPolyB a (b + 1) := by
    rw [Finset.sum_image hinj1, crossPolyB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ⟨A, N⟩ hAN
    have hAc : A.card = b + 1 := (mem_crossSetB.mp hAN).1
    rw [crossWeightB_case1 h1 A N, hAc, pow_add, mul_comm]
  have hsum2 : ∑ p ∈ C2, Polynomial.X ^ crossWeightB p.1 p.2 = crossPolyB (a + 1) b := by
    rw [Finset.sum_image hinj2, crossPolyB]
    apply Finset.sum_congr rfl
    intro ⟨A, N⟩ _
    rw [crossWeightB_case2 h2 A N]
  have hsum3 : ∑ p ∈ C3, Polynomial.X ^ crossWeightB p.1 p.2 =
      Polynomial.X ^ (2 * (a + 1) + (b + 1)) * crossPolyB (a + 1) b := by
    rw [Finset.sum_image hinj3, crossPolyB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ⟨A, N⟩ hAN
    have hAc : A.card = b := (mem_crossSetB.mp hAN).1
    have hAcc : Aᶜ.card = a + 1 := by
      have := Finset.card_add_card_compl A
      rw [Fintype.card_fin, hAc] at this; omega
    have hadd : crossWeightB A N + 1 + A.card + 2 * Aᶜ.card =
        crossWeightB A N + (2 * (a + 1) + (b + 1)) := by omega
    rw [crossWeightB_case3 h2 A N, hadd, pow_add, mul_comm]
  rw [crossPolyB, hU, Finset.sum_union hd123, Finset.sum_union hd12, hsum1, hsum2, hsum3]
  ring

/-- **Exact Type-`B` cross-polynomial factorization**:
`crossPolyB a b * poincareB a * qFact b = poincareB (a + b)`. -/
public theorem crossPolyB_mul_poincareB_mul_qFact (a b : ℕ) :
    crossPolyB a b * poincareB a * qFact b = poincareB (a + b) := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    subst hn
    cases a with
    | zero =>
      simpa [poincareB] using crossPolyB_zero_left b
    | succ a' =>
      cases b with
      | zero =>
        simp [crossPolyB_zero_right, qFact]
      | succ b' =>
        have hrec := crossPolyB_succ_succ a' b'
        have ih1 := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl
        have ih2 := ih ((a' + 1) + b') (by omega) (a' + 1) b' rfl
        have hq : qInt (2 * (a' + 1 + (b' + 1))) =
            Polynomial.X ^ (b' + 1) * qInt (2 * (a' + 1)) +
              (1 + Polynomial.X ^ (2 * (a' + 1) + (b' + 1))) * qInt (b' + 1) := by
          have hstep1 : 2 * (a' + 1 + (b' + 1)) = (2 * (a' + 1) + (b' + 1)) + (b' + 1) := by omega
          have hstep2 : 2 * (a' + 1) + (b' + 1) = (b' + 1) + 2 * (a' + 1) := by omega
          rw [hstep1, qInt_add, hstep2, qInt_add]
          ring
        have hsum_eq : a' + (b' + 1) = (a' + 1) + b' := by omega
        calc crossPolyB (a' + 1) (b' + 1) * poincareB (a' + 1) * qFact (b' + 1)
            = Polynomial.X ^ (b' + 1) * (crossPolyB a' (b' + 1) * poincareB a' * qFact (b' + 1)) *
                qInt (2 * (a' + 1)) +
              (1 + Polynomial.X ^ (2 * (a' + 1) + (b' + 1))) *
                (crossPolyB (a' + 1) b' * poincareB (a' + 1) * qFact b') * qInt (b' + 1) := by
                rw [hrec, poincareB, qFact]; ring
          _ = Polynomial.X ^ (b' + 1) * poincareB (a' + (b' + 1)) * qInt (2 * (a' + 1)) +
              (1 + Polynomial.X ^ (2 * (a' + 1) + (b' + 1))) *
                poincareB ((a' + 1) + b') * qInt (b' + 1) := by
                rw [ih1, ih2]
          _ = poincareB ((a' + 1) + b') *
                (Polynomial.X ^ (b' + 1) * qInt (2 * (a' + 1)) +
                  (1 + Polynomial.X ^ (2 * (a' + 1) + (b' + 1))) * qInt (b' + 1)) := by
                rw [hsum_eq]; ring
          _ = poincareB ((a' + 1) + b') * qInt (2 * (a' + 1 + (b' + 1))) := by rw [← hq]
          _ = poincareB (a' + 1 + (b' + 1)) := by
                have hidx : (a' + 1) + b' + 1 = a' + 1 + (b' + 1) := by omega
                rw [← hidx]; rfl

public lemma monic_crossPolyB (a b : ℕ) : (crossPolyB a b).Monic := by
  have h := crossPolyB_mul_poincareB_mul_qFact a b
  have hprod : (crossPolyB a b * (poincareB a * qFact b)).Monic := by
    rw [← mul_assoc, h]
    exact monic_poincareB (a + b)
  have hden : (poincareB a * qFact b).Monic := (monic_poincareB a).mul (monic_qFact b)
  rw [Polynomial.Monic] at hprod hden ⊢
  rw [Polynomial.leadingCoeff_mul, hden, mul_one] at hprod
  exact hprod

public theorem isCyclotomicProduct_crossPolyB (a b : ℕ) : IsCyclotomicProduct (crossPolyB a b) := by
  have hdvd : crossPolyB a b ∣ poincareB (a + b) :=
    ⟨poincareB a * qFact b, by rw [← mul_assoc, crossPolyB_mul_poincareB_mul_qFact]⟩
  exact isCyclotomicProduct_of_dvd_of_monic (monic_crossPolyB a b) hdvd
    (isCyclotomicProduct_poincareB (a + b))

public theorem palindromicPoly_crossPolyB (a b : ℕ) : PalindromicPoly (crossPolyB a b) :=
  palindromicPoly_of_isCyclotomicProduct (isCyclotomicProduct_crossPolyB a b)

public lemma reverse_crossPolyB (a b : ℕ) : (crossPolyB a b).reverse = crossPolyB a b :=
  (palindromicPoly_iff_reverse _).mp (palindromicPoly_crossPolyB a b)

/-! ## Rank generating function of `skewSumB`: `F(Λ_{u ⊖_B v}) = F(Λ_u) * F(Λ_v) * crossPolyB a b` -/

/-- Absolute value index `absOf2 : Fin (2 * m) → Fin m`. -/
private def absOf2 {m : ℕ} (x : Fin (2 * m)) : Fin m :=
  if hx : x.val < m then ⟨m - 1 - x.val, by omega⟩ else ⟨x.val - m, by omega⟩

/-- Sign bit `negOf2 : Fin (2 * m) → Bool` (`true` iff negative, i.e., `x.val < m`). -/
private def negOf2 {m : ℕ} (x : Fin (2 * m)) : Bool :=
  decide (x.val < m)

private lemma absOf2_idxPos {m : ℕ} (k : Fin m) : absOf2 (idxPos k) = k := by
  unfold absOf2 idxPos
  have h : ¬ (m + k.val < m) := by omega
  simp [h]

private lemma absOf2_idxNeg {m : ℕ} (k : Fin m) : absOf2 (idxNeg k) = k := by
  unfold absOf2 idxNeg
  have h : m - 1 - k.val < m := by omega
  simp only [h, ↓reduceDIte]
  apply Fin.ext; dsimp only; omega

private lemma negOf2_idxPos {m : ℕ} (k : Fin m) : negOf2 (idxPos k) = false := by
  unfold negOf2 idxPos; simp

private lemma negOf2_idxNeg {m : ℕ} (k : Fin m) : negOf2 (idxNeg k) = true := by
  unfold negOf2 idxNeg; simp; omega

private lemma signedVal_eq_absOf2 {m : ℕ} (x : Fin (2 * m)) :
    signedVal x =
      if negOf2 x then -((absOf2 x).val + 1 : ℤ) else ((absOf2 x).val + 1 : ℤ) := by
  rcases fin_two_mul_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [absOf2_idxNeg, negOf2_idxNeg]
  · simp [absOf2_idxPos, negOf2_idxPos]

/-- Signed image `signedSet A N ⊆ Fin (2 * m)` for `(A, N)` with `N ⊆ A`. -/
private def signedSet {m : ℕ} (A N : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  A.image fun k ↦ if k ∈ N then idxNeg k else idxPos k

private lemma card_signedSet {m : ℕ} (A N : Finset (Fin m)) :
    (signedSet A N).card = A.card := by
  apply Finset.card_image_of_injective
  intro k₁ k₂ h
  dsimp only at h
  have := congrArg absOf2 h
  split_ifs at this <;> simpa [absOf2_idxNeg, absOf2_idxPos] using this

/-- Helper: signed comparison preserved by any strictly monotone map `f : Fin a → Fin m`. -/
private lemma entry_lt_iff_of_strictMono {a m : ℕ} {f : Fin a → Fin m} (hf : StrictMono f)
    (b₁ b₂ : Bool) (k₁ k₂ : Fin a) :
    (if b₁ then -((f k₁).val + 1 : ℤ) else ((f k₁).val + 1 : ℤ)) <
      (if b₂ then -((f k₂).val + 1 : ℤ) else ((f k₂).val + 1 : ℤ)) ↔
    (if b₁ then -(k₁.val + 1 : ℤ) else (k₁.val + 1 : ℤ)) <
      (if b₂ then -(k₂.val + 1 : ℤ) else (k₂.val + 1 : ℤ)) := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hlt : (f k₁).val < (f k₂).val ↔ k₁.val < k₂.val := hf.lt_iff_lt
    omega
  · constructor <;> intro _ <;> omega
  · constructor <;> intro _ <;> omega
  · have hlt : (f k₂).val < (f k₁).val ↔ k₂.val < k₁.val := hf.lt_iff_lt
    omega

/-- Helper: signed sum `< 0` preserved by any strictly monotone map `f : Fin a → Fin m`. -/
private lemma entry_add_lt_zero_iff_of_strictMono {a m : ℕ} {f : Fin a → Fin m} (hf : StrictMono f)
    (b₁ b₂ : Bool) (k₁ k₂ : Fin a) :
    (if b₁ then -((f k₁).val + 1 : ℤ) else ((f k₁).val + 1 : ℤ)) +
      (if b₂ then -((f k₂).val + 1 : ℤ) else ((f k₂).val + 1 : ℤ)) < 0 ↔
    (if b₁ then -(k₁.val + 1 : ℤ) else (k₁.val + 1 : ℤ)) +
      (if b₂ then -(k₂.val + 1 : ℤ) else (k₂.val + 1 : ℤ)) < 0 := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor <;> intro _ <;> omega
  · have hlt : (f k₁).val < (f k₂).val ↔ k₁.val < k₂.val := hf.lt_iff_lt
    omega
  · have hlt : (f k₂).val < (f k₁).val ↔ k₂.val < k₁.val := hf.lt_iff_lt
    omega
  · constructor <;> intro _ <;> omega

/-- Reconstruct `x ∈ B_{a+b}` from `(u', v', (A, N))` with `A.card = b`, `N ⊆ A`. -/
private noncomputable def skewComposeB {a b : ℕ} (u' : PermB a) (v' : Perm (Fin b))
    (A N : Finset (Fin (a + b))) (hA : A.card = b) : PermB (a + b) :=
  let hAc : Aᶜ.card = a := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin, hA] at this; omega
  let hT : (signedSet A N).card = b := by rw [card_signedSet, hA]
  let fA : Fin a ≃o ↥(Aᶜ) := Aᶜ.orderIsoOfFin hAc
  let gT : Fin b ≃o ↥(signedSet A N) := (signedSet A N).orderIsoOfFin hT
  let toAbs : Fin (a + b) → Fin (a + b) :=
    Fin.addCases (fun i ↦ (fA (u'⁻¹.absPerm i)).1) (fun j ↦ absOf2 (gT (v'⁻¹ j)).1)
  have hbij : Function.Bijective toAbs := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro x₁ x₂ hEq
    have hmemA : ∀ j : Fin b, absOf2 (gT (v'⁻¹ j)).1 ∈ A := by
      intro j
      rcases Finset.mem_image.mp (gT (v'⁻¹ j)).2 with ⟨k, hk, hkeq⟩
      rw [← hkeq]
      split_ifs <;> simpa [absOf2_idxNeg, absOf2_idxPos] using hk
    induction x₁ using Fin.addCases with
    | left i₁ =>
      induction x₂ using Fin.addCases with
      | left i₂ =>
        simp only [toAbs, Fin.addCases_left] at hEq
        have := u'⁻¹.absPerm.injective (fA.injective (Subtype.ext hEq))
        rw [this]
      | right j₂ =>
        simp only [toAbs, Fin.addCases_left, Fin.addCases_right] at hEq
        have h1 : (fA (u'⁻¹.absPerm i₁)).1 ∈ Aᶜ := (fA (u'⁻¹.absPerm i₁)).2
        have h2 : absOf2 (gT (v'⁻¹ j₂)).1 ∈ A := hmemA j₂
        exact absurd (hEq ▸ h2) (Finset.mem_compl.mp h1)
    | right j₁ =>
      induction x₂ using Fin.addCases with
      | left i₂ =>
        simp only [toAbs, Fin.addCases_left, Fin.addCases_right] at hEq
        have h1 : absOf2 (gT (v'⁻¹ j₁)).1 ∈ A := hmemA j₁
        have h2 : (fA (u'⁻¹.absPerm i₂)).1 ∈ Aᶜ := (fA (u'⁻¹.absPerm i₂)).2
        exact absurd (hEq ▸ h1) (Finset.mem_compl.mp h2)
      | right j₂ =>
        simp only [toAbs, Fin.addCases_right] at hEq
        have hgx : (gT (v'⁻¹ j₁)).1 = (gT (v'⁻¹ j₂)).1 := by
          rcases Finset.mem_image.mp (gT (v'⁻¹ j₁)).2 with ⟨k₁, _, hk₁⟩
          rcases Finset.mem_image.mp (gT (v'⁻¹ j₂)).2 with ⟨k₂, _, hk₂⟩
          rw [← hk₁, ← hk₂] at hEq ⊢
          have hk : k₁ = k₂ := by
            split_ifs at hEq <;> simpa [absOf2_idxNeg, absOf2_idxPos] using hEq
          subst hk; rfl
        have := v'⁻¹.injective (gT.injective (Subtype.ext hgx))
        rw [this]
  let y : PermB (a + b) :=
    ⟨Equiv.ofBijective toAbs hbij,
     Fin.addCases (fun i ↦ u'⁻¹.isNeg i) (fun j ↦ negOf2 (gT (v'⁻¹ j)).1)⟩
  y⁻¹

/-- Characterization of `x ≤ᴮ skewSumB u v` in terms of `x⁻¹.entry`. -/
private lemma weakLEB_skewSumB_iff {a b : ℕ} {u : PermB a} {v : Perm (Fin b)}
    {x : PermB (a + b)} :
    x ≤ᴮ skewSumB u v ↔
      (∀ i : Fin a, x⁻¹.entry (Fin.castAdd b i) < 0 → u⁻¹.entry i < 0) ∧
      (∀ i₁ i₂ : Fin a, i₁ < i₂ → x⁻¹.entry (Fin.castAdd b i₂) < x⁻¹.entry (Fin.castAdd b i₁) →
        u⁻¹.entry i₂ < u⁻¹.entry i₁) ∧
      (∀ i₁ i₂ : Fin a, i₁ < i₂ → x⁻¹.entry (Fin.castAdd b i₁) + x⁻¹.entry (Fin.castAdd b i₂) < 0 →
        u⁻¹.entry i₁ + u⁻¹.entry i₂ < 0) ∧
      (∀ j₁ j₂ : Fin b, j₁ < j₂ → x⁻¹.entry (Fin.natAdd a j₂) < x⁻¹.entry (Fin.natAdd a j₁) →
        v.symm j₂ < v.symm j₁) := by
  have hrev_inv : ∀ j : Fin b,
      (skewSumB u v)⁻¹.entry (Fin.natAdd a j) = -((a + (Fin.rev (v.symm j)).val + 1 : ℕ) : ℤ) := by
    intro j
    rw [skewSumB_inv, entry_skewSumB_natAdd]
    congr 1; congr 1; congr 1
    simp [Perm.mul_apply, reversePerm_apply]
  rw [weakLEB_iff_rootInvSetB]
  constructor
  · rintro ⟨hs, hd, hsum⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have h := hs (mem_shortInvSetB.mpr hi)
      rw [mem_shortInvSetB, skewSumB_inv, entry_skewSumB_castAdd] at h
      exact h
    · intro i₁ i₂ hlt hgt
      have h := hd (mem_diffInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; simpa using hlt, hgt⟩)
      rw [mem_diffInvSetB_mk, skewSumB_inv, entry_skewSumB_castAdd, entry_skewSumB_castAdd] at h
      exact h.2
    · intro i₁ i₂ hlt hadd
      have h := hsum (mem_sumInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; simpa using hlt, hadd⟩)
      rw [mem_sumInvSetB_mk, skewSumB_inv, entry_skewSumB_castAdd, entry_skewSumB_castAdd] at h
      exact h.2
    · intro j₁ j₂ hlt hgt
      have h := hd (mem_diffInvSetB_mk.mpr ⟨by rw [Fin.lt_def]; simp; exact hlt, hgt⟩)
      rw [mem_diffInvSetB_mk, hrev_inv, hrev_inv, Fin.val_rev, Fin.val_rev] at h
      have h1 := (v.symm j₁).isLt
      have h2 := (v.symm j₂).isLt
      have : (v.symm j₂).val < (v.symm j₁).val := by omega
      exact this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [mem_shortInvSetB] at hk ⊢
      induction k using Fin.addCases with
      | left i =>
        rw [skewSumB_inv, entry_skewSumB_castAdd]
        exact h1 i hk
      | right j =>
        rw [hrev_inv]; omega
    · intro ⟨p, q⟩ hpq
      rw [mem_diffInvSetB_mk] at hpq ⊢
      induction p using Fin.addCases with
      | left i =>
        induction q using Fin.addCases with
        | left i' =>
          rw [skewSumB_inv, entry_skewSumB_castAdd, entry_skewSumB_castAdd]
          exact ⟨hpq.1, h2 i i' hpq.1 hpq.2⟩
        | right j' =>
          rw [skewSumB_inv, entry_skewSumB_castAdd, ← skewSumB_inv, hrev_inv]
          have hbound : -(a : ℤ) ≤ u⁻¹.entry i := by unfold PermB.entry; split_ifs <;> omega
          exact ⟨hpq.1, by omega⟩
      | right j =>
        induction q using Fin.addCases with
        | left i' =>
          have : a + j.val < i'.val := hpq.1; omega
        | right j' =>
          rw [hrev_inv, hrev_inv, Fin.val_rev, Fin.val_rev]
          have hlt : j < j' := by have : a + j.val < a + j'.val := hpq.1; rw [Fin.lt_def]; omega
          have hv := h4 j j' hlt hpq.2
          have hvv : (v.symm j').val < (v.symm j).val := hv
          have h1' := (v.symm j).isLt
          have h2' := (v.symm j').isLt
          exact ⟨hpq.1, by omega⟩
    · intro ⟨p, q⟩ hpq
      rw [mem_sumInvSetB_mk] at hpq ⊢
      induction p using Fin.addCases with
      | left i =>
        induction q using Fin.addCases with
        | left i' =>
          rw [skewSumB_inv, entry_skewSumB_castAdd, entry_skewSumB_castAdd]
          exact ⟨hpq.1, h3 i i' hpq.1 hpq.2⟩
        | right j' =>
          rw [skewSumB_inv, entry_skewSumB_castAdd, ← skewSumB_inv, hrev_inv]
          have hbound : u⁻¹.entry i ≤ (a : ℤ) := by unfold PermB.entry; split_ifs <;> omega
          exact ⟨hpq.1, by omega⟩
      | right j =>
        induction q using Fin.addCases with
        | left i' =>
          have : a + j.val < i'.val := hpq.1; omega
        | right j' =>
          rw [hrev_inv, hrev_inv]
          exact ⟨hpq.1, by omega⟩

private lemma skewComposeB_inv_entry_castAdd {a b : ℕ} (u' : PermB a) (v' : Perm (Fin b))
    (A N : Finset (Fin (a + b))) (hA : A.card = b) (i : Fin a) :
    let hAc : Aᶜ.card = a := by
      have := Finset.card_add_card_compl A; rw [Fintype.card_fin, hA] at this; omega
    (skewComposeB u' v' A N hA)⁻¹.entry (Fin.castAdd b i) =
      if u'⁻¹.isNeg i then -(((Aᶜ.orderIsoOfFin hAc (u'⁻¹.absPerm i)).1).val + 1 : ℤ)
      else (((Aᶜ.orderIsoOfFin hAc (u'⁻¹.absPerm i)).1).val + 1 : ℤ) := by
  simp [skewComposeB, PermB.entry]

private lemma skewComposeB_inv_entry_natAdd {a b : ℕ} (u' : PermB a) (v' : Perm (Fin b))
    (A N : Finset (Fin (a + b))) (hA : A.card = b) (j : Fin b) :
    let hT : (signedSet A N).card = b := by rw [card_signedSet, hA]
    (skewComposeB u' v' A N hA)⁻¹.entry (Fin.natAdd a j) =
      signedVal (((signedSet A N).orderIsoOfFin hT (v'⁻¹ j)).1) := by
  intro hT
  rw [signedVal_eq_absOf2]
  simp [skewComposeB, PermB.entry]

/-- Exact length formula for `skewComposeB`:
`ℓ_B(skewComposeB u' v' A N hA) = ℓ_B(u') + ℓ(v') + crossWeightB A N`. -/
private lemma lengthB_skewComposeB {a b : ℕ} (u' : PermB a) (v' : Perm (Fin b))
    (A N : Finset (Fin (a + b))) (hA : A.card = b) (hNA : N ⊆ A) :
    lengthB (skewComposeB u' v' A N hA) = lengthB u' + length v' + crossWeightB A N := by
  let x := skewComposeB u' v' A N hA
  have hAc : Aᶜ.card = a := by
    have := Finset.card_add_card_compl A; rw [Fintype.card_fin, hA] at this; omega
  have hT : (signedSet A N).card = b := by rw [card_signedSet, hA]
  let fA : Fin a ≃o ↥(Aᶜ) := Aᶜ.orderIsoOfFin hAc
  let gT : Fin b ≃o ↥(signedSet A N) := (signedSet A N).orderIsoOfFin hT
  have hfA_strict : StrictMono (fun k : Fin a ↦ (fA k).1) := fun _ _ h ↦ fA.strictMono h
  have hgT_strict : StrictMono (fun k : Fin b ↦ (gT k).1) := fun _ _ h ↦ gT.strictMono h
  -- Helper: signed entry on `natAdd`
  have hval_cast : ∀ i : Fin a, x⁻¹.entry (Fin.castAdd b i) =
      if u'⁻¹.isNeg i then -((fA (u'⁻¹.absPerm i)).1.val + 1 : ℤ)
      else ((fA (u'⁻¹.absPerm i)).1.val + 1 : ℤ) :=
    skewComposeB_inv_entry_castAdd u' v' A N hA
  have hval_nat : ∀ j : Fin b, x⁻¹.entry (Fin.natAdd a j) =
      signedVal (gT (v'⁻¹ j)).1 :=
    skewComposeB_inv_entry_natAdd u' v' A N hA
  -- Helper: map `Fin b → A` via `absOf2 ∘ gT ∘ v'⁻¹` is a bijection onto `A`
  let mapB : Fin b → Fin (a + b) := fun j ↦ absOf2 (gT (v'⁻¹ j)).1
  have hmapB_mem : ∀ j : Fin b, mapB j ∈ A := by
    intro j
    rcases Finset.mem_image.mp (gT (v'⁻¹ j)).2 with ⟨k, hk, hkeq⟩
    simp only [mapB, ← hkeq]
    split_ifs <;> simpa [absOf2_idxNeg, absOf2_idxPos] using hk
  have hmapB_neg : ∀ j : Fin b, negOf2 (gT (v'⁻¹ j)).1 = true ↔ mapB j ∈ N := by
    intro j
    rcases Finset.mem_image.mp (gT (v'⁻¹ j)).2 with ⟨k, _, hkeq⟩
    simp only [mapB, ← hkeq]
    by_cases hkN : k ∈ N <;> simp [hkN, absOf2_idxNeg, absOf2_idxPos, negOf2_idxNeg, negOf2_idxPos]
  have hmapB_inj : Function.Injective mapB := by
    intro j₁ j₂ hEq
    rcases Finset.mem_image.mp (gT (v'⁻¹ j₁)).2 with ⟨k₁, _, hk₁⟩
    rcases Finset.mem_image.mp (gT (v'⁻¹ j₂)).2 with ⟨k₂, _, hk₂⟩
    simp only [mapB, ← hk₁, ← hk₂] at hEq
    have hk : k₁ = k₂ := by
      split_ifs at hEq <;> simpa [absOf2_idxNeg, absOf2_idxPos] using hEq
    subst hk
    exact v'⁻¹.injective (gT.injective (Subtype.ext (hk₁.symm.trans hk₂)))
  have hmapB_surj : ∀ k ∈ A, ∃ j : Fin b, mapB j = k := by
    intro k hk
    have hm : (if k ∈ N then idxNeg k else idxPos k) ∈ signedSet A N :=
      Finset.mem_image.mpr ⟨k, hk, rfl⟩
    let j := v' (gT.symm ⟨_, hm⟩)
    refine ⟨j, ?_⟩
    have hj : v'⁻¹ j = gT.symm ⟨_, hm⟩ := by simp [j]
    simp only [mapB, hj, OrderIso.apply_symm_apply]
    split_ifs <;> simp [absOf2_idxNeg, absOf2_idxPos]
  have hmapB_val : ∀ j : Fin b, x⁻¹.entry (Fin.natAdd a j) =
      if mapB j ∈ N then -((mapB j).val + 1 : ℤ) else ((mapB j).val + 1 : ℤ) := by
    intro j
    rw [hval_nat, signedVal_eq_absOf2]
    change (if negOf2 (gT (v'⁻¹ j)).1 = true then -((mapB j).val + 1 : ℤ)
      else ((mapB j).val + 1 : ℤ)) = _
    by_cases h : mapB j ∈ N
    · have ht := (hmapB_neg j).mpr h
      simp only [ht, h, ↓reduceIte]
    · have hf : negOf2 (gT (v'⁻¹ j)).1 = false := by
        cases h' : negOf2 (gT (v'⁻¹ j)).1
        · rfl
        · exact absurd ((hmapB_neg j).mp h') h
      simp only [hf, h, Bool.false_eq_true, ↓reduceIte]
  -- Helper: map `Fin a → Aᶜ` via `(fA (u'⁻¹.absPerm i)).1` is a bijection onto `Aᶜ`
  let mapA : Fin a → Fin (a + b) := fun i ↦ (fA (u'⁻¹.absPerm i)).1
  have hmapA_mem : ∀ i : Fin a, mapA i ∈ Aᶜ := fun i ↦ (fA (u'⁻¹.absPerm i)).2
  have hmapA_inj : Function.Injective mapA := fun i₁ i₂ h ↦
    u'⁻¹.absPerm.injective (fA.injective (Subtype.ext h))
  have hmapA_surj : ∀ k ∈ Aᶜ, ∃ i : Fin a, mapA i = k := fun k hk ↦
    ⟨u'.absPerm (fA.symm ⟨k, hk⟩), by simp [mapA]⟩
  -- 1. Short roots: `|shortInvSetB x| = |shortInvSetB u'| + N.card`
  have hshort : (shortInvSetB x).card = (shortInvSetB u').card + N.card := by
    let S1 := (shortInvSetB u').image (Fin.castAdd b)
    let S2 := (Finset.univ.filter fun j : Fin b ↦ mapB j ∈ N).image (Fin.natAdd a)
    have hU : shortInvSetB x = S1 ∪ S2 := by
      ext k
      simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_shortInvSetB]
      induction k using Fin.addCases with
      | left i =>
        rw [hval_cast i]
        constructor
        · intro hlt
          left
          refine ⟨i, ?_, rfl⟩
          unfold PermB.entry; split_ifs at hlt ⊢ <;> omega
        · rintro (⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩)
          · have : i' = i := Fin.ext (congrArg (fun z : Fin (a + b) ↦ z.val) hEq); subst this
            unfold PermB.entry at hi'; split_ifs at hi' ⊢ <;> omega
          · have := congrArg Fin.val hEq; simp at this; omega
      | right j =>
        rw [hmapB_val j]
        constructor
        · intro hlt
          right
          refine ⟨j, ?_, rfl⟩
          by_contra hnot; simp [hnot] at hlt; omega
        · rintro (⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩)
          · have := congrArg Fin.val hEq; simp at this; omega
          · have : j' = j := Fin.ext (by have := congrArg Fin.val hEq; simp at this; omega)
            subst this; simp [hj']; omega
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
      have := congrArg Fin.val hEq; simp at this; omega
    have hc2 : S2.card = N.card := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]
      refine Finset.card_bij (fun j _ ↦ mapB j) ?_ (fun _ _ _ _ h ↦ hmapB_inj h) ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro k hk
        rcases hmapB_surj k (hNA hk) with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    have hc1 : S1.card = (shortInvSetB u').card :=
      Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ Fin.ext (congrArg (fun z : Fin (a + b) ↦ z.val) h))
    rw [hU, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  -- 2. Split `diffInvSetB x` into LL, RR, LR
  let D_LL := (diffInvSetB x).filter fun p ↦ p.1.val < a ∧ p.2.val < a
  let D_RR := (diffInvSetB x).filter fun p ↦ a ≤ p.1.val ∧ a ≤ p.2.val
  let D_LR := (diffInvSetB x).filter fun p ↦ p.1.val < a ∧ a ≤ p.2.val
  have hD_card : (diffInvSetB x).card = D_LL.card + D_RR.card + D_LR.card := by
    have hU : diffInvSetB x = D_LL ∪ D_RR ∪ D_LR := by
      ext ⟨p, q⟩
      simp only [D_LL, D_RR, D_LR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        have hlt : p.val < q.val := (mem_diffInvSetB_mk.mp h).1
        by_cases hp : p.val < a <;> by_cases hq : q.val < a
        · exact Or.inl (Or.inl ⟨h, hp, hq⟩)
        · exact Or.inr ⟨h, hp, by omega⟩
        · omega
        · exact Or.inl (Or.inr ⟨h, by omega, by omega⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint D_LL D_RR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint (D_LL ∪ D_RR) D_LR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := (Finset.mem_filter.mp h1).2.2; omega
      · have := (Finset.mem_filter.mp h1).2.1; omega
    rw [hU, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hD_LL : D_LL.card = (diffInvSetB u').card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (Fin.castAdd b p.1, Fin.castAdd b p.2)) ?_ ?_ ?_
    · intro ⟨i₁, i₂⟩ hp
      rcases mem_diffInvSetB_mk.mp hp with ⟨hlt, hgt⟩
      simp only [D_LL, Finset.mem_filter, mem_diffInvSetB_mk, Fin.val_castAdd]
      refine ⟨⟨hlt, ?_⟩, i₁.isLt, i₂.isLt⟩
      rw [hval_cast i₂, hval_cast i₁]
      exact (entry_lt_iff_of_strictMono hfA_strict _ _ _ _).mpr hgt
    · intro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ hEq
      exact Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) hEq))
        (Fin.ext (congrArg (fun p ↦ p.2.val) hEq))
    · intro ⟨p, q⟩ hpq
      simp only [D_LL, Finset.mem_filter, mem_diffInvSetB_mk] at hpq
      rcases hpq with ⟨⟨hlt, hgt⟩, hp, hq⟩
      let i₁ : Fin a := ⟨p.val, hp⟩
      let i₂ : Fin a := ⟨q.val, hq⟩
      have hp' : p = Fin.castAdd b i₁ := Fin.ext rfl
      have hq' : q = Fin.castAdd b i₂ := Fin.ext rfl
      rw [hp', hq', hval_cast i₂, hval_cast i₁] at hgt
      refine ⟨(i₁, i₂), mem_diffInvSetB_mk.mpr ⟨hlt,
        (entry_lt_iff_of_strictMono hfA_strict _ _ _ _).mp hgt⟩, Prod.ext hp'.symm hq'.symm⟩
  have hD_RR : D_RR.card = (invSet v').card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (Fin.natAdd a p.1, Fin.natAdd a p.2)) ?_ ?_ ?_
    · intro ⟨j₁, j₂⟩ hp
      rcases mem_invSet_mk.mp hp with ⟨hlt, hgt⟩
      simp only [D_RR, Finset.mem_filter, mem_diffInvSetB_mk, Fin.val_natAdd]
      refine ⟨⟨by rw [Fin.lt_def]; simp; exact hlt, ?_⟩, by omega, by omega⟩
      rw [hval_nat j₂, hval_nat j₁, signedVal_lt_iff]
      exact hgT_strict hgt
    · intro ⟨j₁, j₂⟩ _ ⟨k₁, k₂⟩ _ hEq
      exact Prod.ext
        (Fin.ext (by have := congrArg (fun p ↦ p.1.val) hEq; simp at this; omega))
        (Fin.ext (by have := congrArg (fun p ↦ p.2.val) hEq; simp at this; omega))
    · intro ⟨p, q⟩ hpq
      simp only [D_RR, Finset.mem_filter, mem_diffInvSetB_mk] at hpq
      rcases hpq with ⟨⟨hlt, hgt⟩, hp, hq⟩
      let j₁ : Fin b := ⟨p.val - a, by omega⟩
      let j₂ : Fin b := ⟨q.val - a, by omega⟩
      have hp' : p = Fin.natAdd a j₁ := Fin.ext (by simp [j₁]; omega)
      have hq' : q = Fin.natAdd a j₂ := Fin.ext (by simp [j₂]; omega)
      rw [hp', hq', hval_nat j₂, hval_nat j₁, signedVal_lt_iff] at hgt
      have hjlt : j₁ < j₂ := by rw [Fin.lt_def]; dsimp [j₁, j₂]; have : p.val < q.val := hlt; omega
      refine ⟨(j₁, j₂), mem_invSet_mk.mpr ⟨hjlt, hgT_strict.lt_iff_lt.mp hgt⟩,
        Prod.ext hp'.symm hq'.symm⟩
  -- 3. Split `sumInvSetB x` into LL, RR, LR
  let S_LL := (sumInvSetB x).filter fun p ↦ p.1.val < a ∧ p.2.val < a
  let S_RR := (sumInvSetB x).filter fun p ↦ a ≤ p.1.val ∧ a ≤ p.2.val
  let S_LR := (sumInvSetB x).filter fun p ↦ p.1.val < a ∧ a ≤ p.2.val
  have hS_card : (sumInvSetB x).card = S_LL.card + S_RR.card + S_LR.card := by
    have hU : sumInvSetB x = S_LL ∪ S_RR ∪ S_LR := by
      ext ⟨p, q⟩
      simp only [S_LL, S_RR, S_LR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        have hlt : p.val < q.val := (mem_sumInvSetB_mk.mp h).1
        by_cases hp : p.val < a <;> by_cases hq : q.val < a
        · exact Or.inl (Or.inl ⟨h, hp, hq⟩)
        · exact Or.inr ⟨h, hp, by omega⟩
        · omega
        · exact Or.inl (Or.inr ⟨h, by omega, by omega⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint S_LL S_RR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint (S_LL ∪ S_RR) S_LR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := (Finset.mem_filter.mp h1).2.2; omega
      · have := (Finset.mem_filter.mp h1).2.1; omega
    rw [hU, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hS_LL : S_LL.card = (sumInvSetB u').card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (Fin.castAdd b p.1, Fin.castAdd b p.2)) ?_ ?_ ?_
    · intro ⟨i₁, i₂⟩ hp
      rcases mem_sumInvSetB_mk.mp hp with ⟨hlt, hadd⟩
      simp only [S_LL, Finset.mem_filter, mem_sumInvSetB_mk, Fin.val_castAdd]
      refine ⟨⟨hlt, ?_⟩, i₁.isLt, i₂.isLt⟩
      rw [hval_cast i₁, hval_cast i₂]
      exact (entry_add_lt_zero_iff_of_strictMono hfA_strict _ _ _ _).mpr hadd
    · intro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ hEq
      exact Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) hEq))
        (Fin.ext (congrArg (fun p ↦ p.2.val) hEq))
    · intro ⟨p, q⟩ hpq
      simp only [S_LL, Finset.mem_filter, mem_sumInvSetB_mk] at hpq
      rcases hpq with ⟨⟨hlt, hadd⟩, hp, hq⟩
      let i₁ : Fin a := ⟨p.val, hp⟩
      let i₂ : Fin a := ⟨q.val, hq⟩
      have hp' : p = Fin.castAdd b i₁ := Fin.ext rfl
      have hq' : q = Fin.castAdd b i₂ := Fin.ext rfl
      rw [hp', hq', hval_cast i₁, hval_cast i₂] at hadd
      refine ⟨(i₁, i₂), mem_sumInvSetB_mk.mpr ⟨hlt,
        (entry_add_lt_zero_iff_of_strictMono hfA_strict _ _ _ _).mp hadd⟩,
        Prod.ext hp'.symm hq'.symm⟩
  -- 4. `S_RR.card = ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card`
  have hS_RR : S_RR.card = ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ∈ N).card := by
    have hbij : S_RR.card =
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin b × Fin b ↦
          p.1 < p.2 ∧ x⁻¹.entry (Fin.natAdd a p.1) + x⁻¹.entry (Fin.natAdd a p.2) < 0).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ (Fin.natAdd a p.1, Fin.natAdd a p.2)) ?_ ?_ ?_
      · intro ⟨j₁, j₂⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        simp only [S_RR, Finset.mem_filter, mem_sumInvSetB_mk, Fin.val_natAdd]
        exact ⟨⟨by rw [Fin.lt_def]; simp; exact hp.1, hp.2⟩, by omega, by omega⟩
      · intro ⟨j₁, j₂⟩ _ ⟨k₁, k₂⟩ _ hEq
        exact Prod.ext
          (Fin.ext (by have := congrArg (fun p ↦ p.1.val) hEq; simp at this; omega))
          (Fin.ext (by have := congrArg (fun p ↦ p.2.val) hEq; simp at this; omega))
      · intro ⟨p, q⟩ hpq
        simp only [S_RR, Finset.mem_filter, mem_sumInvSetB_mk] at hpq
        rcases hpq with ⟨⟨hlt, hadd⟩, hp, hq⟩
        let j₁ : Fin b := ⟨p.val - a, by omega⟩
        let j₂ : Fin b := ⟨q.val - a, by omega⟩
        have hp' : p = Fin.natAdd a j₁ := Fin.ext (by simp [j₁]; omega)
        have hq' : q = Fin.natAdd a j₂ := Fin.ext (by simp [j₂]; omega)
        rw [hp', hq'] at hadd
        have hjlt : j₁ < j₂ := by rw [Fin.lt_def]; dsimp [j₁, j₂]; have : p.val < q.val := hlt; omega
        exact ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hjlt, hadd⟩, Prod.ext hp'.symm hq'.symm⟩
    rw [hbij]
    refine Finset.card_bij
      (fun p _ ↦ if mapB p.1 < mapB p.2 then (mapB p.1, mapB p.2) else (mapB p.2, mapB p.1))
      ?_ ?_ ?_
    · intro ⟨j₁, j₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hjlt, hadd⟩
      rw [hmapB_val j₁, hmapB_val j₂] at hadd
      have hne : mapB j₁ ≠ mapB j₂ := fun h ↦ ne_of_lt hjlt (hmapB_inj h)
      split_ifs with hlt
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmapB_mem j₁, hmapB_mem j₂⟩, hlt, ?_⟩
        by_contra hnot
        have hltv : (mapB j₁).val < (mapB j₂).val := hlt
        simp [hnot] at hadd
        split_ifs at hadd <;> omega
      · have hgt : mapB j₂ < mapB j₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmapB_mem j₂, hmapB_mem j₁⟩, hgt, ?_⟩
        by_contra hnot
        have hgtv : (mapB j₂).val < (mapB j₁).val := hgt
        simp [hnot] at hadd
        split_ifs at hadd <;> omega
    · intro ⟨j₁, j₂⟩ h1 ⟨k₁, k₂⟩ h2 hEq
      have h1lt : j₁ < j₂ := (Finset.mem_filter.mp h1).2.1
      have h2lt : k₁ < k₂ := (Finset.mem_filter.mp h2).2.1
      split_ifs at hEq with c1 c2 c2
      · exact Prod.ext (hmapB_inj (Prod.mk.inj hEq).1) (hmapB_inj (Prod.mk.inj hEq).2)
      · have e1 := hmapB_inj (Prod.mk.inj hEq).1
        have e2 := hmapB_inj (Prod.mk.inj hEq).2
        subst e1; subst e2; exact absurd h1lt (lt_asymm h2lt)
      · have e1 := hmapB_inj (Prod.mk.inj hEq).1
        have e2 := hmapB_inj (Prod.mk.inj hEq).2
        subst e1; subst e2; exact absurd h1lt (lt_asymm h2lt)
      · exact Prod.ext (hmapB_inj (Prod.mk.inj hEq).2) (hmapB_inj (Prod.mk.inj hEq).1)
    · intro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq
      rcases hpq with ⟨⟨hpA, hqA⟩, hlt, hqN⟩
      rcases hmapB_surj p hpA with ⟨j₁, rfl⟩
      rcases hmapB_surj q hqA with ⟨j₂, rfl⟩
      have hne : j₁ ≠ j₂ := fun h ↦ ne_of_lt hlt (by rw [h])
      have hltv : (mapB j₁).val < (mapB j₂).val := hlt
      rcases lt_or_gt_of_ne hne with h12 | h21
      · refine ⟨(j₁, j₂), ?_, by simp [hlt]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨h12, ?_⟩
        rw [hmapB_val j₁, hmapB_val j₂]; simp [hqN]; split_ifs <;> omega
      · refine ⟨(j₂, j₁), ?_, by simp [not_lt.mpr (le_of_lt hlt)]⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨h21, ?_⟩
        rw [hmapB_val j₂, hmapB_val j₁]; simp [hqN]; split_ifs <;> omega
  -- 5. Cross terms: `D_LR.card + S_LR.card = ((A ×ˢ Aᶜ).filter p.1 < p.2).card + 2 * ((N ×ˢ Aᶜ).filter p.2 < p.1).card`
  have hCross : D_LR.card + S_LR.card =
      ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card +
      2 * ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card := by
    let P1 := (Finset.univ : Finset (Fin a × Fin b)).filter fun p ↦
      x⁻¹.entry (Fin.natAdd a p.2) < x⁻¹.entry (Fin.castAdd b p.1)
    let P2 := (Finset.univ : Finset (Fin a × Fin b)).filter fun p ↦
      x⁻¹.entry (Fin.castAdd b p.1) + x⁻¹.entry (Fin.natAdd a p.2) < 0
    have hD_LR : D_LR.card = P1.card := by
      symm
      refine Finset.card_bij (fun p _ ↦ (Fin.castAdd b p.1, Fin.natAdd a p.2)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [D_LR, Finset.mem_filter, mem_diffInvSetB_mk, Fin.val_castAdd, Fin.val_natAdd]
        exact ⟨⟨by rw [Fin.lt_def]; simp; omega, hp⟩, i.isLt, by omega⟩
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
        exact Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) hEq))
          (Fin.ext (by have := congrArg (fun p ↦ p.2.val) hEq; simp at this; omega))
      · intro ⟨p, q⟩ hpq
        simp only [D_LR, Finset.mem_filter, mem_diffInvSetB_mk] at hpq
        rcases hpq with ⟨⟨_, hgt⟩, hp, hq⟩
        let i : Fin a := ⟨p.val, hp⟩
        let j : Fin b := ⟨q.val - a, by omega⟩
        have hp' : p = Fin.castAdd b i := Fin.ext rfl
        have hq' : q = Fin.natAdd a j := Fin.ext (by simp [j]; omega)
        rw [hp', hq'] at hgt
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Prod.ext hp'.symm hq'.symm⟩
    have hS_LR : S_LR.card = P2.card := by
      symm
      refine Finset.card_bij (fun p _ ↦ (Fin.castAdd b p.1, Fin.natAdd a p.2)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [S_LR, Finset.mem_filter, mem_sumInvSetB_mk, Fin.val_castAdd, Fin.val_natAdd]
        exact ⟨⟨by rw [Fin.lt_def]; simp; omega, hp⟩, i.isLt, by omega⟩
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
        exact Prod.ext (Fin.ext (congrArg (fun p ↦ p.1.val) hEq))
          (Fin.ext (by have := congrArg (fun p ↦ p.2.val) hEq; simp at this; omega))
      · intro ⟨p, q⟩ hpq
        simp only [S_LR, Finset.mem_filter, mem_sumInvSetB_mk] at hpq
        rcases hpq with ⟨⟨_, hadd⟩, hp, hq⟩
        let i : Fin a := ⟨p.val, hp⟩
        let j : Fin b := ⟨q.val - a, by omega⟩
        have hp' : p = Fin.castAdd b i := Fin.ext rfl
        have hq' : q = Fin.natAdd a j := Fin.ext (by simp [j]; omega)
        rw [hp', hq'] at hadd
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd⟩, Prod.ext hp'.symm hq'.symm⟩
    rw [hD_LR, hS_LR, ← Finset.card_union_add_card_inter]
    have hne_AB : ∀ (i : Fin a) (j : Fin b), mapB j ≠ mapA i := fun i j h ↦
      Finset.mem_compl.mp (hmapA_mem i) (h ▸ hmapB_mem j)
    -- Every `(i, j)` contributes:
    -- `∈ P1 ∩ P2` iff `mapB j ∈ N ∧ mapA i < mapB j`
    -- `∈ P1 ∪ P2` iff `mapB j < mapA i ∨ (mapB j ∈ N ∧ mapA i < mapB j)`
    have hinter : (P1 ∩ P2).card = ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card := by
      refine Finset.card_bij (fun p _ ↦ (mapB p.2, mapA p.1)) ?_
        (fun p₁ _ p₂ _ h ↦ Prod.ext (hmapA_inj (Prod.mk.inj h).2) (hmapB_inj (Prod.mk.inj h).1)) ?_
      · intro ⟨i, j⟩ hij
        simp only [P1, P2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rcases hij with ⟨h1, h2⟩
        rw [hval_cast i, hmapB_val j] at h1 h2
        change (mapB j, mapA i) ∈ _
        simp only [Finset.mem_filter, Finset.mem_product]
        have hlt_ij : mapA i < mapB j ∧ mapB j ∈ N := by
          by_cases hjN : mapB j ∈ N
          · refine ⟨?_, hjN⟩
            rw [Fin.lt_def]
            have hne := hne_AB i j
            have hnev : (mapB j).val ≠ (mapA i).val := fun h ↦ hne (Fin.ext h)
            simp only [hjN, ↓reduceIte] at h1 h2
            dsimp only [mapA] at hnev ⊢
            cases hneg : u'⁻¹.isNeg i <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
              omega
          · exfalso
            simp only [hjN, ↓reduceIte] at h1 h2
            cases hneg : u'⁻¹.isNeg i <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
              omega
        exact ⟨⟨hlt_ij.2, hmapA_mem i⟩, hlt_ij.1⟩
      · intro ⟨p, q⟩ hpq
        simp only [Finset.mem_filter, Finset.mem_product] at hpq
        rcases hpq with ⟨⟨hpN, hqAc⟩, hlt⟩
        rcases hmapB_surj p (hNA hpN) with ⟨j, rfl⟩
        rcases hmapA_surj q hqAc with ⟨i, rfl⟩
        refine ⟨(i, j), ?_, rfl⟩
        simp only [P1, P2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hval_cast i, hmapB_val j]
        have hltv : (mapA i).val < (mapB j).val := hlt
        dsimp only [mapA] at hltv
        simp only [hpN, ↓reduceIte]
        cases u'⁻¹.isNeg i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by omega, by omega⟩
    have hunion : (P1 ∪ P2).card =
        ((A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2).card + ((N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1).card := by
      let Q1 := (A ×ˢ Aᶜ).filter fun p ↦ p.1 < p.2
      let Q2 := (N ×ˢ Aᶜ).filter fun p ↦ p.2 < p.1
      have hdisj : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_bij (fun p _ ↦ (mapB p.2, mapA p.1)) ?_
        (fun p₁ _ p₂ _ h ↦ Prod.ext (hmapA_inj (Prod.mk.inj h).2) (hmapB_inj (Prod.mk.inj h).1)) ?_
      · intro ⟨i, j⟩ hij
        simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rw [hval_cast i, hmapB_val j] at hij
        simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        have hne := hne_AB i j
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨hmapB_mem j, hmapA_mem i⟩, hlt⟩
        · right
          refine ⟨⟨?_, hmapA_mem i⟩, hgt⟩
          by_contra hjN
          have hgtv : (mapA i).val < (mapB j).val := hgt
          dsimp only [mapA] at hgtv
          simp only [hjN, ↓reduceIte] at hij
          rcases hij with h1 | h2
          · cases hneg : u'⁻¹.isNeg i <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h1 <;>
              omega
          · cases hneg : u'⁻¹.isNeg i <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h2 <;>
              omega
      · intro ⟨p, q⟩ hpq
        simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hpq
        rcases hpq with ⟨⟨hpA, hqAc⟩, hlt⟩ | ⟨⟨hpN, hqAc⟩, hgt⟩
        · rcases hmapB_surj p hpA with ⟨j, rfl⟩
          rcases hmapA_surj q hqAc with ⟨i, rfl⟩
          refine ⟨(i, j), ?_, rfl⟩
          simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hval_cast i, hmapB_val j]
          have hltv : (mapB j).val < (mapA i).val := hlt
          dsimp only [mapA] at hltv
          by_cases hjN : mapB j ∈ N <;> cases u'⁻¹.isNeg i <;>
            simp only [hjN, Bool.false_eq_true, ↓reduceIte] <;>
            first | exact Or.inl (by omega) | exact Or.inr (by omega)
        · rcases hmapB_surj p (hNA hpN) with ⟨j, rfl⟩
          rcases hmapA_surj q hqAc with ⟨i, rfl⟩
          refine ⟨(i, j), ?_, rfl⟩
          simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hval_cast i, hmapB_val j]
          have hgtv : (mapA i).val < (mapB j).val := hgt
          dsimp only [mapA] at hgtv
          cases u'⁻¹.isNeg i <;> simp only [hpN, Bool.false_eq_true, ↓reduceIte] <;>
            exact Or.inl (by omega)
    rw [hunion, hinter]
    omega
  rw [lengthB, hshort, hD_card, hD_LL, hD_RR, hS_card, hS_LL, hS_RR, lengthB, length, crossWeightB]
  omega

/-- **Type-`B` skew-sum product formula**:
`F(Λ_{u ⊖_B v}, q) = F(Λ_u, q) * F(Λ_v, q) * crossPolyB a b`. -/
public theorem rankGenLowerB_skewSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    rankGenLowerB (skewSumB u v) = rankGenLowerB u * rankGenLower v * crossPolyB a b := by
  rw [rankGenLowerB, rankGenLowerB, rankGenLower, crossPolyB,
    Finset.sum_mul_sum, ← Finset.sum_product' (s := lowerIntervalB u) (t := lowerInterval v),
    Finset.sum_mul_sum, ← Finset.sum_product' (s := lowerIntervalB u ×ˢ lowerInterval v) (t := crossSetB a b)]
  symm
  rw [← Finset.sum_attach ((lowerIntervalB u ×ˢ lowerInterval v) ×ˢ crossSetB a b)]
  refine Finset.sum_bij
    (fun t _ ↦ skewComposeB t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2
      (mem_crossSetB.mp (Finset.mem_product.mp t.2).2).1)
    ?_ ?_ ?_ ?_
  · intro ⟨⟨⟨u', v'⟩, ⟨A, N⟩⟩, ht⟩ _
    have hu' : u' ≤ᴮ u := mem_lowerIntervalB.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1
    have hv' : v' ≤ᵂ v := mem_lowerInterval.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).2
    have hAN := mem_crossSetB.mp (Finset.mem_product.mp ht).2
    have hAc : Aᶜ.card = a := by
      have := Finset.card_add_card_compl A; rw [Fintype.card_fin, hAN.1] at this; omega
    have hT : (signedSet A N).card = b := by rw [card_signedSet, hAN.1]
    have hfA_strict : StrictMono (fun k : Fin a ↦ (Aᶜ.orderIsoOfFin hAc k).1) :=
      fun _ _ h ↦ (Aᶜ.orderIsoOfFin hAc).strictMono h
    have hgT_strict : StrictMono (fun k : Fin b ↦ ((signedSet A N).orderIsoOfFin hT k).1) :=
      fun _ _ h ↦ ((signedSet A N).orderIsoOfFin hT).strictMono h
    rw [mem_lowerIntervalB, weakLEB_skewSumB_iff]
    rcases weakLEB_iff_rootInvSetB.mp hu' with ⟨hs, hd, hsum⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [skewComposeB_inv_entry_castAdd] at hi
      have hi' : u'⁻¹.entry i < 0 := by unfold PermB.entry; split_ifs at hi ⊢ <;> omega
      exact mem_shortInvSetB.mp (hs (mem_shortInvSetB.mpr hi'))
    · intro i₁ i₂ hlt hgt
      rw [skewComposeB_inv_entry_castAdd, skewComposeB_inv_entry_castAdd] at hgt
      have hgt' : u'⁻¹.entry i₂ < u'⁻¹.entry i₁ :=
        (entry_lt_iff_of_strictMono hfA_strict _ _ _ _).mp hgt
      exact (mem_diffInvSetB_mk.mp (hd (mem_diffInvSetB_mk.mpr ⟨hlt, hgt'⟩))).2
    · intro i₁ i₂ hlt hadd
      rw [skewComposeB_inv_entry_castAdd, skewComposeB_inv_entry_castAdd] at hadd
      have hadd' : u'⁻¹.entry i₁ + u'⁻¹.entry i₂ < 0 :=
        (entry_add_lt_zero_iff_of_strictMono hfA_strict _ _ _ _).mp hadd
      exact (mem_sumInvSetB_mk.mp (hsum (mem_sumInvSetB_mk.mpr ⟨hlt, hadd'⟩))).2
    · intro j₁ j₂ hlt hgt
      rw [skewComposeB_inv_entry_natAdd, skewComposeB_inv_entry_natAdd, signedVal_lt_iff] at hgt
      have hv'lt : v'⁻¹ j₂ < v'⁻¹ j₁ := hgT_strict.lt_iff_lt.mp hgt
      exact (mem_invSet_mk.mp (hv' (mem_invSet_mk.mpr ⟨hlt, hv'lt⟩))).2
  · intro ⟨⟨⟨u₁, v₁⟩, ⟨A₁, N₁⟩⟩, ht₁⟩ _ ⟨⟨⟨u₂, v₂⟩, ⟨A₂, N₂⟩⟩, ht₂⟩ _ hEq
    have hAN₁ := mem_crossSetB.mp (Finset.mem_product.mp ht₁).2
    have hAN₂ := mem_crossSetB.mp (Finset.mem_product.mp ht₂).2
    have hinvEq : (skewComposeB u₁ v₁ A₁ N₁ hAN₁.1)⁻¹ = (skewComposeB u₂ v₂ A₂ N₂ hAN₂.1)⁻¹ :=
      congrArg Inv.inv hEq
    -- First show `A₁ = A₂` and `N₁ = N₂` by looking at `natAdd` entries
    have hT1 : (signedSet A₁ N₁).card = b := by rw [card_signedSet, hAN₁.1]
    have hT2 : (signedSet A₂ N₂).card = b := by rw [card_signedSet, hAN₂.1]
    have hsetEq : signedSet A₁ N₁ = signedSet A₂ N₂ := by
      ext z
      constructor
      · intro hz
        let j := v₁ (((signedSet A₁ N₁).orderIsoOfFin hT1).symm ⟨z, hz⟩)
        have h1 := skewComposeB_inv_entry_natAdd u₁ v₁ A₁ N₁ hAN₁.1 j
        have h2 := skewComposeB_inv_entry_natAdd u₂ v₂ A₂ N₂ hAN₂.1 j
        dsimp only at h1 h2
        rw [hinvEq] at h1
        have hsv : signedVal z = signedVal (((signedSet A₂ N₂).orderIsoOfFin hT2 (v₂⁻¹ j)).1) := by
          have hv1j : v₁⁻¹ j = ((signedSet A₁ N₁).orderIsoOfFin hT1).symm ⟨z, hz⟩ := by simp [j]
          rw [hv1j, OrderIso.apply_symm_apply] at h1
          exact h1.symm.trans h2
        rw [signedVal_injective hsv]
        exact ((signedSet A₂ N₂).orderIsoOfFin hT2 (v₂⁻¹ j)).2
      · intro hz
        let j := v₂ (((signedSet A₂ N₂).orderIsoOfFin hT2).symm ⟨z, hz⟩)
        have h1 := skewComposeB_inv_entry_natAdd u₁ v₁ A₁ N₁ hAN₁.1 j
        have h2 := skewComposeB_inv_entry_natAdd u₂ v₂ A₂ N₂ hAN₂.1 j
        dsimp only at h1 h2
        rw [hinvEq] at h1
        have hsv : signedVal (((signedSet A₁ N₁).orderIsoOfFin hT1 (v₁⁻¹ j)).1) = signedVal z := by
          have hv2j : v₂⁻¹ j = ((signedSet A₂ N₂).orderIsoOfFin hT2).symm ⟨z, hz⟩ := by simp [j]
          rw [hv2j, OrderIso.apply_symm_apply] at h2
          exact h1.symm.trans h2
        rw [← signedVal_injective hsv]
        exact ((signedSet A₁ N₁).orderIsoOfFin hT1 (v₁⁻¹ j)).2
    have hAEq : A₁ = A₂ := by
      ext k
      constructor
      · intro hk
        have hz : (if k ∈ N₁ then idxNeg k else idxPos k) ∈ signedSet A₂ N₂ :=
          hsetEq ▸ Finset.mem_image.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨k', hk', hkk⟩
        have : k' = k := by
          have := congrArg absOf2 hkk
          split_ifs at this <;> simpa [absOf2_idxNeg, absOf2_idxPos] using this
        exact this ▸ hk'
      · intro hk
        have hz : (if k ∈ N₂ then idxNeg k else idxPos k) ∈ signedSet A₁ N₁ :=
          hsetEq.symm ▸ Finset.mem_image.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨k', hk', hkk⟩
        have : k' = k := by
          have := congrArg absOf2 hkk
          split_ifs at this <;> simpa [absOf2_idxNeg, absOf2_idxPos] using this
        exact this ▸ hk'
    have hNEq : N₁ = N₂ := by
      ext k
      constructor
      · intro hk
        have hz : idxNeg k ∈ signedSet A₂ N₂ := by
          have h1 : idxNeg k ∈ signedSet A₁ N₁ :=
            Finset.mem_image.mpr ⟨k, hAN₁.2 hk, by simp [hk]⟩
          exact hsetEq ▸ h1
        rcases Finset.mem_image.mp hz with ⟨k', _, hkk⟩
        by_cases hk2 : k' ∈ N₂
        · simp only [hk2, ↓reduceIte] at hkk
          have : k' = k := by
            have := congrArg absOf2 hkk; simpa [absOf2_idxNeg] using this
          exact this ▸ hk2
        · simp only [hk2, ↓reduceIte] at hkk
          have := congrArg negOf2 hkk; simp [negOf2_idxPos, negOf2_idxNeg] at this
      · intro hk
        have hz : idxNeg k ∈ signedSet A₁ N₁ := by
          have h1 : idxNeg k ∈ signedSet A₂ N₂ :=
            Finset.mem_image.mpr ⟨k, hAN₂.2 hk, by simp [hk]⟩
          exact hsetEq.symm ▸ h1
        rcases Finset.mem_image.mp hz with ⟨k', _, hkk⟩
        by_cases hk1 : k' ∈ N₁
        · simp only [hk1, ↓reduceIte] at hkk
          have : k' = k := by
            have := congrArg absOf2 hkk; simpa [absOf2_idxNeg] using this
          exact this ▸ hk1
        · simp only [hk1, ↓reduceIte] at hkk
          have := congrArg negOf2 hkk; simp [negOf2_idxPos, negOf2_idxNeg] at this
    subst hAEq; subst hNEq
    have hvEq : v₁ = v₂ := by
      suffices h : v₁⁻¹ = v₂⁻¹ from inv_injective h
      apply Equiv.ext; intro j
      have h1 := skewComposeB_inv_entry_natAdd u₁ v₁ A₁ N₁ hAN₁.1 j
      have h2 := skewComposeB_inv_entry_natAdd u₂ v₂ A₁ N₁ hAN₁.1 j
      rw [hinvEq] at h1
      have hval := signedVal_injective (h1.symm.trans h2)
      exact ((signedSet A₁ N₁).orderIsoOfFin hT1).injective (Subtype.ext hval)
    have huEq : u₁ = u₂ := by
      suffices h : u₁⁻¹ = u₂⁻¹ from inv_injective h
      have hAc : A₁ᶜ.card = a := by
        have := Finset.card_add_card_compl A₁; rw [Fintype.card_fin, hAN₁.1] at this; omega
      apply PermB.ext
      · apply Equiv.ext; intro i
        have h1 := skewComposeB_inv_entry_castAdd u₁ v₁ A₁ N₁ hAN₁.1 i
        have h2 := skewComposeB_inv_entry_castAdd u₂ v₂ A₁ N₁ hAN₁.1 i
        rw [hinvEq] at h1
        have h12 := congrArg Int.natAbs (h1.symm.trans h2)
        have hval : (A₁ᶜ.orderIsoOfFin hAc (u₁⁻¹.absPerm i)).1 =
            (A₁ᶜ.orderIsoOfFin hAc (u₂⁻¹.absPerm i)).1 := by
          apply Fin.ext
          cases u₁⁻¹.isNeg i <;> cases u₂⁻¹.isNeg i <;> simp at h12 <;> omega
        exact (A₁ᶜ.orderIsoOfFin hAc).injective (Subtype.ext hval)
      · funext i
        have h1 := skewComposeB_inv_entry_castAdd u₁ v₁ A₁ N₁ hAN₁.1 i
        have h2 := skewComposeB_inv_entry_castAdd u₂ v₂ A₁ N₁ hAN₁.1 i
        rw [hinvEq] at h1
        have h12 := h1.symm.trans h2
        cases h1n : u₁⁻¹.isNeg i <;> cases h2n : u₂⁻¹.isNeg i <;>
          simp only [h1n, h2n, Bool.false_eq_true, ↓reduceIte] at h12 <;>
          first | rfl | omega
    exact Subtype.ext (Prod.ext (Prod.ext huEq hvEq) rfl)
  · intro x hx
    rw [mem_lowerIntervalB, weakLEB_skewSumB_iff] at hx
    let A : Finset (Fin (a + b)) := Finset.univ.image fun j : Fin b ↦ x⁻¹.absPerm (Fin.natAdd a j)
    let N : Finset (Fin (a + b)) :=
      (Finset.univ.filter fun j : Fin b ↦ x⁻¹.isNeg (Fin.natAdd a j) = true).image
        fun j : Fin b ↦ x⁻¹.absPerm (Fin.natAdd a j)
    have hAc_b : A.card = b := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have := x⁻¹.absPerm.injective h
        exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have hNA : N ⊆ A := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hAc : Aᶜ.card = a := by
      have := Finset.card_add_card_compl A; rw [Fintype.card_fin, hAc_b] at this; omega
    have hT : (signedSet A N).card = b := by rw [card_signedSet, hAc_b]
    let fA : Fin a ≃o ↥(Aᶜ) := Aᶜ.orderIsoOfFin hAc
    let gT : Fin b ≃o ↥(signedSet A N) := (signedSet A N).orderIsoOfFin hT
    have hcast_compl : ∀ i : Fin a, x⁻¹.absPerm (Fin.castAdd b i) ∈ Aᶜ := by
      intro i
      rw [Finset.mem_compl]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have := x⁻¹.absPerm.injective hj
      have := congrArg Fin.val this; simp at this; omega
    have hnat_signed : ∀ j : Fin b,
        (if x⁻¹.isNeg (Fin.natAdd a j) then idxNeg (x⁻¹.absPerm (Fin.natAdd a j))
         else idxPos (x⁻¹.absPerm (Fin.natAdd a j))) ∈ signedSet A N := by
      intro j
      refine Finset.mem_image.mpr ⟨x⁻¹.absPerm (Fin.natAdd a j),
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      have hmemN : x⁻¹.absPerm (Fin.natAdd a j) ∈ N ↔ x⁻¹.isNeg (Fin.natAdd a j) = true := by
        constructor
        · intro hm
          rcases Finset.mem_image.mp hm with ⟨j', hj', hjj⟩
          have heq : j' = j := by
            have := x⁻¹.absPerm.injective hjj
            exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
          exact heq ▸ (Finset.mem_filter.mp hj').2
        · intro ht
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      by_cases hneg : x⁻¹.isNeg (Fin.natAdd a j) = true
      · simp only [hneg, hmemN.mpr hneg, ↓reduceIte]
      · have hnotN : x⁻¹.absPerm (Fin.natAdd a j) ∉ N := fun hm ↦ hneg (hmemN.mp hm)
        simp only [hneg, hnotN, Bool.false_eq_true, ↓reduceIte]
    have hu_bij : Function.Bijective (fun i : Fin a ↦ fA.symm ⟨x⁻¹.absPerm (Fin.castAdd b i), hcast_compl i⟩) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i₁ i₂ h ↦ ?_, rfl⟩
      have := congrArg (fun z : ↥(Aᶜ) ↦ z.1) (fA.symm.injective h)
      have h' := x⁻¹.absPerm.injective this
      exact Fin.ext (congrArg (fun z : Fin (a + b) ↦ z.val) h')
    have hv_bij : Function.Bijective (fun j : Fin b ↦
        gT.symm ⟨if x⁻¹.isNeg (Fin.natAdd a j) then idxNeg (x⁻¹.absPerm (Fin.natAdd a j))
                 else idxPos (x⁻¹.absPerm (Fin.natAdd a j)), hnat_signed j⟩) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
      have h1 := congrArg (fun z : ↥(signedSet A N) ↦ absOf2 z.1) (gT.symm.injective h)
      dsimp only at h1
      have h2 : x⁻¹.absPerm (Fin.natAdd a j₁) = x⁻¹.absPerm (Fin.natAdd a j₂) := by
        cases h1n : x⁻¹.isNeg (Fin.natAdd a j₁) <;> cases h2n : x⁻¹.isNeg (Fin.natAdd a j₂) <;>
          simp only [h1n, h2n, Bool.false_eq_true, ↓reduceIte, absOf2_idxNeg, absOf2_idxPos] at h1 <;>
          exact h1
      have h3 := x⁻¹.absPerm.injective h2
      exact Fin.ext (by have := congrArg Fin.val h3; simp at this; omega)
    let uInv : PermB a := ⟨Equiv.ofBijective _ hu_bij, fun i ↦ x⁻¹.isNeg (Fin.castAdd b i)⟩
    let vInv : Perm (Fin b) := Equiv.ofBijective _ hv_bij
    let u' := uInv⁻¹
    let v' := vInv⁻¹
    have hcomp_eq : skewComposeB u' v' A N hAc_b = x := by
      suffices h : (skewComposeB u' v' A N hAc_b)⁻¹ = x⁻¹ from inv_injective h
      apply PermB.ext
      · apply Equiv.ext; intro k
        induction k using Fin.addCases with
        | left i =>
          simp only [skewComposeB, inv_inv, u', uInv, Equiv.ofBijective_apply, Fin.addCases_left]
          change (fA (fA.symm ⟨x⁻¹.absPerm (Fin.castAdd b i), hcast_compl i⟩)).1 = _
          rw [OrderIso.apply_symm_apply]
        | right j =>
          simp only [skewComposeB, inv_inv, v', vInv, Equiv.ofBijective_apply, Fin.addCases_right]
          change absOf2 (gT (gT.symm _)).1 = _
          rw [OrderIso.apply_symm_apply]
          dsimp only
          cases x⁻¹.isNeg (Fin.natAdd a j) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, absOf2_idxNeg, absOf2_idxPos]
      · funext k
        induction k using Fin.addCases with
        | left i =>
          simp [skewComposeB, u', uInv]
        | right j =>
          simp only [skewComposeB, inv_inv, v', vInv, Fin.addCases_right]
          change negOf2 (gT (gT.symm _)).1 = _
          rw [OrderIso.apply_symm_apply]
          dsimp only
          cases x⁻¹.isNeg (Fin.natAdd a j) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, negOf2_idxNeg, negOf2_idxPos]
    have hu'_le : u' ≤ᴮ u := by
      have hfA_strict : StrictMono (fun k : Fin a ↦ (fA k).1) := fun _ _ h ↦ fA.strictMono h
      rw [weakLEB_iff_rootInvSetB]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have h1 : x⁻¹.entry (Fin.castAdd b i) < 0 := by
          rw [← hcomp_eq, skewComposeB_inv_entry_castAdd]
          have := mem_shortInvSetB.mp hi
          unfold PermB.entry at this; split_ifs at this ⊢ <;> omega
        exact mem_shortInvSetB.mpr (hx.1 i h1)
      · intro ⟨i₁, i₂⟩ hi
        rcases mem_diffInvSetB_mk.mp hi with ⟨hlt, hgt⟩
        have h1 : x⁻¹.entry (Fin.castAdd b i₂) < x⁻¹.entry (Fin.castAdd b i₁) := by
          rw [← hcomp_eq, skewComposeB_inv_entry_castAdd, skewComposeB_inv_entry_castAdd]
          exact (entry_lt_iff_of_strictMono hfA_strict _ _ _ _).mpr hgt
        exact mem_diffInvSetB_mk.mpr ⟨hlt, hx.2.1 i₁ i₂ hlt h1⟩
      · intro ⟨i₁, i₂⟩ hi
        rcases mem_sumInvSetB_mk.mp hi with ⟨hlt, hadd⟩
        have h1 : x⁻¹.entry (Fin.castAdd b i₁) + x⁻¹.entry (Fin.castAdd b i₂) < 0 := by
          rw [← hcomp_eq, skewComposeB_inv_entry_castAdd, skewComposeB_inv_entry_castAdd]
          exact (entry_add_lt_zero_iff_of_strictMono hfA_strict _ _ _ _).mpr hadd
        exact mem_sumInvSetB_mk.mpr ⟨hlt, hx.2.2.1 i₁ i₂ hlt h1⟩
    have hv'_le : v' ≤ᵂ v := by
      have hgT_strict : StrictMono (fun k : Fin b ↦ (gT k).1) := fun _ _ h ↦ gT.strictMono h
      intro ⟨j₁, j₂⟩ hj
      rcases mem_invSet_mk.mp hj with ⟨hlt, hgt⟩
      have h1 : x⁻¹.entry (Fin.natAdd a j₂) < x⁻¹.entry (Fin.natAdd a j₁) := by
        rw [← hcomp_eq, skewComposeB_inv_entry_natAdd, skewComposeB_inv_entry_natAdd,
          signedVal_lt_iff]
        exact hgT_strict hgt
      exact mem_invSet_mk.mpr ⟨hlt, hx.2.2.2 j₁ j₂ hlt h1⟩
    have hmem : ((u', v'), (A, N)) ∈ (lowerIntervalB u ×ˢ lowerInterval v) ×ˢ crossSetB a b :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨mem_lowerIntervalB.mpr hu'_le, mem_lowerInterval.mpr hv'_le⟩,
        mem_crossSetB.mpr ⟨hAc_b, hNA⟩⟩
    exact ⟨⟨((u', v'), (A, N)), hmem⟩, Finset.mem_attach _ _, hcomp_eq⟩
  · intro ⟨⟨⟨u', v'⟩, ⟨A, N⟩⟩, ht⟩ _
    have hAN := mem_crossSetB.mp (Finset.mem_product.mp ht).2
    rw [lengthB_skewComposeB u' v' A N hAN.1 hAN.2, pow_add, pow_add]

/-- The full group `B_n` has rank generating function `W_{B_n}(q) = ∏_{i=1}^n [2i]_q`. -/
public theorem rankGenLowerB_w0B (n : ℕ) :
    rankGenLowerB (PermB.w0B : PermB n) = poincareB n := by
  induction n with
  | zero =>
    have h : (PermB.w0B : PermB 0) = 1 := by ext i <;> exact Fin.elim0 i
    rw [h, rankGenLowerB_one]; rfl
  | succ m ih =>
    have hw : (PermB.w0B : PermB (m + 1)) = skewSumB (PermB.w0B : PermB m) (1 : Perm (Fin 1)) := by
      apply PermB.ext
      · apply Equiv.ext; intro x
        induction x using Fin.addCases with
        | left i => simp [skewSumB]
        | right j => fin_cases j; simp [skewSumB, reversePerm_apply]
      · funext x
        induction x using Fin.addCases with
        | left i => simp [skewSumB]
        | right j => simp [skewSumB]
    have h1 : rankGenLower (1 : Perm (Fin 1)) = 1 := by
      have huniv : lowerInterval (1 : Perm (Fin 1)) = {1} := by
        ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenLower, huniv]
    have hq1 : qFact 1 = 1 := by
      simp [qFact, qInt]
    have hcp := crossPolyB_mul_poincareB_mul_qFact m 1
    rw [hq1, mul_one] at hcp
    rw [hw, rankGenLowerB_skewSumB, ih, h1, mul_one, mul_comm, hcp]

/-! ## Upper-interval product formulas for `directSumB` and `skewSumB` -/

public theorem rankGenUpperB_directSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    rankGenUpperB (directSumB u v) = rankGenUpperB u * rankGenUpper v * crossPolyB a b := by
  rw [rankGenUpperB_eq_reverse_w0B_mul, w0B_mul_directSumB, rankGenLowerB_skewSumB,
    reverse_mul_of_domain, reverse_mul_of_domain, reverse_crossPolyB,
    ← rankGenUpperB_eq_reverse_w0B_mul, ← rankGenUpper_eq_reverse_mul_reversePerm]

public theorem rankGenUpperB_skewSumB {a b : ℕ} (u : PermB a) (v : Perm (Fin b)) :
    rankGenUpperB (skewSumB u v) = rankGenUpperB u * rankGenUpper v := by
  rw [rankGenUpperB_eq_reverse_w0B_mul, w0B_mul_skewSumB, rankGenLowerB_directSumB,
    reverse_mul_of_domain, ← rankGenUpperB_eq_reverse_w0B_mul,
    ← rankGenUpper_eq_reverse_mul_reversePerm]

/-! ## Problem 26(d) Main Theorem: Type-`B` Separating Trees & Splitting -/

/-- Type-`B` separating tree: starts from `B_0` and recursively attaches separable Type-`A`
blocks `v ∈ S_b` via `directSumB` (`⊕_B`) or `skewSumB` (`⊖_B`). -/
public inductive SeparatingTreeB : ℕ → Type
  | empty : SeparatingTreeB 0
  | direct {a b : ℕ} (t : SeparatingTreeB a) (v : Perm (Fin b)) (hv : IsSeparable v) :
      SeparatingTreeB (a + b)
  | skew {a b : ℕ} (t : SeparatingTreeB a) (v : Perm (Fin b)) (hv : IsSeparable v) :
      SeparatingTreeB (a + b)

/-- Signed permutation realized by a Type-`B` separating tree. -/
public def SeparatingTreeB.toPermB : {n : ℕ} → SeparatingTreeB n → PermB n
  | _, .empty => 1
  | _, .direct t v _ => directSumB t.toPermB v
  | _, .skew t v _ => skewSumB t.toPermB v

/-- `w ∈ B_n` is Type-`B` tree-separable if it is realized by a `SeparatingTreeB n`. -/
public def IsTreeSeparableB {n : ℕ} (w : PermB n) : Prop :=
  ∃ t : SeparatingTreeB n, t.toPermB = w

/-- **Problem 26(d) Main Theorem (Type-`B` Multiplicative Decomposition)**:
for every Type-`B` separating tree `t : SeparatingTreeB n`,
$$F(\Lambda_{t.\mathrm{toPermB}}, q) \cdot F(V_{t.\mathrm{toPermB}}, q) = W_{B_n}(q) = \prod_{i=1}^n [2i]_q.$$ -/
public theorem rankGenB_mul_eq_poincareB_of_separatingTreeB {n : ℕ} (t : SeparatingTreeB n) :
    rankGenLowerB t.toPermB * rankGenUpperB t.toPermB = poincareB n := by
  induction t with
  | empty =>
    have hup : rankGenUpperB (1 : PermB 0) = 1 := by
      have hu : upperIntervalB (1 : PermB 0) = {1} := by
        ext x
        simp only [mem_upperIntervalB, Finset.mem_singleton]
        have hx : x = 1 := by ext i <;> exact Fin.elim0 i
        subst hx; simp [weakLEB_refl]
      simp [rankGenUpperB, hu]
    simp [SeparatingTreeB.toPermB, hup, poincareB]
  | @direct a b t v hv ih =>
    change rankGenLowerB (directSumB t.toPermB v) * rankGenUpperB (directSumB t.toPermB v) =
      poincareB (a + b)
    rw [rankGenLowerB_directSumB, rankGenUpperB_directSumB]
    have hv_split := rankGen_mul_eq_qFact_of_separable hv
    calc rankGenLowerB t.toPermB * rankGenLower v *
          (rankGenUpperB t.toPermB * rankGenUpper v * crossPolyB a b)
        = crossPolyB a b * (rankGenLowerB t.toPermB * rankGenUpperB t.toPermB) *
            (rankGenLower v * rankGenUpper v) := by ring
      _ = crossPolyB a b * poincareB a * qFact b := by rw [ih, hv_split]
      _ = poincareB (a + b) := crossPolyB_mul_poincareB_mul_qFact a b
  | @skew a b t v hv ih =>
    change rankGenLowerB (skewSumB t.toPermB v) * rankGenUpperB (skewSumB t.toPermB v) =
      poincareB (a + b)
    rw [rankGenLowerB_skewSumB, rankGenUpperB_skewSumB]
    have hv_split := rankGen_mul_eq_qFact_of_separable hv
    calc rankGenLowerB t.toPermB * rankGenLower v * crossPolyB a b *
          (rankGenUpperB t.toPermB * rankGenUpper v)
        = crossPolyB a b * (rankGenLowerB t.toPermB * rankGenUpperB t.toPermB) *
            (rankGenLower v * rankGenUpper v) := by ring
      _ = crossPolyB a b * poincareB a * qFact b := by rw [ih, hv_split]
      _ = poincareB (a + b) := crossPolyB_mul_poincareB_mul_qFact a b

public theorem splitsB_of_isTreeSeparableB {n : ℕ} {w : PermB n} (h : IsTreeSeparableB w) :
    SplitsB w := by
  rcases h with ⟨t, rfl⟩
  exact rankGenB_mul_eq_poincareB_of_separatingTreeB t

public theorem dividesPoincareB_of_isTreeSeparableB {n : ℕ} {w : PermB n}
    (h : IsTreeSeparableB w) : DividesPoincareB w :=
  dividesPoincareB_of_splitsB (splitsB_of_isTreeSeparableB h)

public theorem isCyclotomicProduct_of_isTreeSeparableB {n : ℕ} {w : PermB n}
    (h : IsTreeSeparableB w) : IsCyclotomicProduct (rankGenLowerB w) :=
  isCyclotomicProduct_of_dividesPoincareB (dividesPoincareB_of_isTreeSeparableB h)

public theorem isRankSymmetricB_of_isTreeSeparableB {n : ℕ} {w : PermB n}
    (h : IsTreeSeparableB w) : IsRankSymmetricB w :=
  isRankSymmetricB_of_isCyclotomicProduct (isCyclotomicProduct_of_isTreeSeparableB h)

/-! ## Centrally symmetric `2413`/`3142`-avoidance (`IsCSSeparableB`) -/

/-- `w ∈ B_n` is centrally symmetric separable iff `toCSPerm w ∈ S_{2n}` avoids `2413` and `3142`. -/
public def IsCSSeparableB {n : ℕ} (w : PermB n) : Prop :=
  IsSeparable (toCSPerm w)

private lemma isSeparable_of_orderIso_conj {m n : ℕ} (e : Fin m ≃o Fin n)
    {σ : Perm (Fin m)} {τ : Perm (Fin n)} (hconj : ∀ x : Fin m, τ (e x) = e (σ x))
    (hσ : IsSeparable σ) : IsSeparable τ := by
  have hcont : ∀ {k : ℕ} (pat : Perm (Fin k)), ContainsPattern τ pat → ContainsPattern σ pat := by
    intro k pat ⟨φ, hφ⟩
    refine ⟨φ.trans e.symm.toOrderEmbedding, ?_⟩
    intro a b
    have h1 : ∀ c, e (σ (e.symm (φ c))) = τ (φ c) := fun c ↦ by
      rw [← hconj, e.apply_symm_apply]
    have hlt : σ (e.symm (φ a)) < σ (e.symm (φ b)) ↔ τ (φ a) < τ (φ b) := by
      rw [← e.lt_iff_lt, h1 a, h1 b]
    exact hlt.trans (hφ a b)
  exact ⟨fun h ↦ hσ.1 (hcont pattern2413 h), fun h ↦ hσ.2 (hcont pattern3142 h)⟩

private def finCongrOrderIso {m n : ℕ} (h : m = n) : Fin m ≃o Fin n where
  toEquiv := finCongr h
  map_rel_iff' := by intro a b; rfl

private lemma isSeparable_conj_reversePerm {m : ℕ} {σ : Perm (Fin m)} (hσ : IsSeparable σ) :
    IsSeparable (reversePerm * σ * reversePerm) := by
  have hcont : ∀ {k : ℕ} (pat : Perm (Fin k)),
      ContainsPattern (reversePerm * σ * reversePerm) pat →
      ContainsPattern σ (reversePerm * pat * reversePerm) := by
    intro k pat ⟨φ, hφ⟩
    let ψ : Fin k ↪o Fin m :=
      OrderEmbedding.ofStrictMono (fun i ↦ Fin.rev (φ (Fin.rev i))) fun a b hab ↦
        Fin.rev_lt_rev.mpr (φ.strictMono (Fin.rev_lt_rev.mpr hab))
    refine ⟨ψ, ?_⟩
    intro a b
    have h1 : σ (ψ a) < σ (ψ b) ↔
        (reversePerm * σ * reversePerm : Perm (Fin m)) (φ (Fin.rev b)) <
          (reversePerm * σ * reversePerm : Perm (Fin m)) (φ (Fin.rev a)) := by
      simp only [Perm.mul_apply, reversePerm_apply, Fin.rev_lt_rev]
      rfl
    rw [h1, hφ (Fin.rev b) (Fin.rev a)]
    simp only [Perm.mul_apply, reversePerm_apply, Fin.rev_lt_rev]
  have hp1 : reversePerm * pattern2413 * reversePerm = pattern2413 := by
    apply Equiv.ext; intro i
    fin_cases i <;>
      simp [Perm.mul_apply, reversePerm_apply, pattern2413_apply]
  have hp2 : reversePerm * pattern3142 * reversePerm = pattern3142 := by
    apply Equiv.ext; intro i
    fin_cases i <;>
      simp [Perm.mul_apply, reversePerm_apply, pattern3142_apply]
  exact ⟨fun h ↦ hσ.1 (hp1 ▸ hcont pattern2413 h), fun h ↦ hσ.2 (hp2 ▸ hcont pattern3142 h)⟩

private lemma avoidsPattern_directSumPerm {a b k : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    {pat : Perm (Fin k)} (hpat_conn : ∀ r : ℕ, 0 < r → r < k →
      ¬ (∀ i : Fin k, i.val < r ↔ (pat i).val < r))
    (hα : AvoidsPattern α pat) (hβ : AvoidsPattern β pat) :
    AvoidsPattern (directSumPerm α β) pat := by
  intro ⟨φ, hφ⟩
  by_cases hallL : ∀ i : Fin k, (φ i).val < a
  · let φ' : Fin k ↪o Fin a :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(φ i).val, hallL i⟩) fun i j hij ↦ φ.strictMono hij
    apply hα ⟨φ', ?_⟩
    intro i j
    have h1 := hφ i j
    have hfi : φ i = Fin.castAdd b (φ' i) := Fin.ext rfl
    have hfj : φ j = Fin.castAdd b (φ' j) := Fin.ext rfl
    rw [hfi, hfj, directSumPerm_castAdd, directSumPerm_castAdd] at h1
    have hlt : Fin.castAdd b (α (φ' i)) < Fin.castAdd b (α (φ' j)) ↔ α (φ' i) < α (φ' j) := by
      rw [Fin.lt_def, Fin.lt_def]; simp
    exact hlt.symm.trans h1
  · by_cases hallR : ∀ i : Fin k, a ≤ (φ i).val
    · let φ' : Fin k ↪o Fin b :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(φ i).val - a, by have := (φ i).isLt; have := hallR i; omega⟩)
          fun i j hij ↦ by
            have hlt : (φ i).val < (φ j).val := φ.strictMono hij
            have := hallR i; rw [Fin.lt_def]; dsimp; omega
      apply hβ ⟨φ', ?_⟩
      intro i j
      have h1 := hφ i j
      have hfi : φ i = Fin.natAdd a (φ' i) := Fin.ext (by
        have hi := hallR i
        change (φ i).val = a + ((φ i).val - a); omega)
      have hfj : φ j = Fin.natAdd a (φ' j) := Fin.ext (by
        have hj := hallR j
        change (φ j).val = a + ((φ j).val - a); omega)
      rw [hfi, hfj, directSumPerm_natAdd, directSumPerm_natAdd] at h1
      have hlt : Fin.natAdd a (β (φ' i)) < Fin.natAdd a (β (φ' j)) ↔ β (φ' i) < β (φ' j) :=
        Fin.natAdd_lt_natAdd_iff a
      exact hlt.symm.trans h1
    · push Not at hallL hallR
      rcases hallL with ⟨iR, hiR⟩
      rcases hallR with ⟨iL, hiL⟩
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ (φ i).val < a
      let r := S.card
      have hr_pos : 0 < r := Finset.card_pos.mpr ⟨iL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩⟩
      have hr_lt : r < k := by
        have hlt := Finset.card_lt_card (show S ⊂ Finset.univ from
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
            have := Finset.mem_filter.mp (h ▸ Finset.mem_univ iR); omega⟩)
        simpa [r] using hlt
      -- `S` is a downward-closed prefix of `Fin k`, so `i ∈ S ↔ i.val < r`
      have hS_iff : ∀ i : Fin k, i ∈ S ↔ i.val < r := by
        intro i
        have hdown : ∀ x y : Fin k, x < y → y ∈ S → x ∈ S := fun x y hxy hy ↦ by
          have hxy' : (φ x).val < (φ y).val := φ.strictMono hxy
          have hy' : (φ y).val < a := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hxy' hy'⟩
        have hSeq : S = Finset.univ.filter fun x : Fin k ↦ x.val < r := by
          by_contra hne
          have hsub : ∀ x ∈ S, x.val < r := by
            intro x hx
            have hle : (Finset.univ.filter fun y : Fin k ↦ y.val ≤ x.val) ⊆ S := by
              intro y hy
              have hyl : y.val ≤ x.val := (Finset.mem_filter.mp hy).2
              rcases eq_or_lt_of_le hyl with heq | hlt
              · exact (Fin.ext heq) ▸ hx
              · exact hdown y x hlt hx
            have hc := Finset.card_le_card hle
            have hxcard : (Finset.univ.filter fun y : Fin k ↦ y.val ≤ x.val).card = x.val + 1 := by
              rw [← Finset.card_image_of_injective _ Fin.val_injective]
              have himg : (Finset.univ.filter fun y : Fin k ↦ y.val ≤ x.val).image Fin.val =
                  Finset.range (x.val + 1) := by
                ext t
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                exact ⟨fun ⟨y, hy, hyt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, by dsimp; omega, rfl⟩⟩
              rw [himg, Finset.card_range]
            omega
          have hTcard : (Finset.univ.filter fun x : Fin k ↦ x.val < r).card = r := by
            rw [← Finset.card_image_of_injective _ Fin.val_injective]
            have himg : (Finset.univ.filter fun x : Fin k ↦ x.val < r).image Fin.val =
                Finset.range r := by
              ext t
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              exact ⟨fun ⟨y, hy, hyt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
            rw [himg, Finset.card_range]
          exact hne (Finset.eq_of_subset_of_card_le
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub x hx⟩) (by omega))
        rw [hSeq, Finset.mem_filter]; simp
      have hpat_lt : ∀ i j : Fin k, i.val < r → r ≤ j.val → pat i < pat j := by
        intro i j hi hj
        rw [← hφ i j]
        have hiS : (φ i).val < a := (Finset.mem_filter.mp ((hS_iff i).mpr hi)).2
        have hjS : a ≤ (φ j).val := by
          have : j ∉ S := fun h ↦ by have := (hS_iff j).mp h; omega
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
        have hfi : φ i = Fin.castAdd b ⟨(φ i).val, hiS⟩ := Fin.ext rfl
        have hfj : φ j = Fin.natAdd a ⟨(φ j).val - a, by have := (φ j).isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hfi, hfj, directSumPerm_castAdd, directSumPerm_natAdd, Fin.lt_def]
        simp; omega
      apply hpat_conn r hr_pos hr_lt
      intro i
      constructor
      · intro hi
        by_contra hge
        let U := (Finset.univ.filter fun j : Fin k ↦ r ≤ j.val).image pat
        let V := Finset.univ.filter fun y : Fin k ↦ r < y.val
        have hUV : U ⊆ V := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hlt := hpat_lt i j hi (Finset.mem_filter.mp hj).2
          have hltv : (pat i).val < (pat j).val := hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hUc : U.card = k - r := by
          rw [Finset.card_image_of_injective _ pat.injective]
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun j : Fin k ↦ r ≤ j.val).image Fin.val =
              Finset.Ico r k := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨y, hy, hyt⟩ ↦ ⟨by omega, hyt ▸ y.isLt⟩, fun ht ↦ ⟨⟨t, ht.2⟩, ht.1, rfl⟩⟩
          rw [himg, Nat.card_Ico]
        have hVc : V.card = k - (r + 1) := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : V.image Fin.val = Finset.Ico (r + 1) k := by
            ext t; simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            exact ⟨fun ⟨y, hy, hyt⟩ ↦ ⟨by omega, hyt ▸ y.isLt⟩,
              fun ht ↦ ⟨⟨t, ht.2⟩, by dsimp; omega, rfl⟩⟩
          rw [himg, Nat.card_Ico]
        have hle := Finset.card_le_card hUV
        omega
      · intro hpi
        by_contra hge
        let U := (Finset.univ.filter fun j : Fin k ↦ j.val < r).image pat
        let V := Finset.univ.filter fun y : Fin k ↦ y.val < (pat i).val
        have hUV : U ⊆ V := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hlt := hpat_lt j i (Finset.mem_filter.mp hj).2 (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hUc : U.card = r := by
          rw [Finset.card_image_of_injective _ pat.injective]
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : (Finset.univ.filter fun j : Fin k ↦ j.val < r).image Fin.val =
              Finset.range r := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨y, hy, hyt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
          rw [himg, Finset.card_range]
        have hVc : V.card = (pat i).val := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have himg : V.image Fin.val = Finset.range (pat i).val := by
            ext t; simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨y, hy, hyt⟩ ↦ by omega, fun ht ↦ ⟨⟨t, by omega⟩, ht, rfl⟩⟩
          rw [himg, Finset.card_range]
        have hle := Finset.card_le_card hUV
        omega

private lemma isSeparable_directSumPerm {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsSeparable α) (hβ : IsSeparable β) : IsSeparable (directSumPerm α β) := by
  refine ⟨avoidsPattern_directSumPerm ?_ hα.1 hβ.1, avoidsPattern_directSumPerm ?_ hα.2 hβ.2⟩
  · intro r hr0 hr4 h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [pattern2413_apply, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3
    have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr123 with rfl | rfl | rfl <;> simp at h0 h1 h2 h3
  · intro r hr0 hr4 h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [pattern3142_apply, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3
    have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr123 with rfl | rfl | rfl <;> simp at h0 h1 h2 h3

private lemma isSeparable_mul_reversePerm {m : ℕ} {σ : Perm (Fin m)} (hσ : IsSeparable σ) :
    IsSeparable (σ * reversePerm) := by
  have hcont : ∀ {k : ℕ} (pat : Perm (Fin k)),
      ContainsPattern (σ * reversePerm) pat → ContainsPattern σ (pat * reversePerm) := by
    intro k pat ⟨φ, hφ⟩
    let ψ : Fin k ↪o Fin m :=
      OrderEmbedding.ofStrictMono (fun i ↦ Fin.rev (φ (Fin.rev i))) fun a b hab ↦
        Fin.rev_lt_rev.mpr (φ.strictMono (Fin.rev_lt_rev.mpr hab))
    refine ⟨ψ, ?_⟩
    intro a b
    have h1 : σ (ψ a) < σ (ψ b) ↔
        (σ * reversePerm : Perm (Fin m)) (φ (Fin.rev a)) <
          (σ * reversePerm : Perm (Fin m)) (φ (Fin.rev b)) := by
      simp only [Perm.mul_apply, reversePerm_apply]
      rfl
    rw [h1, hφ (Fin.rev a) (Fin.rev b)]
    simp [Perm.mul_apply, reversePerm_apply]
  have hp1 : pattern2413 * reversePerm = pattern3142 := by
    apply Equiv.ext; intro i
    fin_cases i <;>
      simp [Perm.mul_apply, reversePerm_apply, pattern2413_apply, pattern3142_apply]
  have hp2 : pattern3142 * reversePerm = pattern2413 := by
    apply Equiv.ext; intro i
    fin_cases i <;>
      simp [Perm.mul_apply, reversePerm_apply, pattern2413_apply, pattern3142_apply]
  exact ⟨fun h ↦ hσ.2 (hp1 ▸ hcont pattern2413 h), fun h ↦ hσ.1 (hp2 ▸ hcont pattern3142 h)⟩

private lemma isSeparable_skewSumPerm {a b : ℕ} {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsSeparable α) (hβ : IsSeparable β) : IsSeparable (skewSumPerm α β) := by
  have h1 : IsSeparable (directSumPerm (β * reversePerm) (α * reversePerm)) :=
    isSeparable_directSumPerm (isSeparable_mul_reversePerm hβ) (isSeparable_mul_reversePerm hα)
  have h2 : IsSeparable (skewSumPerm α β * reversePerm) := by
    rw [skewSumPerm_mul_reversePerm]
    refine isSeparable_of_orderIso_conj (finCongrOrderIso (Nat.add_comm b a)) (fun x ↦ ?_) h1
    apply Fin.ext
    change ((directSumPerm (β * reversePerm) (α * reversePerm))
      (finCongr (Nat.add_comm b a).symm (finCongr (Nat.add_comm b a) x))).val =
      ((directSumPerm (β * reversePerm) (α * reversePerm)) x).val
    simp
  have h3 := isSeparable_mul_reversePerm h2
  simpa [mul_assoc] using h3

/-- Every Type-`B` tree-separable element embeds as a centrally symmetric `2413`/`3142`-avoiding
permutation in `S_{2n}`. -/
public theorem isCSSeparableB_of_separatingTreeB {n : ℕ} (t : SeparatingTreeB n) :
    IsCSSeparableB t.toPermB := by
  unfold IsCSSeparableB
  induction t with
  | empty =>
    refine ⟨fun ⟨φ, _⟩ ↦ Fin.elim0 (φ 0), fun ⟨φ, _⟩ ↦ Fin.elim0 (φ 0)⟩
  | @direct a b t v hv ih =>
    -- `toCSPerm (directSumB u v)` is order-isomorphic to `((w₀ v w₀) ⊕ toCSPerm u) ⊕ v`
    have hsep : IsSeparable (directSumPerm (directSumPerm (reversePerm * v * reversePerm)
        (toCSPerm t.toPermB)) v) :=
      isSeparable_directSumPerm (isSeparable_directSumPerm (isSeparable_conj_reversePerm hv) ih) hv
    have heq : (b + 2 * a) + b = 2 * (a + b) := by omega
    refine isSeparable_of_orderIso_conj (finCongrOrderIso heq) ?_ hsep
    intro x
    apply Fin.ext
    change (toCSPerm (directSumB t.toPermB v) (finCongr heq x)).val =
      (directSumPerm (directSumPerm (reversePerm * v * reversePerm) (toCSPerm t.toPermB)) v x).val
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left j =>
        have hpos : finCongr heq (Fin.castAdd b (Fin.castAdd (2 * a) j)) =
            idxNeg (Fin.natAdd a (Fin.rev j)) := by
          apply Fin.ext; simp [idxNeg, Fin.val_rev]; omega
        rw [hpos, toCSPerm_apply, toCSFun_idxNeg, directSumB_isNeg_natAdd]
        simp only [Bool.false_eq_true, ↓reduceIte, directSumB_absPerm, directSumPerm_natAdd,
          directSumPerm_castAdd, Perm.mul_apply, reversePerm_apply, idxNeg, Fin.val_natAdd,
          Fin.val_castAdd, Fin.val_rev]
        omega
      | right z =>
        rcases fin_two_mul_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hpos : finCongr heq (Fin.castAdd b (Fin.natAdd b (idxNeg i))) =
              idxNeg (Fin.castAdd b i) := by
            apply Fin.ext; simp [idxNeg]; omega
          rw [hpos, toCSPerm_apply, toCSFun_idxNeg, directSumB_isNeg_castAdd,
            directSumPerm_castAdd, directSumPerm_natAdd, toCSPerm_apply, toCSFun_idxNeg]
          cases hneg : t.toPermB.isNeg i <;>
            simp [directSumB, idxPos, idxNeg] <;> omega
        · have hpos : finCongr heq (Fin.castAdd b (Fin.natAdd b (idxPos i))) =
              idxPos (Fin.castAdd b i) := by
            apply Fin.ext; simp [idxPos]; omega
          rw [hpos, toCSPerm_apply, toCSFun_idxPos, directSumB_isNeg_castAdd,
            directSumPerm_castAdd, directSumPerm_natAdd, toCSPerm_apply, toCSFun_idxPos]
          cases hneg : t.toPermB.isNeg i <;>
            simp [directSumB, idxPos, idxNeg] <;> omega
    | right j =>
      have hpos : finCongr heq (Fin.natAdd (b + 2 * a) j) = idxPos (Fin.natAdd a j) := by
        apply Fin.ext; simp [idxPos]; omega
      rw [hpos, toCSPerm_apply, toCSFun_idxPos, directSumB_isNeg_natAdd, directSumPerm_natAdd]
      simp [directSumB, idxPos]; omega
  | @skew a b t v hv ih =>
    -- `toCSPerm (skewSumB u v)` is order-isomorphic to `(v ⊖ toCSPerm u) ⊖ (w₀ v w₀)`
    have hsep : IsSeparable (skewSumPerm (skewSumPerm v (toCSPerm t.toPermB))
        (reversePerm * v * reversePerm)) :=
      isSeparable_skewSumPerm (isSeparable_skewSumPerm hv ih) (isSeparable_conj_reversePerm hv)
    have heq : (b + 2 * a) + b = 2 * (a + b) := by omega
    refine isSeparable_of_orderIso_conj (finCongrOrderIso heq) ?_ hsep
    intro x
    apply Fin.ext
    change (toCSPerm (skewSumB t.toPermB v) (finCongr heq x)).val =
      (skewSumPerm (skewSumPerm v (toCSPerm t.toPermB)) (reversePerm * v * reversePerm) x).val
    induction x using Fin.addCases with
    | left y =>
      induction y using Fin.addCases with
      | left j =>
        have hpos : finCongr heq (Fin.castAdd b (Fin.castAdd (2 * a) j)) =
            idxNeg (Fin.natAdd a (Fin.rev j)) := by
          apply Fin.ext; simp [idxNeg, Fin.val_rev]; omega
        rw [hpos, toCSPerm_apply, toCSFun_idxNeg, skewSumB_isNeg_natAdd]
        simp only [↓reduceIte, skewSumB_absPerm, directSumPerm_natAdd, skewSumPerm_castAdd,
          Perm.mul_apply, reversePerm_apply, Fin.rev_rev, idxPos, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd]
        omega
      | right z =>
        rcases fin_two_mul_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hpos : finCongr heq (Fin.castAdd b (Fin.natAdd b (idxNeg i))) =
              idxNeg (Fin.castAdd b i) := by
            apply Fin.ext; simp [idxNeg]; omega
          rw [hpos, toCSPerm_apply, toCSFun_idxNeg, skewSumB_isNeg_castAdd,
            skewSumPerm_castAdd, skewSumPerm_natAdd, toCSPerm_apply, toCSFun_idxNeg]
          cases hneg : t.toPermB.isNeg i <;>
            simp [skewSumB, idxPos, idxNeg] <;> omega
        · have hpos : finCongr heq (Fin.castAdd b (Fin.natAdd b (idxPos i))) =
              idxPos (Fin.castAdd b i) := by
            apply Fin.ext; simp [idxPos]; omega
          rw [hpos, toCSPerm_apply, toCSFun_idxPos, skewSumB_isNeg_castAdd,
            skewSumPerm_castAdd, skewSumPerm_natAdd, toCSPerm_apply, toCSFun_idxPos]
          cases hneg : t.toPermB.isNeg i <;>
            simp [skewSumB, idxPos, idxNeg] <;> omega
    | right j =>
      have hpos : finCongr heq (Fin.natAdd (b + 2 * a) j) = idxPos (Fin.natAdd a j) := by
        apply Fin.ext; simp [idxPos]; omega
      rw [hpos, toCSPerm_apply, toCSFun_idxPos, skewSumB_isNeg_natAdd, skewSumPerm_natAdd]
      simp only [↓reduceIte, skewSumB_absPerm, directSumPerm_natAdd, Perm.mul_apply,
        reversePerm_apply, idxNeg, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        Fin.val_rev]
      omega

end WeakBruhat
