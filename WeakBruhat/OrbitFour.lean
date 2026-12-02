/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.SpiralFamily

/-!
# Orbit #4 (`2614753`): Unique Non-Cyclotomic Simple Atom in `S_7` Beyond the `P(-1) ≥ 0` Barrier

Among the 7 simple non-involution, non-rc-involution rank-symmetric orbits in `S_7`, Orbit #4
(`2614753`, 0-based `(1, 5, 0, 3, 6, 4, 2)`) is the **unique non-cyclotomic core**:
$$F(\Lambda_{2614753}, q) = 1 + 3q + 6q^2 + 9q^3 + 10q^4 + 10q^5 + 9q^6 + 6q^7 + 3q^8 + q^9.$$

Remarkably, $F(\Lambda_{2614753}, -1) = 0$ (since $(1+q)$ divides $F$), so the universal
$P(-1) \ge 0$ obstruction of `Hierarchy.lean` is completely **blind** to it! Instead, we kill it
in 3 lines via the **Universal Prime-Degree Cyclotomic Obstruction**
(`prime_le_natDegree_add_one_of_isCyclotomicProduct`):
$$|\Lambda_{2614753}| = F(\Lambda_{2614753}, 1) = 58 = 2 \cdot 29, \quad \text{while } 29 > 9 + 1.$$

Furthermore, we compute $F(\Lambda_{2614753}, q)$ with **zero `native_decide`** and **zero brute
force over `7! = 5040` permutations** via a structural 3-element `insertFin` peeling bijection
directly onto the 5-element lower interval $\Lambda_{3142} \subset \mathfrak{S}_4$:
$$F(\Lambda_{2614753}, q) = [2]_q [5]_q (1 + q + 2q^2 + q^3) + q^5 [2]_q [4]_q,$$
explaining conceptually how peeling heals the non-palindromic `3142` core (`[1, 1, 2, 1]`) into a
rank-symmetric, rank-unimodal, non-cyclotomic polynomial!

Main theorems proved with zero `sorry`, zero `native_decide`, standard axioms only:
* `isSimple_perm2614753`, `not_isSeparable_perm2614753`, `not_involution_perm2614753`,
  `not_rcInvolution_perm2614753`, `not_isSelfDualLowerInterval_perm2614753`.
* `rankGenLower_perm2614753`: exact closed-form polynomial via peeling onto `lowerInterval perm3142`.
* `eval_neg_one_rankGenLower_perm2614753`: `F(Λ_{2614753}, -1) = 0`.
* `not_isCyclotomicProduct_perm2614753`: `¬ IsCyclotomicProduct (rankGenLower perm2614753)` (via `p = 29`).
* `isRankSymmetric_perm2614753`, `isRankSymmetricUnimodal_perm2614753`.
* `exists_simple_nonSelfDual_rankSymmetric_unimodal_not_isCyclotomicProduct_eval_neg_one_zero`:
  flagship existence theorem separating **26(c) ⊊ 26(a)** among simple non-self-dual unimodal
  permutations with `F(-1) = 0`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Explicit definitions of `perm3142` and `perm2614753` -/

/-- Forward map of `3142` in 0-based `Fin 4`: `(2, 0, 3, 1)`. -/
public def fun3142 (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 3 else 1

/-- Inverse map of `3142` in 0-based `Fin 4`: `(1, 3, 0, 2)`. -/
public def inv3142 (v : ℕ) : ℕ :=
  if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 0 else 2

/-- The classical non-separable pattern `3142 ∈ S_4` (`(2, 0, 3, 1)` in 0-based `Fin 4`). -/
public def perm3142 : Perm (Fin 4) where
  toFun i := ⟨fun3142 i.val, by have := i.isLt; unfold fun3142; split_ifs <;> omega⟩
  invFun v := ⟨inv3142 v.val, by have := v.isLt; unfold inv3142; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; change inv3142 (fun3142 i.val) = i.val
    unfold fun3142; split_ifs <;> (unfold inv3142; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt
    ext; change fun3142 (inv3142 v.val) = v.val
    unfold inv3142; split_ifs <;> (unfold fun3142; split_ifs <;> first | contradiction | omega)

/-- Forward map of Orbit #4 `2614753` in 0-based `Fin 7`: `(1, 5, 0, 3, 6, 4, 2)`. -/
public def fun2614753 (i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 5
  else if i = 2 then 0
  else if i = 3 then 3
  else if i = 4 then 6
  else if i = 5 then 4
  else 2

/-- Inverse map of Orbit #4 `2614753` in 0-based `Fin 7`: `(2, 0, 6, 3, 5, 1, 4)`. -/
public def inv2614753 (v : ℕ) : ℕ :=
  if v = 0 then 2
  else if v = 1 then 0
  else if v = 2 then 6
  else if v = 3 then 3
  else if v = 4 then 5
  else if v = 5 then 1
  else 4

/-- Orbit #4 simple non-cyclotomic permutation `2614753 ∈ S_7` (`(1, 5, 0, 3, 6, 4, 2)` in 0-based `Fin 7`). -/
public def perm2614753 : Perm (Fin 7) where
  toFun i := ⟨fun2614753 i.val, by have := i.isLt; unfold fun2614753; split_ifs <;> omega⟩
  invFun v := ⟨inv2614753 v.val, by have := v.isLt; unfold inv2614753; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    ext; change inv2614753 (fun2614753 i.val) = i.val
    unfold fun2614753; split_ifs <;> (unfold inv2614753; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt
    ext; change fun2614753 (inv2614753 v.val) = v.val
    unfold inv2614753; split_ifs <;> (unfold fun2614753; split_ifs <;> first | contradiction | omega)

/-- Pure order-preserving shift `{0, 1, 2, 3} ↪ {3, 4, 5, 6}`: `x ↦ x + 3`. -/
private def liftFourVal (x : Fin 4) : Fin 7 := ⟨x.val + 3, by omega⟩

private lemma liftFourVal_val (x : Fin 4) : (liftFourVal x).val = x.val + 3 := rfl

private lemma liftFourVal_strictMono {x y : Fin 4} :
    liftFourVal x < liftFourVal y ↔ x < y := by
  simp only [Fin.lt_def, liftFourVal_val]; omega

private lemma liftFourVal_injective : Function.Injective liftFourVal := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp only [liftFourVal_val] at this; omega

private lemma exists_liftFourVal_of_ge_three {v : Fin 7} (hv : 3 ≤ v.val) :
    ∃ x : Fin 4, liftFourVal x = v :=
  ⟨⟨v.val - 3, by omega⟩, Fin.ext (by simp [liftFourVal_val]; omega)⟩

private lemma mem_invSet_perm3142 (a b : Fin 4) :
    (a, b) ∈ invSet perm3142 ↔
      (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 3) := by
  rw [mem_invSet_mk]
  fin_cases a <;> fin_cases b <;> decide

private lemma mem_invSet_perm2614753 (a b : Fin 7) :
    (a, b) ∈ invSet perm2614753 ↔
      (a.val = 0 ∧ (b.val = 1 ∨ b.val = 5)) ∨
      (a.val = 2 ∧ 3 ≤ b.val) ∨
      (a.val = 3 ∧ b.val = 5) ∨
      (a.val = 4 ∧ (b.val = 5 ∨ b.val = 6)) := by
  rw [mem_invSet_mk]
  fin_cases a <;> fin_cases b <;> decide

private lemma mem_invSet_perm2614753_liftFourVal (x y : Fin 4) :
    (liftFourVal x, liftFourVal y) ∈ invSet perm2614753 ↔ (x, y) ∈ invSet perm3142 := by
  rw [mem_invSet_perm2614753, mem_invSet_perm3142]
  simp only [liftFourVal_val]
  omega

/-! ## Section 2: Structural properties (simple, non-separable, non-involution, non-rc-involution, non-self-dual) -/

/-- `perm2614753` is a **simple** permutation in `S_7`. -/
public theorem isSimple_perm2614753 : IsSimple perm2614753 := by
  intro i j lo hij hj hlen hblock
  have hlo : lo < 7 := by
    have hbi := (hblock ⟨i, by omega⟩).mp ⟨by dsimp; omega, by dsimp; omega⟩
    have hlt := (perm2614753 ⟨i, by omega⟩).isLt
    omega
  have hi7 : i < 7 := by omega
  have hj7 : j < 7 := by omega
  have hdec : ∀ (a b c : Fin 7),
      a.val < b.val → b.val - a.val + 1 < 7 →
      ¬ ∀ t : Fin 7, (a.val ≤ t.val ∧ t.val ≤ b.val) ↔
        (c.val ≤ (perm2614753 t).val ∧ (perm2614753 t).val ≤ c.val + (b.val - a.val)) := by
    decide
  exact hdec ⟨i, hi7⟩ ⟨j, hj7⟩ ⟨lo, hlo⟩ hij hlen hblock

/-- `perm2614753` is NOT separable (contains `2413` at positions `0, 1, 2, 3`: values `1, 5, 0, 3`). -/
public theorem not_isSeparable_perm2614753 : ¬ IsSeparable perm2614753 := by
  intro hsep
  apply hsep.1
  let f : Fin 4 → Fin 7 := fun a ↦ ⟨a.val, by omega⟩
  have hf_mono : StrictMono f := fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp hab)
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  change (perm2614753 ⟨a.val, by omega⟩).val < (perm2614753 ⟨b.val, by omega⟩).val ↔
    (pattern2413 a).val < (pattern2413 b).val
  fin_cases a <;> fin_cases b <;> decide

/-- `perm2614753` is NOT an involution. -/
public theorem not_involution_perm2614753 : perm2614753⁻¹ ≠ perm2614753 := by
  intro h
  have h0 : perm2614753 (perm2614753 0) = 0 := by
    have := congrArg (fun p : Perm (Fin 7) ↦ p (perm2614753 0)) h
    simpa using this.symm
  exact absurd h0 (by decide)

/-- `perm2614753` is NOT a reverse-complement involution (`π⁻¹ ≠ w₀ * π * w₀`). -/
public theorem not_rcInvolution_perm2614753 :
    perm2614753⁻¹ ≠ reversePerm * perm2614753 * reversePerm := by
  intro h
  have h0 := congrArg (fun p : Perm (Fin 7) ↦ (p ⟨0, by omega⟩).val) h
  change (perm2614753.symm ⟨0, by omega⟩).val =
      (reversePerm (perm2614753 (reversePerm ⟨0, by omega⟩))).val at h0
  rw [reversePerm_apply, Fin.val_rev, reversePerm_apply] at h0
  simp [perm2614753, fun2614753, inv2614753] at h0

/-- `adjValDescentCount perm2614753 = 0`. -/
public lemma adjValDescentCount_perm2614753 : adjValDescentCount perm2614753 = 0 := by
  unfold adjValDescentCount adjValDescentSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rintro ⟨hi2, h1, h2⟩
  have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
  have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
  fin_cases i <;> simp [perm2614753, inv2614753] at h1' h2' hi2

/-- `adjPosDescentCount perm2614753 = 1` (unique triple `i = 4`: values `6 > 4 > 2`). -/
public lemma adjPosDescentCount_perm2614753 : adjPosDescentCount perm2614753 = 1 := by
  rw [adjPosDescentCount_eq]
  have hset : ((Finset.univ : Finset (Fin 7)).filter fun i ↦
      ∃ hi : i.val + 2 < 7,
        perm2614753 ⟨i.val + 1, by omega⟩ < perm2614753 i ∧
        perm2614753 ⟨i.val + 2, hi⟩ < perm2614753 ⟨i.val + 1, by omega⟩) = {⟨4, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> decide
  rw [hset, Finset.card_singleton]

/-- `perm2614753` does NOT have a self-dual lower weak Bruhat interval (`0 ≠ 1`). -/
public theorem not_isSelfDualLowerInterval_perm2614753 :
    ¬ IsSelfDualLowerInterval perm2614753 := by
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  rw [adjValDescentCount_perm2614753, adjPosDescentCount_perm2614753] at heq
  omega

/-! ## Section 3: Exact 5-element characterization of `lowerInterval perm3142` -/

private def v3142_0 : Perm (Fin 4) := 1

private def v3142_1 : Perm (Fin 4) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩

private def v3142_2 : Perm (Fin 4) where
  toFun i := ⟨if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 3 else 1,
    by have := i.isLt; split_ifs <;> omega⟩
  invFun v := ⟨if v.val = 0 then 0 else if v.val = 1 then 3 else if v.val = 2 then 1 else 2,
    by have := v.isLt; split_ifs <;> omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv v := by fin_cases v <;> decide

private def v3142_3 : Perm (Fin 4) where
  toFun i := ⟨if i.val = 0 then 2 else if i.val = 1 then 0 else if i.val = 2 then 1 else 3,
    by have := i.isLt; split_ifs <;> omega⟩
  invFun v := ⟨if v.val = 0 then 1 else if v.val = 1 then 2 else if v.val = 2 then 0 else 3,
    by have := v.isLt; split_ifs <;> omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv v := by fin_cases v <;> decide

private def v3142_4 : Perm (Fin 4) := perm3142

private lemma lowerInterval_perm3142_eq :
    lowerInterval perm3142 = {v3142_0, v3142_1, v3142_2, v3142_3, v3142_4} := by
  ext v
  simp only [mem_lowerInterval, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsub
    have hnot : ∀ a b : Fin 4, a < b → (a, b) ∉ invSet perm3142 → v.symm a < v.symm b := by
      intro a b hab hna
      have hnv : (a, b) ∉ invSet v := fun hv ↦ hna (hsub hv)
      rw [mem_invSet_mk] at hnv
      have hle : v.symm a ≤ v.symm b := not_lt.mp fun hlt ↦ hnv ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle (fun heq ↦ (ne_of_lt hab) (v.symm.injective heq))
    have h01 : v.symm 0 < v.symm 1 := hnot 0 1 (by decide) (by rw [mem_invSet_perm3142]; decide)
    have h03 : v.symm 0 < v.symm 3 := hnot 0 3 (by decide) (by rw [mem_invSet_perm3142]; decide)
    have h23 : v.symm 2 < v.symm 3 := hnot 2 3 (by decide) (by rw [mem_invSet_perm3142]; decide)
    -- Every `v ∈ S_4` with `v⁻¹(0) < v⁻¹(1)`, `v⁻¹(0) < v⁻¹(3)`, `v⁻¹(2) < v⁻¹(3)` is one of the 5 perms!
    have hp0 : (v.symm 0).val = 0 ∨ (v.symm 0).val = 1 := by
      have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h03
      have hne : v.symm 1 ≠ v.symm 3 := fun h ↦ absurd (v.symm.injective h) (by decide)
      have hne' : (v.symm 1).val ≠ (v.symm 3).val := fun h ↦ hne (Fin.ext h)
      omega
    have hfin4 : ∀ (p0 p1 p2 p3 : Fin 4),
        v.symm 0 = p0 → v.symm 1 = p1 → v.symm 2 = p2 → v.symm 3 = p3 →
        p0 < p1 → p0 < p3 → p2 < p3 →
        p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        v = v3142_0 ∨ v = v3142_1 ∨ v = v3142_2 ∨ v = v3142_3 ∨ v = v3142_4 := by
      intro p0 p1 p2 p3 h0 h1 h2 h3 l01 l03 l23 n01 n02 n03 n12 n13 n23
      have hsymm_eq : ∀ w : Perm (Fin 4),
          w.symm 0 = p0 → w.symm 1 = p1 → w.symm 2 = p2 → w.symm 3 = p3 → v = w := by
        intro w w0 w1 w2 w3
        have hsymm : v.symm = w.symm := by
          apply Equiv.Perm.ext; intro x
          fin_cases x
          · exact h0.trans w0.symm
          · exact h1.trans w1.symm
          · exact h2.trans w2.symm
          · exact h3.trans w3.symm
        simpa using congrArg Equiv.symm hsymm
      fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> fin_cases p3
      all_goals first
        | (exfalso; revert l01 l03 l23 n01 n02 n03 n12 n13 n23; decide)
        | exact Or.inl (hsymm_eq v3142_0 (by decide) (by decide) (by decide) (by decide))
        | exact Or.inr (Or.inl (hsymm_eq v3142_1 (by decide) (by decide) (by decide) (by decide)))
        | exact Or.inr (Or.inr (Or.inl (hsymm_eq v3142_2 (by decide) (by decide) (by decide) (by decide))))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (hsymm_eq v3142_3 (by decide) (by decide) (by decide) (by decide)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (hsymm_eq v3142_4 (by decide) (by decide) (by decide) (by decide)))))
    exact hfin4 (v.symm 0) (v.symm 1) (v.symm 2) (v.symm 3) rfl rfl rfl rfl h01 h03 h23
      (fun h ↦ absurd (v.symm.injective h) (by decide))
      (fun h ↦ absurd (v.symm.injective h) (by decide))
      (fun h ↦ absurd (v.symm.injective h) (by decide))
      (fun h ↦ absurd (v.symm.injective h) (by decide))
      (fun h ↦ absurd (v.symm.injective h) (by decide))
      (fun h ↦ absurd (v.symm.injective h) (by decide))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    all_goals
      intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab ⊢
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide

private lemma length_v3142 :
    length v3142_0 = 0 ∧ length v3142_1 = 1 ∧ length v3142_2 = 2 ∧
    length v3142_3 = 2 ∧ length v3142_4 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [← funcInv_perm]; unfold funcInv; decide

private lemma sum_lowerInterval_perm3142 :
    (∑ v ∈ lowerInterval perm3142, (Polynomial.X : Polynomial ℤ) ^ length v) =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [lowerInterval_perm3142_eq]
  have hd01 : v3142_0 ≠ v3142_1 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 1) h) (by decide)
  have hd02 : v3142_0 ≠ v3142_2 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 1) h) (by decide)
  have hd03 : v3142_0 ≠ v3142_3 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd04 : v3142_0 ≠ v3142_4 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd12 : v3142_1 ≠ v3142_2 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 2) h) (by decide)
  have hd13 : v3142_1 ≠ v3142_3 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd14 : v3142_1 ≠ v3142_4 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd23 : v3142_2 ≠ v3142_3 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd24 : v3142_2 ≠ v3142_4 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 0) h) (by decide)
  have hd34 : v3142_3 ≠ v3142_4 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 2) h) (by decide)
  rw [Finset.sum_insert (by simp [hd01, hd02, hd03, hd04]),
      Finset.sum_insert (by simp [hd12, hd13, hd14]),
      Finset.sum_insert (by simp [hd23, hd24]),
      Finset.sum_insert (by simp [hd34]),
      Finset.sum_singleton]
  rcases length_v3142 with ⟨h0, h1, h2, h3, h4⟩
  rw [h0, h1, h2, h3, h4]
  ring

private lemma sum_lowerInterval_perm3142_v0_eq_two :
    (∑ v ∈ (lowerInterval perm3142).filter (fun v ↦ v ⟨0, by omega⟩ = ⟨2, by omega⟩),
        (Polynomial.X : Polynomial ℤ) ^ length v) =
      Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hfilt : (lowerInterval perm3142).filter (fun v ↦ v ⟨0, by omega⟩ = ⟨2, by omega⟩) =
      {v3142_3, v3142_4} := by
    rw [lowerInterval_perm3142_eq]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hv⟩
      · exact absurd hv (by decide)
      · exact absurd hv (by decide)
      · exact absurd hv (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
  rw [hfilt]
  have hd34 : v3142_3 ≠ v3142_4 := fun h ↦ absurd (congrArg (fun p : Perm (Fin 4) ↦ p 2) h) (by decide)
  rw [Finset.sum_pair hd34]
  rcases length_v3142 with ⟨_, _, _, h3, h4⟩
  rw [h3, h4]

/-! ## Section 4: Exact 3-element `insertFin` peeling bijection onto `lowerInterval perm3142` -/

open Classical in
private noncomputable def orbitFourIndexSet :
    Finset (Perm (Fin 4) × Fin 6 × Fin 7) :=
  (lowerInterval perm3142 ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun x ↦
    (x.2.1.val ≤ 1 ∧ 2 ≤ x.2.2.val) ∨
    (x.2.1.val = 2 ∧ x.1 ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ 3 ≤ x.2.2.val)

private lemma rankGenLower_perm2614753_eq_sum :
    rankGenLower perm2614753 =
      ∑ x ∈ orbitFourIndexSet,
        (Polynomial.X : Polynomial ℤ) ^ (length x.1 + x.2.1.val + (x.2.2.val - 2)) := by
  classical
  let T := orbitFourIndexSet
  -- 3-step insertion: `f0 = liftFourVal ∘ v` → `f1 = insertFin 0 1 f0`
  -- → `f2 = insertFin c 0 f1` → `f3 = insertFin j 2 f2`.
  let mkF1 (v : Perm (Fin 4)) : Fin 5 → Fin 7 :=
    insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin 4 ↦ liftFourVal (v p))
  let mkF2 (v : Perm (Fin 4)) (c : Fin 6) : Fin 6 → Fin 7 :=
    insertFin c ⟨0, by omega⟩ (mkF1 v)
  let mkFun (x : Perm (Fin 4) × Fin 6 × Fin 7) : Fin 7 → Fin 7 :=
    insertFin x.2.2 ⟨2, by omega⟩ (mkF2 x.1 x.2.1)
  have hF1_ge1 : ∀ v q, 1 ≤ (mkF1 v q).val := by
    intro v q
    by_cases h : q = ⟨0, by omega⟩
    · rw [h]; simp [mkF1, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]
      change 1 ≤ (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftFourVal (v p))
        ((⟨0, by omega⟩ : Fin 5).succAbove p)).val
      rw [insertFin_apply_succAbove]; simp [liftFourVal_val]
  have hF1_ne2 : ∀ v q, (mkF1 v q).val ≠ 2 := by
    intro v q
    by_cases h : q = ⟨0, by omega⟩
    · rw [h]; simp [mkF1, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]
      change (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftFourVal (v p))
        ((⟨0, by omega⟩ : Fin 5).succAbove p)).val ≠ 2
      rw [insertFin_apply_succAbove]; simp only [liftFourVal_val]; omega
  have hF1_inj : ∀ v, Function.Injective (mkF1 v) := by
    intro v q₁ q₂ h
    by_cases h1 : q₁ = ⟨0, by omega⟩ <;> by_cases h2 : q₂ = ⟨0, by omega⟩
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF1] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; simp [liftFourVal_val] at hv
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF1] at h
      rw [insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; simp [liftFourVal_val] at hv
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF1] at h
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1; exact v.injective (liftFourVal_injective h)
  have hF2_ne2 : ∀ v c q, (mkF2 v c q).val ≠ 2 := by
    intro v c q
    by_cases h : q = c
    · rw [h]; simp [mkF2, insertFin_apply_same]
    · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq h
      rw [← hp]; simp only [mkF2, insertFin_apply_succAbove]; exact hF1_ne2 v p
  have hF2_inj : ∀ v c, Function.Injective (mkF2 v c) := by
    intro v c q₁ q₂ h
    by_cases h1 : q₁ = c <;> by_cases h2 : q₂ = c
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkF2, insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; dsimp only at hv; have := hF1_ge1 v p₂; omega
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkF2, insertFin_apply_same, insertFin_apply_succAbove] at h
      have hv := congrArg Fin.val h; dsimp only at hv; have := hF1_ge1 v p₁; omega
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkF2, insertFin_apply_succAbove] at h
      congr 1; exact hF1_inj v h
  have hmkFun_bij : ∀ x, Function.Bijective (mkFun x) := by
    rintro ⟨v, c, j⟩
    rw [← Finite.injective_iff_bijective]
    intro q₁ q₂ h
    by_cases h1 : q₁ = j <;> by_cases h2 : q₂ = j
    · rw [h1, h2]
    · obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [h1, ← hp₂] at h; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd (congrArg Fin.val h).symm (hF2_ne2 v c p₂)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      rw [h2, ← hp₁] at h; simp only [mkFun, insertFin_apply_same, insertFin_apply_succAbove] at h
      exact absurd (congrArg Fin.val h) (hF2_ne2 v c p₁)
    · obtain ⟨p₁, hp₁⟩ := Fin.exists_succAbove_eq h1
      obtain ⟨p₂, hp₂⟩ := Fin.exists_succAbove_eq h2
      rw [← hp₁, ← hp₂] at h ⊢; simp only [mkFun, insertFin_apply_succAbove] at h
      congr 1; exact hF2_inj v c h
  let mkPerm (x : Perm (Fin 4) × Fin 6 × Fin 7) : Perm (Fin 7) :=
    Equiv.ofBijective (mkFun x) (hmkFun_bij x)
  -- Peeling inverse: remove `2` (at `j`), remove `0` (at `c`), remove `1` (at `0`), shift by `-3`.
  let peel (u : Perm (Fin 7)) : Perm (Fin 4) × Fin 6 × Fin 7 :=
    let j := u.symm ⟨2, by omega⟩
    let f2 := removeFin j (u : Fin 7 → Fin 7)
    let c := if h : ∃ q, f2 q = ⟨0, by omega⟩ then h.choose else ⟨0, by omega⟩
    let f1 := removeFin c f2
    let f0 := removeFin ⟨0, by omega⟩ f1
    let g : Fin 4 → Fin 4 := fun p ↦
      if h : ∃ x : Fin 4, liftFourVal x = f0 p then h.choose else ⟨0, by omega⟩
    let v : Perm (Fin 4) := if hb : Function.Bijective g then Equiv.ofBijective g hb else 1
    (v, c, j)
  have hpeel_spec : ∀ u : Perm (Fin 7),
      (∀ q : Fin 6, removeFin (u.symm ⟨2, by omega⟩) (u : Fin 7 → Fin 7) q = ⟨0, by omega⟩ →
        removeFin q (removeFin (u.symm ⟨2, by omega⟩) (u : Fin 7 → Fin 7)) ⟨0, by omega⟩ = ⟨1, by omega⟩) →
      let x := peel u
      x.2.2 = u.symm ⟨2, by omega⟩ ∧
      x.2.2.succAbove x.2.1 = u.symm ⟨0, by omega⟩ ∧
      x.2.2.succAbove (x.2.1.succAbove ⟨0, by omega⟩) = u.symm ⟨1, by omega⟩ ∧
      ∀ p : Fin 4, liftFourVal (x.1 p) =
        u (x.2.2.succAbove (x.2.1.succAbove ((⟨0, by omega⟩ : Fin 5).succAbove p))) := by
    intro u h1pos
    set j := u.symm ⟨2, by omega⟩
    set f2 := removeFin j (u : Fin 7 → Fin 7)
    have h0_ex : ∃ q : Fin 6, f2 q = ⟨0, by omega⟩ := by
      have hne : u.symm ⟨0, by omega⟩ ≠ j := fun h ↦ absurd (u.symm.injective h) (by decide)
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
      exact ⟨q, by simp [f2, removeFin, hq]⟩
    set c := if h : ∃ q, f2 q = ⟨0, by omega⟩ then h.choose else ⟨0, by omega⟩
    have hc_val : f2 c = ⟨0, by omega⟩ := by simp only [c, h0_ex, ↓reduceDIte]; exact h0_ex.choose_spec
    have hc_eq : j.succAbove c = u.symm ⟨0, by omega⟩ := by
      apply u.injective; rw [u.apply_symm_apply]; exact hc_val
    set f1 := removeFin c f2
    have h1_val : f1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := h1pos c hc_val
    have h1_eq : j.succAbove (c.succAbove ⟨0, by omega⟩) = u.symm ⟨1, by omega⟩ := by
      apply u.injective; rw [u.apply_symm_apply]; exact h1_val
    set f0 := removeFin ⟨0, by omega⟩ f1
    have hf0_ge3 : ∀ p : Fin 4, 3 ≤ (f0 p).val := by
      intro p
      have hp2 : f0 p ≠ ⟨2, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        exact Fin.succAbove_ne j _ this
      have hp0 : f0 p ≠ ⟨0, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        rw [← hc_eq] at this
        exact Fin.succAbove_ne c _ (Fin.succAbove_right_injective this)
      have hp1 : f0 p ≠ ⟨1, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        rw [← h1_eq] at this
        exact Fin.succAbove_ne ⟨0, by omega⟩ _
          (Fin.succAbove_right_injective (Fin.succAbove_right_injective this))
      have hne0 : (f0 p).val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
      have hne1 : (f0 p).val ≠ 1 := fun h ↦ hp1 (Fin.ext h)
      have hne2 : (f0 p).val ≠ 2 := fun h ↦ hp2 (Fin.ext h)
      omega
    set g : Fin 4 → Fin 4 := fun p ↦
      if h : ∃ x : Fin 4, liftFourVal x = f0 p then h.choose else ⟨0, by omega⟩
    have hg_lift : ∀ p : Fin 4, liftFourVal (g p) = f0 p := by
      intro p
      have hex := exists_liftFourVal_of_ge_three (hf0_ge3 p)
      simp only [g, hex, ↓reduceDIte]; exact hex.choose_spec
    have hg_bij : Function.Bijective g := by
      rw [← Finite.injective_iff_bijective]
      intro p₁ p₂ h
      have h1' : f0 p₁ = f0 p₂ := by rw [← hg_lift p₁, ← hg_lift p₂, h]
      exact Fin.succAbove_right_injective (Fin.succAbove_right_injective
        (Fin.succAbove_right_injective (u.injective h1')))
    refine ⟨rfl, hc_eq, h1_eq, fun p ↦ ?_⟩
    change liftFourVal ((if hb : Function.Bijective g then Equiv.ofBijective g hb else 1) p) = f0 p
    simp only [hg_bij, ↓reduceDIte]
    exact hg_lift p
  -- Every `u ∈ lowerInterval perm2614753` satisfies `f1 0 = 1`!
  have hh1pos_of_low : ∀ u ∈ lowerInterval perm2614753,
      ∀ q : Fin 6, removeFin (u.symm ⟨2, by omega⟩) (u : Fin 7 → Fin 7) q = ⟨0, by omega⟩ →
        removeFin q (removeFin (u.symm ⟨2, by omega⟩) (u : Fin 7 → Fin 7)) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    intro u hu q hq0
    have hsub : invSet u ⊆ invSet perm2614753 := mem_lowerInterval.mp hu
    set j := u.symm ⟨2, by omega⟩
    have hq_eq : j.succAbove q = u.symm ⟨0, by omega⟩ := by
      apply u.injective; rw [u.apply_symm_apply]; exact hq0
    have h1_ne_j : u.symm ⟨1, by omega⟩ ≠ j := by
      intro h; have := congrArg Fin.val (u.symm.injective h); dsimp at this; omega
    obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq h1_ne_j
    have hq1_ne : q1 ≠ q := by
      intro h; rw [h, hq_eq] at hq1; have := congrArg Fin.val (u.symm.injective hq1); dsimp at this; omega
    obtain ⟨r1, hr1⟩ := Fin.exists_succAbove_eq hq1_ne
    have hr1_zero : r1 = ⟨0, by omega⟩ := by
      by_contra hne
      have hlt0 : (⟨0, by omega⟩ : Fin 5) < r1 := Fin.lt_def.mpr (by
        have : r1.val ≠ 0 := fun h ↦ hne (Fin.ext h); dsimp; omega)
      set b := u (j.succAbove (q.succAbove ⟨0, by omega⟩))
      have hb_ne2 : b ≠ ⟨2, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        exact Fin.succAbove_ne j _ this
      have hb_ne0 : b ≠ ⟨0, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        rw [← hq_eq] at this; exact Fin.succAbove_ne q _ (Fin.succAbove_right_injective this)
      have hb_ne1 : b ≠ ⟨1, by omega⟩ := by
        intro h; have := u.injective (h.trans (u.apply_symm_apply _).symm)
        rw [← hq1, ← hr1] at this
        have := Fin.succAbove_right_injective (Fin.succAbove_right_injective this)
        exact hne this.symm
      have hb_ge3 : (⟨1, by omega⟩ : Fin 7) < b := Fin.lt_def.mpr (by
        have h0 : b.val ≠ 0 := fun h ↦ hb_ne0 (Fin.ext h)
        have h1 : b.val ≠ 1 := fun h ↦ hb_ne1 (Fin.ext h)
        have h2 : b.val ≠ 2 := fun h ↦ hb_ne2 (Fin.ext h); dsimp; omega)
      have hnot_inv : (⟨1, by omega⟩, b) ∉ invSet perm2614753 := by
        rw [mem_invSet_perm2614753]; dsimp; omega
      have hnot_u : (⟨1, by omega⟩, b) ∉ invSet u := fun h ↦ hnot_inv (hsub h)
      rw [mem_invSet_mk] at hnot_u
      have h1b : u.symm ⟨1, by omega⟩ < u.symm b :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ hnot_u ⟨hb_ge3, h⟩)
          (fun h ↦ absurd (u.symm.injective h) (ne_of_lt hb_ge3))
      rw [← hq1, ← hr1, u.symm_apply_apply] at h1b
      exact lt_asymm hlt0 (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp h1b))
    change u (j.succAbove (q.succAbove ⟨0, by omega⟩)) = ⟨1, by omega⟩
    rw [← hr1_zero, hr1, hq1, u.apply_symm_apply]
  -- Exact uniform weight formula for `mkPerm x` when `x ∈ T`!
  have hmkPerm_length : ∀ x ∈ T,
      length (mkPerm x) = length x.1 + x.2.1.val + (x.2.2.val - 2) := by
    rintro ⟨v, c, j⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨_, hcond⟩
    dsimp only at hcond ⊢
    have hc_le2 : c.val ≤ 2 := by rcases hcond with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
    have hj_ge2 : 2 ≤ j.val := by rcases hcond with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    rw [← funcInv_perm (mkPerm (v, c, j))]
    change funcInv (insertFin j ⟨2, by omega⟩ (insertFin c ⟨0, by omega⟩
      (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin 4 ↦ liftFourVal (v p))))) = _
    rw [funcInv_insertFin, funcInv_insertFin, funcInv_insertFin]
    have h0 : funcInv (fun p : Fin 4 ↦ liftFourVal (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      exact congrArg Finset.card (by ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftFourVal_strictMono])
    -- Step 1 (`insertFin 0 1`): all elements of `liftFourVal ∘ v` are `≥ 3 > 1`, so `+ 0`!
    have h1a : ((Finset.univ : Finset (Fin 4)).filter fun p ↦
        p.val < (⟨0, by omega⟩ : Fin 5).val ∧ ⟨1, by omega⟩ < liftFourVal (v p)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ h; dsimp at h; omega
    have h1b : ((Finset.univ : Finset (Fin 4)).filter fun p ↦
        (⟨0, by omega⟩ : Fin 5).val ≤ p.val ∧ liftFourVal (v p) < ⟨1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; have := Fin.lt_def.mp h.2; simp [liftFourVal_val] at this
    -- Step 2 (`insertFin c 0` into `mkF1 v`): all `c.val` elements before `c` are `≥ 1 > 0`, none after `< 0` → `+ c.val`!
    have h2a : ((Finset.univ : Finset (Fin 5)).filter fun q ↦
        q.val < c.val ∧ ⟨0, by omega⟩ < mkF1 v q).card = c.val := by
      calc _ = (Finset.range c.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha,
                Fin.lt_def.mpr (by have := hF1_ge1 v ⟨a, by omega⟩; dsimp; omega)⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = c.val := Finset.card_range _
    have h2b : ((Finset.univ : Finset (Fin 5)).filter fun q ↦
        c.val ≤ q.val ∧ mkF1 v q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ h; have := Fin.lt_def.mp h.2; dsimp at this; omega
    -- Step 3 (`insertFin j 2` into `mkF2 v c`):
    -- Elements of `mkF2 v c` with value `< 2` are `{c, c.succAbove 0}` (values `0, 1`), BOTH `< j`!
    let q1 : Fin 6 := c.succAbove ⟨0, by omega⟩
    have hc_lt_j : c.val < j.val := by rcases hcond with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hq1_lt_j : q1.val < j.val := by
      have : q1.val ≤ 1 := by simp only [q1, Fin.succAbove]; split_ifs <;> simp
      omega
    have hF2_lt2_iff : ∀ q : Fin 6, mkF2 v c q < ⟨2, by omega⟩ ↔ q = c ∨ q = q1 := by
      intro q
      constructor
      · intro hlt
        by_cases hqc : q = c
        · exact Or.inl hqc
        · right
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqc
          rw [← hr] at hlt ⊢
          simp only [mkF2, insertFin_apply_succAbove] at hlt
          by_cases hr0 : r = ⟨0, by omega⟩
          · rw [hr0]
          · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hr0
            rw [← hp] at hlt
            change insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftFourVal (v p))
              ((⟨0, by omega⟩ : Fin 5).succAbove p) < ⟨2, by omega⟩ at hlt
            rw [insertFin_apply_succAbove] at hlt
            have := Fin.lt_def.mp hlt; simp [liftFourVal_val] at this
      · rintro (rfl | rfl)
        · simp only [mkF2, insertFin_apply_same]; exact Fin.lt_def.mpr (by simp)
        · simp only [mkF2, q1, insertFin_apply_succAbove, mkF1, insertFin_apply_same]
          exact Fin.lt_def.mpr (by simp)
    have h3b : ((Finset.univ : Finset (Fin 6)).filter fun q ↦
        j.val ≤ q.val ∧ mkF2 v c q < ⟨2, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hjq, hlt⟩
      rcases (hF2_lt2_iff q).mp hlt with rfl | rfl <;> omega
    have h3a : ((Finset.univ : Finset (Fin 6)).filter fun q ↦
        q.val < j.val ∧ ⟨2, by omega⟩ < mkF2 v c q).card = j.val - 2 := by
      let S := (Finset.univ : Finset (Fin 6)).filter fun q ↦ q.val < j.val
      have hScard : S.card = j.val := by
        calc S.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have hsub2 : ({c, q1} : Finset (Fin 6)) ⊆ S := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hne_cq1 : c ≠ q1 := (Fin.succAbove_ne c _).symm
      have hcard2 : ({c, q1} : Finset (Fin 6)).card = 2 := Finset.card_pair hne_cq1
      have hfilt_eq : ((Finset.univ : Finset (Fin 6)).filter fun q ↦
          q.val < j.val ∧ ⟨2, by omega⟩ < mkF2 v c q) = S \ {c, q1} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hqj, hgt⟩
          refine ⟨hqj, fun hmem ↦ lt_asymm hgt ((hF2_lt2_iff q).mpr hmem)⟩
        · rintro ⟨hqj, hnot⟩
          refine ⟨hqj, ?_⟩
          have hne2 := hF2_ne2 v c q
          have hnotlt : ¬ mkF2 v c q < ⟨2, by omega⟩ := fun hlt ↦ hnot ((hF2_lt2_iff q).mp hlt)
          exact Fin.lt_def.mpr (by rw [Fin.lt_def] at hnotlt; dsimp at hnotlt ⊢; omega)
      rw [hfilt_eq, Finset.card_sdiff_of_subset hsub2, hScard, hcard2]
    rw [h0, h1a, h1b, h2a, h2b, h3a, h3b]; omega
  -- `peel` maps `lowerInterval perm2614753` into `T`!
  have hpeel_mem : ∀ u ∈ lowerInterval perm2614753, peel u ∈ T := by
    intro u hu
    have hsub : invSet u ⊆ invSet perm2614753 := mem_lowerInterval.mp hu
    have hnot_inv : ∀ a b : Fin 7, a < b → (a, b) ∉ invSet perm2614753 → u.symm a < u.symm b := by
      intro a b hab hna
      have hnot_u : (a, b) ∉ invSet u := fun h ↦ hna (hsub h)
      rw [mem_invSet_mk] at hnot_u
      exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩)
        (fun h ↦ (ne_of_lt hab) (u.symm.injective h))
    set v := (peel u).1
    set c := (peel u).2.1
    set j := (peel u).2.2
    rcases hpeel_spec u (hh1pos_of_low u hu) with ⟨hj_eq, hc_eq, h1_eq, hv_eq⟩
    have hsymmLift : ∀ x : Fin 4, u.symm (liftFourVal x) =
        j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm x))) := by
      intro x; apply u.injective; rw [u.apply_symm_apply, ← hv_eq (v.symm x), v.apply_symm_apply]
    have hv_low : v ∈ lowerInterval perm3142 := by
      rw [mem_lowerInterval]; intro ⟨x, y⟩ hxy
      rw [← mem_invSet_perm2614753_liftFourVal]; apply hsub
      rw [mem_invSet_mk] at hxy ⊢
      refine ⟨liftFourVal_strictMono.mpr hxy.1, ?_⟩
      rw [hsymmLift x, hsymmLift y]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
        (Fin.succAbove_lt_succAbove_iff.mpr hxy.2))
    -- `(0, 2), (1, 2) ∉ invSet perm2614753` → `pos(0), pos(1) < j` → `2 ≤ j.val` (and `c.val < j.val`)!
    have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
      hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (by rw [mem_invSet_perm2614753]; dsimp; omega)
    have h12 : u.symm ⟨1, by omega⟩ < u.symm ⟨2, by omega⟩ :=
      hnot_inv ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (by rw [mem_invSet_perm2614753]; dsimp; omega)
    rw [← hc_eq, ← hj_eq] at h02
    rw [← h1_eq, ← hj_eq] at h12
    have hcj : c.val < j.val := (succAbove_lt_iff j c).mp h02
    have h1j : (c.succAbove ⟨0, by omega⟩).val < j.val := (succAbove_lt_iff j _).mp h12
    have hj_ge2 : 2 ≤ j.val := by
      by_cases hc0 : c.val = 0
      · have : (c.succAbove ⟨0, by omega⟩).val = 1 := by
          have hc' : c = ⟨0, by omega⟩ := Fin.ext hc0
          rw [hc']; simp [Fin.succAbove]
        omega
      · omega
    -- `(0, 3), (0, 4), (0, 6) ∉ invSet perm2614753`, so only `1` and `5` (`liftFourVal 2`) can precede `0`!
    have h0core : ∀ x : Fin 4, x.val ≠ 2 → c.val ≤ ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm x)).val := by
      intro x hx2
      have h0x : u.symm ⟨0, by omega⟩ < u.symm (liftFourVal x) := by
        apply hnot_inv ⟨0, by omega⟩ (liftFourVal x) (Fin.lt_def.mpr (by simp [liftFourVal_val]))
        rw [mem_invSet_perm2614753]; simp only [liftFourVal_val]; omega
      rw [← hc_eq, hsymmLift x] at h0x
      exact (lt_succAbove_iff c _).mp (Fin.succAbove_lt_succAbove_iff.mp h0x)
    have hcond : (c.val ≤ 1 ∧ 2 ≤ j.val) ∨ (c.val = 2 ∧ v ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ 3 ≤ j.val) := by
      by_cases hc1 : c.val ≤ 1
      · exact Or.inl ⟨hc1, hj_ge2⟩
      · right
        -- Since `c.val ≥ 2`, `v 0` MUST be `2` (otherwise `v.symm (v 0) = 0` gives `c.val ≤ 1`!)
        have hv0 : v ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
          by_contra hne
          have hne' : (v ⟨0, by omega⟩).val ≠ 2 := fun h ↦ hne (Fin.ext h)
          have hb := h0core (v ⟨0, by omega⟩) hne'
          rw [v.symm_apply_apply] at hb
          have hval : ((⟨0, by omega⟩ : Fin 5).succAbove (⟨0, by omega⟩ : Fin 4)).val = 1 := by
            simp [Fin.succAbove]
          omega
        -- And `v 1` ≠ `2` (since `v 0 = 2`), so `v.symm (v 1) = 1` gives `c.val ≤ 2`!
        have hv1_ne2 : (v ⟨1, by omega⟩).val ≠ 2 := by
          intro h; have := congrArg Fin.val (v.injective ((Fin.ext h).trans hv0.symm)); dsimp at this; omega
        have hb1 := h0core (v ⟨1, by omega⟩) hv1_ne2
        rw [v.symm_apply_apply] at hb1
        have hval1 : ((⟨0, by omega⟩ : Fin 5).succAbove (⟨1, by omega⟩ : Fin 4)).val = 2 := by
          simp [Fin.succAbove]
        exact ⟨by omega, hv0, by omega⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcond⟩
  have hleft_inv : ∀ u ∈ lowerInterval perm2614753, mkPerm (peel u) = u := by
    intro u hu
    rcases hpeel_spec u (hh1pos_of_low u hu) with ⟨hj_eq, hc_eq, h1_eq, hv_eq⟩
    apply Equiv.Perm.ext; intro p
    change insertFin (peel u).2.2 ⟨2, by omega⟩ (mkF2 (peel u).1 (peel u).2.1) p = u p
    by_cases hp : p = (peel u).2.2
    · rw [hp, insertFin_apply_same, hj_eq, u.apply_symm_apply]
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hp
      rw [← hq, insertFin_apply_succAbove]
      by_cases hqc : q = (peel u).2.1
      · rw [hqc]; simp only [mkF2, insertFin_apply_same]; rw [hc_eq, u.apply_symm_apply]
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hqc
        rw [← hr]; simp only [mkF2, insertFin_apply_succAbove]
        by_cases hr0 : r = ⟨0, by omega⟩
        · rw [hr0]; simp only [mkF1, insertFin_apply_same]; rw [h1_eq, u.apply_symm_apply]
        · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hr0
          rw [← hs]; change insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p ↦ liftFourVal ((peel u).1 p))
            ((⟨0, by omega⟩ : Fin 5).succAbove s) = _
          rw [insertFin_apply_succAbove]; exact hv_eq s
  -- Biject `lowerInterval perm2614753` with `T`!
  rw [rankGenLower]
  refine Finset.sum_nbij' peel mkPerm hpeel_mem ?_ hleft_inv ?_ ?_
  · -- `mkPerm` maps `T` into `lowerInterval perm2614753`
    rintro ⟨v, c, j⟩ hx
    rcases Finset.mem_filter.mp hx with ⟨hx_mem, hcond⟩
    dsimp only at hcond
    have hv_low : v ∈ lowerInterval perm3142 := (Finset.mem_product.mp hx_mem).1
    have hv_sub : invSet v ⊆ invSet perm3142 := mem_lowerInterval.mp hv_low
    rw [mem_lowerInterval]
    intro ⟨a, b⟩ hab
    rw [mem_invSet_mk] at hab
    have hsymm2 : (mkPerm (v, c, j)).symm ⟨2, by omega⟩ = j := by
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change ⟨2, by omega⟩ = mkFun (v, c, j) j
      simp [mkFun, insertFin_apply_same]
    have hsymm0 : (mkPerm (v, c, j)).symm ⟨0, by omega⟩ = j.succAbove c := by
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change ⟨0, by omega⟩ = mkFun (v, c, j) (j.succAbove c)
      simp [mkFun, mkF2, insertFin_apply_succAbove, insertFin_apply_same]
    have hsymm1 : (mkPerm (v, c, j)).symm ⟨1, by omega⟩ = j.succAbove (c.succAbove ⟨0, by omega⟩) := by
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change ⟨1, by omega⟩ = insertFin j ⟨2, by omega⟩ (insertFin c ⟨0, by omega⟩ (mkF1 v))
        (j.succAbove (c.succAbove ⟨0, by omega⟩))
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove]
      exact (insertFin_apply_same _ _ _).symm
    have hsymmLift : ∀ x : Fin 4,
        (mkPerm (v, c, j)).symm (liftFourVal x) =
          j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm x))) := by
      intro x
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change liftFourVal x = insertFin j ⟨2, by omega⟩ (insertFin c ⟨0, by omega⟩
        (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin 4 ↦ liftFourVal (v p))))
        (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm x))))
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove,
        v.apply_symm_apply]
    have hpos0_lt_2 : (mkPerm (v, c, j)).symm ⟨0, by omega⟩ < (mkPerm (v, c, j)).symm ⟨2, by omega⟩ := by
      rw [hsymm0, hsymm2]; apply (succAbove_lt_iff j c).mpr
      rcases hcond with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hpos1_lt_2 : (mkPerm (v, c, j)).symm ⟨1, by omega⟩ < (mkPerm (v, c, j)).symm ⟨2, by omega⟩ := by
      rw [hsymm1, hsymm2]; apply (succAbove_lt_iff j _).mpr
      have : (c.succAbove ⟨0, by omega⟩).val ≤ 1 := by simp only [Fin.succAbove]; split_ifs <;> simp
      rcases hcond with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have hpos1_lt_core : ∀ x : Fin 4,
        (mkPerm (v, c, j)).symm ⟨1, by omega⟩ < (mkPerm (v, c, j)).symm (liftFourVal x) := by
      intro x; rw [hsymm1, hsymmLift]
      exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr
        ((lt_succAbove_iff _ _).mpr (by dsimp; omega)))
    have hlt := Fin.lt_def.mp hab.1
    rw [mem_invSet_perm2614753]
    by_cases ha0 : a.val = 0
    · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      by_cases hb1 : b.val = 1
      · exact Or.inl ⟨ha0, Or.inl hb1⟩
      · by_cases hb2 : b.val = 2
        · have hb' : b = ⟨2, by omega⟩ := Fin.ext hb2
          rw [ha', hb'] at hab
          exact absurd hab.2 (lt_asymm hpos0_lt_2)
        · obtain ⟨y, hy⟩ := exists_liftFourVal_of_ge_three (v := b) (by omega)
          rw [ha', ← hy, hsymm0, hsymmLift] at hab
          have hc_gt : ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm y)).val < c.val :=
            (succAbove_lt_iff c _).mp (Fin.succAbove_lt_succAbove_iff.mp hab.2)
          have hval : ((⟨0, by omega⟩ : Fin 5).succAbove (v.symm y)).val = (v.symm y).val + 1 := by
            simp [Fin.succAbove]
          rcases hcond with ⟨hc1, _⟩ | ⟨hc2, hv0, _⟩
          · omega
          · have hvy0 : v.symm y = ⟨0, by omega⟩ := Fin.ext (by omega)
            have hy2 : y = ⟨2, by omega⟩ := by
              rw [← v.apply_symm_apply y, hvy0, hv0]
            have hb5 : b.val = 5 := by rw [← hy, hy2]; rfl
            exact Or.inl ⟨ha0, Or.inr hb5⟩
    · by_cases ha1 : a.val = 1
      · have ha' : a = ⟨1, by omega⟩ := Fin.ext ha1
        by_cases hb2 : b.val = 2
        · have hb' : b = ⟨2, by omega⟩ := Fin.ext hb2
          rw [ha', hb'] at hab
          exact absurd hab.2 (lt_asymm hpos1_lt_2)
        · obtain ⟨y, hy⟩ := exists_liftFourVal_of_ge_three (v := b) (by omega)
          rw [ha', ← hy] at hab
          exact absurd hab.2 (lt_asymm (hpos1_lt_core y))
      · by_cases ha2 : a.val = 2
        · exact Or.inr (Or.inl ⟨ha2, by omega⟩)
        · obtain ⟨x, hx⟩ := exists_liftFourVal_of_ge_three (v := a) (by omega)
          obtain ⟨y, hy⟩ := exists_liftFourVal_of_ge_three (v := b) (by omega)
          rw [← hx, ← hy] at hab ⊢
          have hxy : (x, y) ∈ invSet v := by
            rw [mem_invSet_mk]
            refine ⟨liftFourVal_strictMono.mp hab.1, ?_⟩
            rw [hsymmLift x, hsymmLift y] at hab
            exact Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp
              (Fin.succAbove_lt_succAbove_iff.mp hab.2))
          have hmem := (mem_invSet_perm2614753_liftFourVal x y).mpr (hv_sub hxy)
          exact (mem_invSet_perm2614753 _ _).mp hmem
  · -- right inverse: `peel (mkPerm x) = x` for `x ∈ T`
    rintro ⟨v, c, j⟩ _
    have hsymm2 : (mkPerm (v, c, j)).symm ⟨2, by omega⟩ = j := by
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change ⟨2, by omega⟩ = mkFun (v, c, j) j
      simp [mkFun, insertFin_apply_same]
    have hsymm0 : (mkPerm (v, c, j)).symm ⟨0, by omega⟩ = j.succAbove c := by
      apply (mkPerm (v, c, j)).injective
      rw [(mkPerm (v, c, j)).apply_symm_apply]
      change ⟨0, by omega⟩ = mkFun (v, c, j) (j.succAbove c)
      simp [mkFun, mkF2, insertFin_apply_succAbove, insertFin_apply_same]
    have h1pos : ∀ q : Fin 6,
        removeFin ((mkPerm (v, c, j)).symm ⟨2, by omega⟩) (mkPerm (v, c, j) : Fin 7 → Fin 7) q = ⟨0, by omega⟩ →
          removeFin q (removeFin ((mkPerm (v, c, j)).symm ⟨2, by omega⟩) (mkPerm (v, c, j) : Fin 7 → Fin 7))
            ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      intro q hq0
      rw [hsymm2] at hq0 ⊢
      have hf2 : removeFin j (mkPerm (v, c, j) : Fin 7 → Fin 7) = mkF2 v c :=
        removeFin_insertFin j ⟨2, by omega⟩ (mkF2 v c)
      rw [hf2] at hq0 ⊢
      have hqc : q = c := hF2_inj v c (hq0.trans (insertFin_apply_same c ⟨0, by omega⟩ (mkF1 v)).symm)
      rw [hqc, removeFin_insertFin]
      exact insertFin_apply_same _ _ _
    rcases hpeel_spec (mkPerm (v, c, j)) h1pos with ⟨hj', hc', _, hv'⟩
    rw [hsymm2] at hj'
    rw [hj', hsymm0] at hc'
    have hc'' : (peel (mkPerm (v, c, j))).2.1 = c := Fin.succAbove_right_injective hc'
    have hv'' : (peel (mkPerm (v, c, j))).1 = v := by
      apply Equiv.Perm.ext; intro p
      have h1 := hv' p
      rw [hj', hc''] at h1
      change liftFourVal ((peel (mkPerm (v, c, j))).1 p) =
        insertFin j ⟨2, by omega⟩ (insertFin c ⟨0, by omega⟩
          (insertFin ⟨0, by omega⟩ ⟨1, by omega⟩ (fun p : Fin 4 ↦ liftFourVal (v p))))
          (j.succAbove (c.succAbove ((⟨0, by omega⟩ : Fin 5).succAbove p))) at h1
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove, insertFin_apply_succAbove] at h1
      exact liftFourVal_injective h1
    exact Prod.ext hv'' (Prod.ext hc'' hj')
  · -- weight match
    intro u hu
    conv_lhs => rw [← hleft_inv u hu]
    rw [hmkPerm_length (peel u) (hpeel_mem u hu)]

/-! ## Section 5: Exact closed-form polynomial, `F(-1) = 0`, non-cyclotomicity (`p = 29`), and unimodality -/

/-- Exact closed-form rank generating polynomial of Orbit #4 `perm2614753`:
$$F(\Lambda_{2614753}, q) = 1 + 3q + 6q^2 + 9q^3 + 10q^4 + 10q^5 + 9q^6 + 6q^7 + 3q^8 + q^9.$$ -/
public theorem rankGenLower_perm2614753 :
    rankGenLower perm2614753 =
      1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 + 9 * Polynomial.X ^ 3 +
      10 * Polynomial.X ^ 4 + 10 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 6 +
      6 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  classical
  rw [rankGenLower_perm2614753_eq_sum]
  -- Split `orbitFourIndexSet` into `T1` (`c ≤ 1, j ≥ 2`) and `T2` (`c = 2, v 0 = 2, j ≥ 3`):
  let T1 := (lowerInterval perm3142 ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
    fun x : Perm (Fin 4) × Fin 6 × Fin 7 ↦ x.2.1.val ≤ 1 ∧ 2 ≤ x.2.2.val
  let T2 := (lowerInterval perm3142 ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
    fun x : Perm (Fin 4) × Fin 6 × Fin 7 ↦
      x.2.1.val = 2 ∧ x.1 ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ 3 ≤ x.2.2.val
  have hsplit : orbitFourIndexSet = T1 ∪ T2 := by
    ext x
    simp only [orbitFourIndexSet, T1, T2, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2.1
    have h2 := (Finset.mem_filter.mp hx2).2.1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Evaluate `T1` sum = `(1 + X + 2X^2 + X^3) * (1 + X) * (1 + X + X^2 + X^3 + X^4)`:
  have hT1 :
      (∑ x ∈ T1, (Polynomial.X : Polynomial ℤ) ^ (length x.1 + x.2.1.val + (x.2.2.val - 2))) =
        (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3) *
        (1 + Polynomial.X) *
        (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
    have hT1_prod : T1 = lowerInterval perm3142 ×ˢ
        (((Finset.univ : Finset (Fin 6)).filter fun c ↦ c.val ≤ 1) ×ˢ
         ((Finset.univ : Finset (Fin 7)).filter fun j ↦ 2 ≤ j.val)) := by
      ext ⟨v, c, j⟩
      simp only [T1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      tauto
    rw [hT1_prod]; simp_rw [Finset.sum_product]
    have hC1 : (∑ c ∈ (Finset.univ : Finset (Fin 6)).filter (fun c ↦ c.val ≤ 1),
        (Polynomial.X : Polynomial ℤ) ^ c.val) = 1 + Polynomial.X := by
      have hset : ((Finset.univ : Finset (Fin 6)).filter fun c ↦ c.val ≤ 1) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases c <;> decide
      rw [hset, Finset.sum_pair (by decide)]; simp
    have hJ1 : (∑ j ∈ (Finset.univ : Finset (Fin 7)).filter (fun j ↦ 2 ≤ j.val),
        (Polynomial.X : Polynomial ℤ) ^ (j.val - 2)) =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      have hset : ((Finset.univ : Finset (Fin 7)).filter fun j ↦ 2 ≤ j.val) =
          {⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases j <;> decide
      rw [hset,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
      simp; ring
    have hrew : ∀ v : Perm (Fin 4),
        (∑ c ∈ (Finset.univ : Finset (Fin 6)).filter (fun c ↦ c.val ≤ 1),
          ∑ j ∈ (Finset.univ : Finset (Fin 7)).filter (fun j ↦ 2 ≤ j.val),
            (Polynomial.X : Polynomial ℤ) ^ (length v + c.val + (j.val - 2))) =
        (Polynomial.X : Polynomial ℤ) ^ length v *
          ((1 + Polynomial.X) *
           (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4)) := by
      intro v
      simp_rw [pow_add, ← Finset.mul_sum, hJ1, ← Finset.sum_mul, ← Finset.mul_sum, hC1]
      ring
    simp_rw [hrew, ← Finset.sum_mul, sum_lowerInterval_perm3142]
    ring
  -- Evaluate `T2` sum = `(X^2 + X^3) * X^2 * (X + X^2 + X^3 + X^4)`:
  have hT2 :
      (∑ x ∈ T2, (Polynomial.X : Polynomial ℤ) ^ (length x.1 + x.2.1.val + (x.2.2.val - 2))) =
        (Polynomial.X ^ 2 + Polynomial.X ^ 3) * Polynomial.X ^ 2 *
        (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
    have hT2_prod : T2 =
        ((lowerInterval perm3142).filter fun v ↦ v ⟨0, by omega⟩ = ⟨2, by omega⟩) ×ˢ
        (({⟨2, by omega⟩} : Finset (Fin 6)) ×ˢ
         ((Finset.univ : Finset (Fin 7)).filter fun j ↦ 3 ≤ j.val)) := by
      ext ⟨v, c, j⟩
      simp only [T2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and]
      constructor
      · rintro ⟨⟨hv, _⟩, hc2, hv0, hj3⟩
        exact ⟨⟨hv, hv0⟩, Fin.ext hc2, hj3⟩
      · rintro ⟨⟨hv, hv0⟩, rfl, hj3⟩
        exact ⟨⟨hv, trivial⟩, rfl, hv0, hj3⟩
    rw [hT2_prod]; simp_rw [Finset.sum_product]
    have hJ2 : (∑ j ∈ (Finset.univ : Finset (Fin 7)).filter (fun j ↦ 3 ≤ j.val),
        (Polynomial.X : Polynomial ℤ) ^ (j.val - 2)) =
        Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      have hset : ((Finset.univ : Finset (Fin 7)).filter fun j ↦ 3 ≤ j.val) =
          {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases j <;> decide
      rw [hset,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      simp; ring
    have hrew : ∀ v : Perm (Fin 4),
        (∑ c ∈ ({⟨2, by omega⟩} : Finset (Fin 6)),
          ∑ j ∈ (Finset.univ : Finset (Fin 7)).filter (fun j ↦ 3 ≤ j.val),
            (Polynomial.X : Polynomial ℤ) ^ (length v + c.val + (j.val - 2))) =
        (Polynomial.X : Polynomial ℤ) ^ length v *
          (Polynomial.X ^ 2 *
           (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4)) := by
      intro v
      rw [Finset.sum_singleton]
      simp_rw [pow_add, ← Finset.mul_sum, hJ2]
      ring
    simp_rw [hrew, ← Finset.sum_mul, sum_lowerInterval_perm3142_v0_eq_two]
    ring
  rw [hT1, hT2]
  ring

/-- `F(Λ_{2614753}, 1) = 58 = 2 · 29`. -/
public lemma eval_one_rankGenLower_perm2614753 :
    (rankGenLower perm2614753).eval 1 = 58 := by
  rw [rankGenLower_perm2614753]; norm_num

/-- `F(Λ_{2614753}, -1) = 0`: the `P(-1) ≥ 0` obstruction of `Hierarchy.lean` is blind to Orbit #4! -/
public theorem eval_neg_one_rankGenLower_perm2614753 :
    (rankGenLower perm2614753).eval (-1) = 0 := by
  rw [rankGenLower_perm2614753]; norm_num

/-- `deg F(Λ_{2614753}, q) = 9`. -/
public lemma natDegree_rankGenLower_perm2614753 :
    (rankGenLower perm2614753).natDegree = 9 := by
  rw [natDegree_rankGenLower, ← funcInv_perm]; unfold funcInv; decide

/-- **Orbit #4 is NOT a cyclotomic product (`∉ 26(c)`)**:
proved in 3 lines via the Universal Prime-Degree Cyclotomic Obstruction with `p = 29`
(`29 ∣ 58 = F(1)`, while `29 > 9 + 1 = deg(F) + 1`). -/
public theorem not_isCyclotomicProduct_perm2614753 :
    ¬ IsCyclotomicProduct (rankGenLower perm2614753) := by
  intro hcyc
  have h29_prime : Nat.Prime 29 := by decide
  have h29_dvd : ((29 : ℕ) : ℤ) ∣ (rankGenLower perm2614753).eval 1 := by
    rw [eval_one_rankGenLower_perm2614753]; decide
  have hle := prime_le_natDegree_add_one_of_isCyclotomicProduct hcyc h29_prime h29_dvd
  rw [natDegree_rankGenLower_perm2614753] at hle
  omega

/-- Explicit coefficient table of `rankGenLower perm2614753`: `[1, 3, 6, 9, 10, 10, 9, 6, 3, 1]`. -/
private lemma coeff_rankGenLower_perm2614753 (k : ℕ) :
    (rankGenLower perm2614753).coeff k =
      if k = 0 then 1
      else if k = 1 then 3
      else if k = 2 then 6
      else if k = 3 then 9
      else if k = 4 then 10
      else if k = 5 then 10
      else if k = 6 then 9
      else if k = 7 then 6
      else if k = 8 then 3
      else if k = 9 then 1
      else 0 := by
  rw [rankGenLower_perm2614753]
  by_cases h10 : k < 10
  · interval_cases k <;> simp [coeff_add, coeff_X, coeff_X_pow, coeff_one]
  · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
      show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega,
      show k ≠ 9 by omega, ↓reduceIte]
    simp [coeff_add, coeff_X, coeff_X_pow, coeff_one,
      show k ≠ 0 by omega, show 1 ≠ k by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
      show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega,
      show k ≠ 9 by omega]

/-- `perm2614753` is rank-symmetric (**Problem 26(a)**). -/
public theorem isRankSymmetric_perm2614753 : IsRankSymmetric perm2614753 := by
  intro k hk
  rw [natDegree_rankGenLower_perm2614753] at hk ⊢
  rw [coeff_rankGenLower_perm2614753, coeff_rankGenLower_perm2614753]
  interval_cases k <;> rfl

/-- `perm2614753` is rank-symmetric AND rank-unimodal (`[1, 3, 6, 9, 10, 10, 9, 6, 3, 1]`). -/
public theorem isRankSymmetricUnimodal_perm2614753 :
    IsRankSymmetricUnimodal perm2614753 := by
  refine ⟨isRankSymmetric_perm2614753, 4, ?_, ?_, ?_⟩
  · rw [natDegree_rankGenLower_perm2614753]; omega
  · intro i j hij hj
    have hi4 : i ≤ 4 := by omega
    rw [coeff_rankGenLower_perm2614753, coeff_rankGenLower_perm2614753]
    interval_cases i <;> interval_cases j <;> decide
  · intro i j hi hij hj
    rw [natDegree_rankGenLower_perm2614753] at hj
    have hi9 : i ≤ 9 := by omega
    rw [coeff_rankGenLower_perm2614753, coeff_rankGenLower_perm2614753]
    interval_cases i <;> interval_cases j <;> decide

/-- **Flagship Orbit #4 Theorem (Beyond the `P(-1) ≥ 0` Barrier)**:
there exists a **simple, non-separable, non-involution, non-rc-involution, non-self-dual,
rank-symmetric, rank-unimodal** permutation in `S_7` that is **NOT a cyclotomic product**
(`∉ 26(c)`) AND satisfies `F(Λ_π, -1) = 0`. -/
public theorem exists_simple_nonSelfDual_rankSymmetric_unimodal_not_isCyclotomicProduct_eval_neg_one_zero :
    ∃ π : Perm (Fin 7),
      IsSimple π ∧ ¬ IsSeparable π ∧
      π⁻¹ ≠ π ∧ π⁻¹ ≠ reversePerm * π * reversePerm ∧
      ¬ IsSelfDualLowerInterval π ∧
      IsRankSymmetricUnimodal π ∧
      ¬ IsCyclotomicProduct (rankGenLower π) ∧
      (rankGenLower π).eval (-1) = 0 :=
  ⟨perm2614753,
   isSimple_perm2614753,
   not_isSeparable_perm2614753,
   not_involution_perm2614753,
   not_rcInvolution_perm2614753,
   not_isSelfDualLowerInterval_perm2614753,
   isRankSymmetricUnimodal_perm2614753,
   not_isCyclotomicProduct_perm2614753,
   eval_neg_one_rankGenLower_perm2614753⟩

end WeakBruhat

