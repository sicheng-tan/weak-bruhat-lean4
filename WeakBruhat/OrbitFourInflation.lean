/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.OrbitFour
public import WeakBruhat.Inflation

/-!
# Infinite Orbit #4 Inflation Family `ω₄(m) ∈ S_{m+7}` Beyond the `P(-1) ≥ 0` Barrier

This file generalizes **Orbit #4** (`2614753 = perm2614753`) to the infinite 1-parameter inflation
family obtained by inflating position `3` (`4` in 1-based notation) by `id_{m+1}`:
$$\omega_4(m) = (2,\; m+6,\; 1,\; 4, 5, \dots, m+4,\; m+7,\; m+5,\; 3) \in \mathfrak{S}_{m+7}$$
(0-based: `(1, m+5, 0, 3, 4, ..., m+3, m+6, m+4, 2)`), with `ω₄(0) = perm2614753`.

### Proof Architecture (Exact `core3142 m` Classification + Uniform 3-Element Peeling)
1. **Core `core3142 m = (m+2, 0, 1, ..., m, m+3, m+1) ∈ S_{m+4}`**:
   Its lower interval has cardinality `2m + 5` with exact rank generating polynomial
   `F(Λ_{core3142 m}, q) = [m+3]_q + q^2 [m+2]_q`, and exact `v(0) = m + 2` slice `q^{m+2} [2]_q`.
2. **Uniform 3-Element Peeling `{2, 1, 0}` onto `core3142 m`**:
   Deleting `{0, 1, 2}` from `ω₄(m)` yields `core3142 m` (shifted by `+3`). Every
   `u ∈ lowerInterval (ω₄(m))` factors uniquely with `(c ≤ 1 ∧ 2 ≤ j) ∨ (c = 2 ∧ v 0 = m + 2 ∧ 3 ≤ j)`
   and uniform weight `length u = length v + c + (j - 2)`, giving for EVERY `m : ℕ`:
   $$F(\Lambda_{\omega_4(m)}, q)
     = [2]_q \Bigl([m+5]_q [m+3]_q + q^2 [m+5]_q [m+2]_q + q^{m+5} [m+4]_q\Bigr).$$
3. **Universal Symmetry, Unimodality, `F(-1) = 0`, and Prime-Degree Non-Cyclotomicity**:
   * `isRankSymmetricUnimodal_omega4Perm`: proved for ALL `m : ℕ` via the exact coefficient formula
     `coeff_qInt_mul_qInt` + `symmetricUnimodalPoly_mul`.
   * `eval_neg_one_rankGenLower_omega4Perm`: `F(Λ_{ω₄(m)}, -1) = 0` for ALL `m : ℕ` (so the
     universal `P(-1) ≥ 0` barrier is blind to the entire family).
   * `eval_one_rankGenLower_omega4Perm`: `|Λ_{ω₄(m)}| = F(Λ_{ω₄(m)}, 1) = 2 (2(m+4)^2 - 3)`.
   * `omega4Perm_eq_inflateIdPerm`: exact block-inflation realization
     `ω₄(m) = perm2614753[id_1, id_1, id_1, id_{m+1}, id_1, id_1, id_1]`.
   * `not_isCyclotomicProduct_omega4Perm_of_prime_dvd`: whenever any prime `p ≥ 2m + 11` divides
     `2(m+4)^2 - 3`, `F(Λ_{ω₄(m)}, q)` is **NOT** a product of cyclotomic polynomials
     (with certified concrete corollaries at `m = 0, 1, 2, 3, 5, 6, 7`, i.e. `n = 7, 8, 9, 10, 12, 13, 14`).
   * `exists_infinitely_many_not_isCyclotomicProduct_omega4Perm`: **unconditional infinite proof**
     that infinitely many `ω₄(m)` (`n = m + 7`) fail Problem `26(c)`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Exact `q`-integer product coefficients & universal unimodality of `Q_m` -/

/-- Exact coefficient formula for the product of two `q`-integers:
`(qInt a * qInt b).coeff d = min (d + 1) (min a (min b (a + b - 1 - d)))` for `d < a + b`, else `0`. -/
public lemma coeff_qInt_mul_qInt (a b d : ℕ) :
    (qInt a * qInt b).coeff d =
      if d < a + b then ((min (d + 1) (min a (min b (a + b - 1 - d))) : ℕ) : ℤ) else 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (qInt a).coeff i * (qInt b).coeff j) d]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (qInt a).coeff i * (qInt b).coeff (d - i) =
        if i < a ∧ d - i < b then (1 : ℤ) else 0 := by
    intro i _
    rw [qInt, qInt, FlagMajor.coeff_sum_range_X_pow, FlagMajor.coeff_sum_range_X_pow]
    by_cases h1 : i < a <;> by_cases h2 : d - i < b <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hfilt : (Finset.range (d + 1)).filter (fun i ↦ i < a ∧ d - i < b) =
      if d < a + b then Finset.Ico (d + 1 - b) (min (d + 1) a) else ∅ := by
    split_ifs with hlt
    · ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    · ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  rw [hfilt]
  split_ifs with hlt
  · rw [Nat.card_Ico]; exact congrArg (Nat.cast : ℕ → ℤ) (by omega)
  · simp

/-- The degree-`(2*m + 8)` palindromic unimodal quotient polynomial
`Q_m(q) = [m+5]_q [m+3]_q + q^2 [m+5]_q [m+2]_q + q^{m+5} [m+4]_q`. -/
public noncomputable def omega4Quot (m : ℕ) : Polynomial ℤ :=
  qInt (m + 5) * qInt (m + 3) +
    Polynomial.X ^ 2 * (qInt (m + 5) * qInt (m + 2)) +
    Polynomial.X ^ (m + 5) * qInt (m + 4)

private def omega4QuotCoeffNat (m d : ℕ) : ℕ :=
  (if d < 2 * m + 8 then min (d + 1) (min (m + 5) (min (m + 3) (2 * m + 7 - d))) else 0) +
  (if 2 ≤ d ∧ d < 2 * m + 9 then min (d - 1) (min (m + 5) (min (m + 2) (2 * m + 8 - d))) else 0) +
  (if m + 5 ≤ d ∧ d < 2 * m + 9 then 1 else 0)

private lemma coeff_omega4Quot (m d : ℕ) :
    (omega4Quot m).coeff d = (omega4QuotCoeffNat m d : ℤ) := by
  unfold omega4Quot omega4QuotCoeffNat
  rw [coeff_add, coeff_add, coeff_qInt_mul_qInt, coeff_X_pow_mul', coeff_qInt_mul_qInt,
      coeff_X_pow_mul', qInt, FlagMajor.coeff_sum_range_X_pow]
  have h1 : (m + 5) + (m + 3) = 2 * m + 8 := by omega
  have h2 : (m + 5) + (m + 2) = 2 * m + 7 := by omega
  rw [h1, h2]
  push_cast
  congr 1
  · congr 1
    by_cases h2d : 2 ≤ d <;> by_cases hd9 : d < 2 * m + 9
    · have hd7 : d - 2 < 2 * m + 7 := by omega
      simp only [h2d, hd9, hd7, and_self, ↓reduceIte]
      omega
    · have hd7 : ¬ d - 2 < 2 * m + 7 := by omega
      simp [h2d, hd9, hd7]
    · simp [h2d, hd9]
    · simp [h2d, hd9]
  · by_cases h5 : m + 5 ≤ d <;> by_cases h9 : d < 2 * m + 9
    · have : d - (m + 5) < m + 4 := by omega
      simp [h5, h9, this]
    · have : ¬ d - (m + 5) < m + 4 := by omega
      simp [h5, h9, this]
    · simp [h5, h9]
    · simp [h5, h9]

public lemma natDegree_omega4Quot (m : ℕ) : (omega4Quot m).natDegree = 2 * m + 8 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd; rw [coeff_omega4Quot]; exact_mod_cast (show omega4QuotCoeffNat m d = 0 by
      unfold omega4QuotCoeffNat; split_ifs <;> omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_omega4Quot]
    have hpos : 0 < omega4QuotCoeffNat m (2 * m + 8) := by
      unfold omega4QuotCoeffNat; split_ifs <;> omega
    exact_mod_cast (Nat.ne_of_gt hpos)

public lemma nonnegPoly_omega4Quot (m : ℕ) : NonnegPoly (omega4Quot m) := by
  intro d; rw [coeff_omega4Quot]; exact Nat.cast_nonneg _

public lemma omega4Quot_ne_zero (m : ℕ) : omega4Quot m ≠ 0 := by
  intro h; have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  rw [coeff_omega4Quot] at this
  have h1 : omega4QuotCoeffNat m 0 = 1 := by unfold omega4QuotCoeffNat; split_ifs <;> omega
  rw [h1] at this; simp at this

private lemma omega4QuotCoeffNat_eval (m d : ℕ) (hd : d ≤ 2 * m + 8) :
    omega4QuotCoeffNat m d =
      if d = 0 then 1
      else if d = 1 then 2
      else if d ≤ m + 2 then 2 * d
      else if d ≤ m + 5 then 2 * m + 5
      else if d ≤ 2 * m + 6 then 4 * m + 16 - 2 * d
      else if d = 2 * m + 7 then 2
      else 1 := by
  unfold omega4QuotCoeffNat
  by_cases h0 : d = 0
  · subst h0; split_ifs <;> omega
  · by_cases h1 : d = 1
    · subst h1
      simp only [show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte, show (1 : ℕ) < 2 * m + 8 by omega,
        show ¬ (2 : ℕ) ≤ 1 by omega, show ¬ m + 5 ≤ 1 by omega, false_and, add_zero]
      omega
    · by_cases h2 : d ≤ m + 2
      · simp only [h0, h1, h2, ↓reduceIte, show d < 2 * m + 8 by omega,
          show 2 ≤ d by omega, show d < 2 * m + 9 by omega, and_self,
          show ¬ m + 5 ≤ d by omega, false_and, add_zero]
        omega
      · by_cases h3 : d ≤ m + 5
        · by_cases h5 : d = m + 5
          · subst h5
            simp only [h0, h1, h2, h3, ↓reduceIte, show m + 5 < 2 * m + 8 by omega,
              show 2 ≤ m + 5 by omega, show m + 5 < 2 * m + 9 by omega, and_self]
            omega
          · simp only [h0, h1, h2, h3, ↓reduceIte, show d < 2 * m + 8 by omega,
              show 2 ≤ d by omega, show d < 2 * m + 9 by omega, and_self,
              show ¬ m + 5 ≤ d by omega, false_and, add_zero]
            omega
        · by_cases h4 : d ≤ 2 * m + 6
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte, show d < 2 * m + 8 by omega,
              show 2 ≤ d by omega, show d < 2 * m + 9 by omega, show m + 5 ≤ d by omega, and_self]
            omega
          · by_cases h5 : d = 2 * m + 7
            · subst h5
              simp only [h0, h1, h2, h3, h4, ↓reduceIte, show 2 * m + 7 < 2 * m + 8 by omega,
                show 2 ≤ 2 * m + 7 by omega, show 2 * m + 7 < 2 * m + 9 by omega,
                show m + 5 ≤ 2 * m + 7 by omega, and_self]
              omega
            · have h8 : d = 2 * m + 8 := by omega
              subst h8
              simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, lt_irrefl,
                show 2 ≤ 2 * m + 8 by omega, show 2 * m + 8 < 2 * m + 9 by omega,
                show m + 5 ≤ 2 * m + 8 by omega, and_self, zero_add]
              omega

public lemma symmetricUnimodalPoly_omega4Quot (m : ℕ) :
    SymmetricUnimodalPoly (omega4Quot m) := by
  apply FlagMajor.symmetricUnimodal_of_palindromic_increasing
  · intro d hd
    rw [natDegree_omega4Quot] at hd ⊢
    rw [coeff_omega4Quot, coeff_omega4Quot]
    congr 1
    rw [omega4QuotCoeffNat_eval m (2 * m + 8 - d) (by omega), omega4QuotCoeffNat_eval m d hd]
    split_ifs <;> omega
  · intro i j hij hj
    rw [natDegree_omega4Quot] at hj
    rw [coeff_omega4Quot, coeff_omega4Quot]
    exact_mod_cast (by
      rw [omega4QuotCoeffNat_eval m i (by omega), omega4QuotCoeffNat_eval m j (by omega)]
      split_ifs <;> omega : omega4QuotCoeffNat m i ≤ omega4QuotCoeffNat m j)

/-! ## Section 2: Core `core3142 m ∈ S_{m+4}` and Exact Lower-Interval Classification -/

public def core3142Fun (m i : ℕ) : ℕ :=
  if i = 0 then m + 2
  else if i < m + 2 then i - 1
  else if i = m + 2 then m + 3
  else m + 1

public def core3142Inv (m v : ℕ) : ℕ :=
  if v < m + 1 then v + 1
  else if v = m + 1 then m + 3
  else if v = m + 2 then 0
  else m + 2

/-- The inflated `3142` core `core3142 m = (m+2, 0, 1, ..., m, m+3, m+1) ∈ S_{m+4}`
(`core3142 0 = perm3142`). -/
public def core3142 (m : ℕ) : Perm (Fin (m + 4)) where
  toFun i := ⟨core3142Fun m i.val, by have := i.isLt; unfold core3142Fun; split_ifs <;> omega⟩
  invFun v := ⟨core3142Inv m v.val, by have := v.isLt; unfold core3142Inv; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt; ext; change core3142Inv m (core3142Fun m i.val) = i.val
    unfold core3142Fun; split_ifs <;> (unfold core3142Inv; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt; ext; change core3142Fun m (core3142Inv m v.val) = v.val
    unfold core3142Inv; split_ifs <;> (unfold core3142Fun; split_ifs <;> first | contradiction | omega)

private lemma core3142_symm_val (m : ℕ) (v : Fin (m + 4)) :
    ((core3142 m).symm v).val = core3142Inv m v.val := rfl

public lemma mem_invSet_core3142 (m : ℕ) (a b : Fin (m + 4)) :
    (a, b) ∈ invSet (core3142 m) ↔
      a < b ∧ ((a.val ≤ m + 1 ∧ b.val = m + 2) ∨ (a.val = m + 1 ∧ b.val = m + 3)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab; have hplt := Fin.lt_def.mp hpos
    rw [core3142_symm_val, core3142_symm_val] at hplt
    unfold core3142Inv at hplt; split_ifs at hplt <;> omega
  · rintro ⟨hab, hcond⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, core3142_symm_val, core3142_symm_val]
    unfold core3142Inv; split_ifs <;> omega

/-- Build the `(b, p)` element of `lowerInterval (core3142 m)`:
* `b = false, p ≤ m + 2`: inserts `m + 2` at `p` into `(0, 1, ..., m + 1)` and appends `m + 3` at `m + 3`;
* `b = true, p ≤ m + 1`: inserts `m + 2` at `p` into `(0, 1, ..., m)` and appends `(m + 3, m + 1)`. -/
private noncomputable def mkCore3142 (m : ℕ) (b : Bool) (p : Fin (m + 3)) : Perm (Fin (m + 4)) :=
  let base : Fin (m + 2) → Fin (m + 4) := fun q ↦ ⟨q.val, by have := q.isLt; omega⟩
  let ins2 : Fin (m + 3) → Fin (m + 4) := insertFin p ⟨m + 2, by omega⟩ base
  let idx3 : Fin (m + 4) := if b then ⟨m + 2, by omega⟩ else ⟨m + 3, by omega⟩
  let f : Fin (m + 4) → Fin (m + 4) := insertFin idx3 ⟨m + 3, by omega⟩ ins2
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    dsimp only [f] at h
    by_cases hx₁ : x₁ = idx3 <;> by_cases hx₂ : x₂ = idx3
    · rw [hx₁, hx₂]
    · obtain ⟨y₂, rfl⟩ := Fin.exists_succAbove_eq hx₂
      rw [hx₁, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hy₂ : y₂ = p
      · rw [hy₂] at h; simp [ins2, insertFin_apply_same] at h
      · obtain ⟨z₂, rfl⟩ := Fin.exists_succAbove_eq hy₂
        simp only [ins2, insertFin_apply_succAbove, base] at h
        have hv : m + 3 = z₂.val := congrArg Fin.val h; have := z₂.isLt; omega
    · obtain ⟨y₁, rfl⟩ := Fin.exists_succAbove_eq hx₁
      rw [hx₂, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hy₁ : y₁ = p
      · rw [hy₁] at h; simp [ins2, insertFin_apply_same] at h
      · obtain ⟨z₁, rfl⟩ := Fin.exists_succAbove_eq hy₁
        simp only [ins2, insertFin_apply_succAbove, base] at h
        have hv : z₁.val = m + 3 := congrArg Fin.val h; have := z₁.isLt; omega
    · obtain ⟨y₁, rfl⟩ := Fin.exists_succAbove_eq hx₁
      obtain ⟨y₂, rfl⟩ := Fin.exists_succAbove_eq hx₂
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1
      by_cases hy₁ : y₁ = p <;> by_cases hy₂ : y₂ = p
      · rw [hy₁, hy₂]
      · obtain ⟨z₂, rfl⟩ := Fin.exists_succAbove_eq hy₂
        rw [hy₁] at h; simp only [ins2, insertFin_apply_same, insertFin_apply_succAbove, base] at h
        have hv : m + 2 = z₂.val := congrArg Fin.val h; have := z₂.isLt; omega
      · obtain ⟨z₁, rfl⟩ := Fin.exists_succAbove_eq hy₁
        rw [hy₂] at h; simp only [ins2, insertFin_apply_same, insertFin_apply_succAbove, base] at h
        have hv : z₁.val = m + 2 := congrArg Fin.val h; have := z₁.isLt; omega
      · obtain ⟨z₁, rfl⟩ := Fin.exists_succAbove_eq hy₁
        obtain ⟨z₂, rfl⟩ := Fin.exists_succAbove_eq hy₂
        simp only [ins2, insertFin_apply_succAbove, base] at h
        have hv := congrArg Fin.val h
        exact congrArg p.succAbove (Fin.ext hv)
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)

private lemma mkCore3142_symm_max (m : ℕ) (b : Bool) (p : Fin (m + 3)) :
    (mkCore3142 m b p).symm ⟨m + 3, by omega⟩ = if b then ⟨m + 2, by omega⟩ else ⟨m + 3, by omega⟩ := by
  apply (mkCore3142 m b p).injective; rw [Equiv.apply_symm_apply]
  change ⟨m + 3, by omega⟩ = insertFin _ ⟨m + 3, by omega⟩ _ _
  simp [insertFin_apply_same]

private lemma mkCore3142_symm_m2 (m : ℕ) (b : Bool) (p : Fin (m + 3)) :
    (mkCore3142 m b p).symm ⟨m + 2, by omega⟩ =
      (if b then (⟨m + 2, by omega⟩ : Fin (m + 4)) else ⟨m + 3, by omega⟩).succAbove p := by
  apply (mkCore3142 m b p).injective; rw [Equiv.apply_symm_apply]
  change ⟨m + 2, by omega⟩ = insertFin _ ⟨m + 3, by omega⟩ (insertFin p ⟨m + 2, by omega⟩ _) _
  simp [insertFin_apply_succAbove, insertFin_apply_same]

private lemma mkCore3142_symm_low (m : ℕ) (b : Bool) (p : Fin (m + 3)) (q : Fin (m + 2)) :
    (mkCore3142 m b p).symm ⟨q.val, by have := q.isLt; omega⟩ =
      (if b then (⟨m + 2, by omega⟩ : Fin (m + 4)) else ⟨m + 3, by omega⟩).succAbove (p.succAbove q) := by
  apply (mkCore3142 m b p).injective; rw [Equiv.apply_symm_apply]
  change ⟨q.val, _⟩ = insertFin _ ⟨m + 3, by omega⟩ (insertFin p ⟨m + 2, by omega⟩ _) _
  simp [insertFin_apply_succAbove]

private lemma length_mkCore3142 (m : ℕ) (b : Bool) (p : Fin (m + 3))
    (hp : b = true → p.val < m + 2) :
    length (mkCore3142 m b p) = m + 2 - p.val + if b then 1 else 0 := by
  rw [← funcInv_perm (mkCore3142 m b p)]
  let base : Fin (m + 2) → Fin (m + 4) := fun q ↦ ⟨q.val, by have := q.isLt; omega⟩
  let ins2 : Fin (m + 3) → Fin (m + 4) := insertFin p ⟨m + 2, by omega⟩ base
  let idx3 : Fin (m + 4) := if b then ⟨m + 2, by omega⟩ else ⟨m + 3, by omega⟩
  change funcInv (insertFin idx3 ⟨m + 3, by omega⟩ ins2) = _
  rw [funcInv_insertFin, funcInv_insertFin]
  have hA : funcInv base = 0 := by
    unfold funcInv; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨q₁, q₂⟩ _ ⟨h1, h2⟩
    have h1' : q₁.val < q₂.val := h1
    have h2' : q₂.val < q₁.val := h2
    omega
  have hB1 : ((Finset.univ : Finset (Fin (m + 2))).filter fun q ↦
      q.val < p.val ∧ ⟨m + 2, by omega⟩ < base q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ ⟨_, hlt⟩; have := q.isLt; have := Fin.lt_def.mp hlt; dsimp [base] at this; omega
  have hB2 : ((Finset.univ : Finset (Fin (m + 2))).filter fun q ↦
      p.val ≤ q.val ∧ base q < ⟨m + 2, by omega⟩).card = m + 2 - p.val := by
    calc _ = (Finset.Ico p.val (m + 2)).card := by
          refine Finset.card_bij (fun q _ ↦ q.val) ?_ ?_ ?_
          · intro q hq; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hq).2.1, q.isLt⟩
          · intro q₁ _ q₂ _ h; exact Fin.ext h
          · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
            exact ⟨⟨a, ha2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, Fin.lt_def.mpr ha2⟩, rfl⟩
      _ = m + 2 - p.val := Nat.card_Ico _ _
  have hC1 : ((Finset.univ : Finset (Fin (m + 3))).filter fun q ↦
      q.val < idx3.val ∧ ⟨m + 3, by omega⟩ < ins2 q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ ⟨_, hlt⟩
    have := (ins2 q).isLt; have hlt' : m + 3 < (ins2 q).val := hlt; omega
  have hC2 : ((Finset.univ : Finset (Fin (m + 3))).filter fun q ↦
      idx3.val ≤ q.val ∧ ins2 q < ⟨m + 3, by omega⟩).card = if b then 1 else 0 := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, idx3]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hge, _⟩; have := q.isLt; omega
    | true =>
      simp only [↓reduceIte, idx3]
      have hfilt : ((Finset.univ : Finset (Fin (m + 3))).filter fun q ↦
          (⟨m + 2, by omega⟩ : Fin (m + 4)).val ≤ q.val ∧ ins2 q < ⟨m + 3, by omega⟩) =
          {⟨m + 2, by omega⟩} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hge, _⟩; apply Fin.ext; have := q.isLt; dsimp at hge ⊢; omega
        · rintro rfl; refine ⟨by dsimp; omega, ?_⟩
          have hne : (⟨m + 2, by omega⟩ : Fin (m + 3)) ≠ p := fun h ↦ by
            have hv : m + 2 = p.val := congrArg Fin.val h; have := hp rfl; omega
          obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne
          rw [← hz]; simp only [ins2, insertFin_apply_succAbove, base]
          exact Fin.lt_def.mpr (by dsimp; have := z.isLt; omega)
      rw [hfilt, Finset.card_singleton]
  rw [hA, hB1, hB2, hC1, hC2]; omega

/-- Exact bijection between `lowerInterval (core3142 m)` and the `(2m + 5)`-element parameter set
`{(b, p) : Bool × Fin (m + 3) | b = true → p.val < m + 2}`! -/
private lemma rankGenLower_core3142_and_slice (m : ℕ) :
    rankGenLower (core3142 m) = qInt (m + 3) + Polynomial.X ^ 2 * qInt (m + 2) ∧
    (∑ v ∈ (lowerInterval (core3142 m)).filter (fun v ↦ (v ⟨0, by omega⟩).val = m + 2),
        (Polynomial.X : Polynomial ℤ) ^ length v) =
      Polynomial.X ^ (m + 2) * qInt 2 := by
  classical
  let P : Finset (Bool × Fin (m + 3)) :=
    Finset.univ.filter fun bp ↦ bp.1 = true → bp.2.val < m + 2
  have hmem_core : ∀ bp ∈ P, mkCore3142 m bp.1 bp.2 ∈ lowerInterval (core3142 m) := by
    rintro ⟨b, p⟩ hbp
    have hp : b = true → p.val < m + 2 := (Finset.mem_filter.mp hbp).2
    rw [mem_lowerInterval]
    intro ⟨a, c⟩ hac
    rcases mem_invSet_mk.mp hac with ⟨hlt, hpos⟩
    have ha := a.isLt; have hc := c.isLt; have hltv := Fin.lt_def.mp hlt
    rw [mem_invSet_core3142]; refine ⟨hlt, ?_⟩
    by_cases hc2 : c.val = m + 2
    · exact Or.inl ⟨by omega, hc2⟩
    · by_cases hc3 : c.val = m + 3
      · by_cases ha2 : a.val = m + 2
        · exfalso
          rw [show a = ⟨m + 2, by omega⟩ from Fin.ext ha2,
              show c = ⟨m + 3, by omega⟩ from Fin.ext hc3,
              mkCore3142_symm_max, mkCore3142_symm_m2] at hpos
          cases b with
          | false =>
            have := (succAbove_lt_iff (⟨m + 3, by omega⟩ : Fin (m + 4)) p).mpr (by have := p.isLt; dsimp; omega)
            exact lt_asymm hpos this
          | true =>
            have := (succAbove_lt_iff (⟨m + 2, by omega⟩ : Fin (m + 4)) p).mpr (by have := hp rfl; dsimp; omega)
            exact lt_asymm hpos this
        · have ha_lt : a.val < m + 2 := by omega
          by_cases ha1 : a.val = m + 1
          · exact Or.inr ⟨ha1, hc3⟩
          · exfalso
            have ha_le : a.val < m + 1 := by omega
            rw [show a = ⟨(⟨a.val, ha_lt⟩ : Fin (m + 2)).val, by omega⟩ from Fin.ext rfl,
                show c = ⟨m + 3, by omega⟩ from Fin.ext hc3,
                mkCore3142_symm_max, mkCore3142_symm_low] at hpos
            cases b with
            | false =>
              have := (succAbove_lt_iff (⟨m + 3, by omega⟩ : Fin (m + 4)) (p.succAbove ⟨a.val, ha_lt⟩)).mpr
                (by have := (p.succAbove ⟨a.val, ha_lt⟩).isLt; dsimp; omega)
              exact lt_asymm hpos this
            | true =>
              have hpa : (p.succAbove ⟨a.val, ha_lt⟩).val < m + 2 := by
                by_cases hltp : a.val < p.val
                · rw [Fin.succAbove_of_castSucc_lt p ⟨a.val, ha_lt⟩ (Fin.lt_def.mpr hltp)]; dsimp; omega
                · rw [Fin.succAbove_of_le_castSucc p ⟨a.val, ha_lt⟩ (Fin.le_def.mpr (by dsimp; omega))]; dsimp; omega
              have := (succAbove_lt_iff (⟨m + 2, by omega⟩ : Fin (m + 4)) (p.succAbove ⟨a.val, ha_lt⟩)).mpr hpa
              exact lt_asymm hpos this
      · exfalso
        have ha_lt : a.val < m + 2 := by omega
        have hc_lt : c.val < m + 2 := by omega
        rw [show a = ⟨(⟨a.val, ha_lt⟩ : Fin (m + 2)).val, by omega⟩ from Fin.ext rfl,
            show c = ⟨(⟨c.val, hc_lt⟩ : Fin (m + 2)).val, by omega⟩ from Fin.ext rfl,
            mkCore3142_symm_low, mkCore3142_symm_low] at hpos
        have hlt' := Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
        have := Fin.lt_def.mp hlt'; dsimp at this; omega
  have hinj : ∀ bp₁ ∈ P, ∀ bp₂ ∈ P, mkCore3142 m bp₁.1 bp₁.2 = mkCore3142 m bp₂.1 bp₂.2 → bp₁ = bp₂ := by
    rintro ⟨b₁, p₁⟩ _ ⟨b₂, p₂⟩ _ heq
    have hmax := congrArg (fun u : Perm (Fin (m + 4)) ↦ (u.symm ⟨m + 3, by omega⟩).val) heq
    rw [mkCore3142_symm_max, mkCore3142_symm_max] at hmax
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hmax ⊢
    subst hb
    have hm2 := congrArg (fun u : Perm (Fin (m + 4)) ↦ u.symm ⟨m + 2, by omega⟩) heq
    rw [mkCore3142_symm_m2, mkCore3142_symm_m2] at hm2
    exact Prod.ext rfl (Fin.succAbove_right_injective hm2)
  have hsurj : ∀ v ∈ lowerInterval (core3142 m), ∃ bp ∈ P, mkCore3142 m bp.1 bp.2 = v := by
    intro v hv
    have hsub := mem_lowerInterval.mp hv
    have hnot_inv : ∀ a b : Fin (m + 4), a < b → (a, b) ∉ invSet (core3142 m) → v.symm a < v.symm b := by
      intro a b hab hnot
      have hnot_v : (a, b) ∉ invSet v := fun h ↦ hnot (hsub h)
      rw [mem_invSet_mk] at hnot_v
      exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_v ⟨hab, hlt⟩) (v.symm.injective.ne (ne_of_lt hab))
    -- Every value except `m + 1` and `m + 3` precedes `m + 3` in `v`, so `(v.symm (m+3)).val ∈ {m+2, m+3}`!
    have hmax_ge : m + 2 ≤ (v.symm ⟨m + 3, by omega⟩).val := by
      let Q := (Finset.univ : Finset (Fin (m + 4))).filter fun x ↦ x < v.symm ⟨m + 3, by omega⟩
      have hQ_card : Q.card = (v.symm ⟨m + 3, by omega⟩).val := by
        calc Q.card = (Finset.range (v.symm ⟨m + 3, by omega⟩).val).card := by
              symm
              refine Finset.card_bij
                (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := (v.symm ⟨m + 3, by omega⟩).isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro x hx; exact ⟨x.val, Finset.mem_range.mpr (Finset.mem_filter.mp hx).2, Fin.ext rfl⟩
          _ = (v.symm ⟨m + 3, by omega⟩).val := Finset.card_range _
      have hle : (Finset.range (m + 2)).card ≤ Q.card := by
        refine Finset.card_le_card_of_injOn (fun a ↦ v.symm (if a < m + 1 then ⟨min a (m + 3), by omega⟩ else ⟨m + 2, by omega⟩)) ?_ ?_
        · intro a ha; rw [Finset.mem_coe, Finset.mem_range] at ha
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          dsimp only
          split_ifs with ha1
          · apply hnot_inv _ ⟨m + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
            rw [mem_invSet_core3142]; rintro ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ <;> dsimp at * <;> omega
          · apply hnot_inv ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
            rw [mem_invSet_core3142]; rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ <;> dsimp at * <;> omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
          have := congrArg Fin.val (v.symm.injective heq)
          split_ifs at this <;> dsimp at this <;> omega
      rw [Finset.card_range, hQ_card] at hle; exact hle
    let b : Bool := decide ((v.symm ⟨m + 3, by omega⟩).val = m + 2)
    let idx3 : Fin (m + 4) := if b then ⟨m + 2, by omega⟩ else ⟨m + 3, by omega⟩
    have hidx3 : v.symm ⟨m + 3, by omega⟩ = idx3 := by
      have hlt := (v.symm ⟨m + 3, by omega⟩).isLt
      apply Fin.ext; dsimp only [idx3, b]
      by_cases h : (v.symm ⟨m + 3, by omega⟩).val = m + 2
      · simp [h]
      · simp [h]; omega
    have hm2_ne : v.symm ⟨m + 2, by omega⟩ ≠ idx3 := fun h ↦ by
      rw [← hidx3] at h; have := congrArg Fin.val (v.symm.injective h); dsimp at this; omega
    obtain ⟨p, hp_eq⟩ := Fin.exists_succAbove_eq hm2_ne
    have hp_cond : b = true → p.val < m + 2 := by
      intro hb
      have hm2_lt : v.symm ⟨m + 2, by omega⟩ < v.symm ⟨m + 3, by omega⟩ :=
        hnot_inv ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          (by rw [mem_invSet_core3142]; rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> dsimp at * <;> omega)
      rw [← hp_eq, hidx3] at hm2_lt
      have := (succAbove_lt_iff idx3 p).mp hm2_lt
      simp only [idx3, hb, ↓reduceIte] at this; exact this
    -- Show `mkCore3142 m b p = v` by showing `v.symm` agrees on all values (the remaining `m+2` values `{0..m+1}` are strictly increasing in `v.symm`!)
    have hlow_strict : StrictMono (fun q : Fin (m + 2) ↦ v.symm ⟨q.val, by have := q.isLt; omega⟩) := by
      intro q₁ q₂ hq
      apply hnot_inv _ _ (Fin.lt_def.mpr (Fin.lt_def.mp hq))
      rw [mem_invSet_core3142]; rintro ⟨_, ⟨_, h2⟩ | ⟨_, h3⟩⟩ <;> dsimp at * <;> have := q₂.isLt <;> omega
    -- Hence `q ↦ idx3.succAbove (p.succAbove q)` and `q ↦ v.symm q` are two strictly monotone maps `Fin (m+2) → Fin (m+4)` with the SAME image (`univ \ {idx3, idx3.succAbove p}`)!
    have himg : ∀ q : Fin (m + 2), v.symm ⟨q.val, by have := q.isLt; omega⟩ = idx3.succAbove (p.succAbove q) := by
      -- Two strictly monotone maps `Fin (m+2) → Fin (m+4)` with the same image Finset are equal!
      let f₁ : Fin (m + 2) → Fin (m + 4) := fun q ↦ v.symm ⟨q.val, by have := q.isLt; omega⟩
      let f₂ : Fin (m + 2) → Fin (m + 4) := fun q ↦ idx3.succAbove (p.succAbove q)
      have hf₂ : StrictMono f₂ := fun a b h ↦
        Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h)
      have himg_eq : Finset.univ.image f₁ = Finset.univ.image f₂ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f₁, f₂]
        constructor
        · rintro ⟨q, rfl⟩
          have hne1 : v.symm ⟨q.val, by have := q.isLt; omega⟩ ≠ idx3 := fun h ↦ by
            rw [← hidx3] at h; have hv : q.val = m + 3 := congrArg Fin.val (v.symm.injective h)
            have := q.isLt; omega
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne1
          have hne2 : y ≠ p := fun h ↦ by
            rw [h, hp_eq] at hy; have hv : m + 2 = q.val := congrArg Fin.val (v.symm.injective hy)
            have := q.isLt; omega
          obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne2
          exact ⟨z, by rw [hz, hy]⟩
        · rintro ⟨z, rfl⟩
          have hv_ne3 : (v (idx3.succAbove (p.succAbove z))).val ≠ m + 3 := fun h ↦ by
            have h1 : v (idx3.succAbove (p.succAbove z)) = ⟨m + 3, by omega⟩ := Fin.ext h
            have h2 : v idx3 = ⟨m + 3, by omega⟩ := by rw [← hidx3, v.apply_symm_apply]
            exact Fin.succAbove_ne idx3 _ (v.injective (h1.trans h2.symm))
          have hv_ne2 : (v (idx3.succAbove (p.succAbove z))).val ≠ m + 2 := fun h ↦ by
            have h1 : v (idx3.succAbove (p.succAbove z)) = v (idx3.succAbove p) := by
              rw [hp_eq, v.apply_symm_apply]; exact Fin.ext h
            exact Fin.succAbove_ne p z (Fin.succAbove_right_injective (v.injective h1))
          have hlt := (v (idx3.succAbove (p.succAbove z))).isLt
          refine ⟨⟨(v (idx3.succAbove (p.succAbove z))).val, by omega⟩, ?_⟩
          have : (⟨(v (idx3.succAbove (p.succAbove z))).val, by omega⟩ : Fin (m + 4)) =
              v (idx3.succAbove (p.succAbove z)) := Fin.ext rfl
          rw [this, v.symm_apply_apply]
      have hcard_lt : ∀ (f : Fin (m + 2) → Fin (m + 4)), StrictMono f → ∀ q : Fin (m + 2),
          ((Finset.univ.image f).filter fun y ↦ y < f q).card = q.val := by
        intro f hf q
        calc _ = (Finset.range q.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ f ⟨a, by rw [Finset.mem_range] at ha; have := q.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha
                exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), hf (Fin.lt_def.mpr ha)⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val (hf.injective h)
              · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyimg, hylt⟩
                rcases Finset.mem_image.mp hyimg with ⟨r, _, rfl⟩
                exact ⟨r.val, Finset.mem_range.mpr (hf.lt_iff_lt.mp hylt), by congr 1⟩
          _ = q.val := Finset.card_range _
      intro q
      have h1 := hcard_lt f₁ hlow_strict q
      have h2 := hcard_lt f₂ hf₂ q
      rw [himg_eq] at h1
      rcases lt_trichotomy (f₁ q) (f₂ q) with hlt | heq | hgt
      · exfalso
        have hlt_card : ((Finset.univ.image f₂).filter fun y ↦ y < f₁ q).card <
            ((Finset.univ.image f₂).filter fun y ↦ y < f₂ q).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hA, hB⟩
            exact Finset.mem_filter.mpr ⟨hA, lt_trans hB hlt⟩
          · intro heq'
            have hmem : f₁ q ∈ (Finset.univ.image f₂).filter fun y ↦ y < f₂ q :=
              Finset.mem_filter.mpr ⟨himg_eq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ q), hlt⟩
            rw [← heq'] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        omega
      · exact heq
      · exfalso
        have hlt_card : ((Finset.univ.image f₂).filter fun y ↦ y < f₂ q).card <
            ((Finset.univ.image f₂).filter fun y ↦ y < f₁ q).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hA, hB⟩
            exact Finset.mem_filter.mpr ⟨hA, lt_trans hB hgt⟩
          · intro heq'
            have hmem : f₂ q ∈ (Finset.univ.image f₂).filter fun y ↦ y < f₁ q :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f₂ (Finset.mem_univ q), hgt⟩
            rw [← heq'] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        omega
    have hmk_eq : mkCore3142 m b p = v := by
      apply Equiv.symm_bijective.injective
      ext y
      have hy := y.isLt
      by_cases hy3 : y.val = m + 3
      · rw [show y = ⟨m + 3, by omega⟩ from Fin.ext hy3, mkCore3142_symm_max, hidx3]
      · by_cases hy2 : y.val = m + 2
        · rw [show y = ⟨m + 2, by omega⟩ from Fin.ext hy2, mkCore3142_symm_m2, ← hp_eq]
        · have hy_lt : y.val < m + 2 := by omega
          rw [show y = ⟨(⟨y.val, hy_lt⟩ : Fin (m + 2)).val, by omega⟩ from Fin.ext rfl,
              mkCore3142_symm_low, ← himg ⟨y.val, hy_lt⟩]
    exact ⟨(b, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_cond⟩, hmk_eq⟩
  -- Part 1: Full rank generating polynomial of `core3142 m`!
  constructor
  · rw [rankGenLower]
    calc _ = ∑ bp ∈ P, (Polynomial.X : Polynomial ℤ) ^ (m + 2 - bp.2.val + if bp.1 then 1 else 0) := by
          symm
          refine Finset.sum_bij (fun bp _ ↦ mkCore3142 m bp.1 bp.2) hmem_core hinj
            (fun v hv ↦ by rcases hsurj v hv with ⟨bp, hbp, h⟩; exact ⟨bp, hbp, h⟩) ?_
          intro bp hbp; exact congrArg ((Polynomial.X : Polynomial ℤ) ^ ·)
            (length_mkCore3142 m bp.1 bp.2 (Finset.mem_filter.mp hbp).2).symm
      _ = (∑ bp ∈ P.filter (fun bp ↦ bp.1 = false), (Polynomial.X : Polynomial ℤ) ^ (m + 2 - bp.2.val)) +
          (∑ bp ∈ P.filter (fun bp ↦ bp.1 = true), (Polynomial.X : Polynomial ℤ) ^ (m + 2 - bp.2.val + 1)) := by
          have hdisj : Disjoint (P.filter fun bp ↦ bp.1 = false) (P.filter fun bp ↦ bp.1 = true) :=
            Finset.disjoint_left.mpr fun bp h1 h2 ↦ by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
          have hunion : P = P.filter (fun bp ↦ bp.1 = false) ∪ P.filter (fun bp ↦ bp.1 = true) := by
            ext ⟨b, p⟩; cases b <;> simp
          conv_lhs => rw [hunion]
          rw [Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun bp hbp ↦ by rw [(Finset.mem_filter.mp hbp).2]; simp
          · refine Finset.sum_congr rfl fun bp hbp ↦ by rw [(Finset.mem_filter.mp hbp).2]; simp
      _ = qInt (m + 3) + Polynomial.X ^ 2 * qInt (m + 2) := by
          congr 1
          · rw [qInt]
            refine Finset.sum_nbij' (fun bp ↦ m + 2 - bp.2.val)
              (fun a ↦ (false, ⟨min (m + 2 - a) (m + 2), by omega⟩)) ?_ ?_ ?_ ?_ ?_
            · intro bp _; exact Finset.mem_range.mpr (by omega)
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
            · rintro ⟨b, p⟩ hbp; rcases Finset.mem_filter.mp hbp with ⟨_, rfl⟩
              exact Prod.ext rfl (Fin.ext (by have := p.isLt; dsimp; omega))
            · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
            · intro _ _; rfl
          · rw [qInt, Finset.mul_sum]
            refine Finset.sum_nbij' (fun bp ↦ m + 1 - bp.2.val)
              (fun a ↦ (true, ⟨min (m + 1 - a) (m + 2), by omega⟩)) ?_ ?_ ?_ ?_ ?_
            · intro bp hbp
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hbp).1).2 (Finset.mem_filter.mp hbp).2
              exact Finset.mem_range.mpr (by omega)
            · intro a ha; rw [Finset.mem_range] at ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by dsimp; omega⟩, rfl⟩
            · rintro ⟨b, p⟩ hbp
              rcases Finset.mem_filter.mp hbp with ⟨hP, rfl⟩
              have := (Finset.mem_filter.mp hP).2 rfl
              dsimp only at this
              exact Prod.ext rfl (Fin.ext (by dsimp; omega))
            · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
            · intro bp hbp
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hbp).1).2 (Finset.mem_filter.mp hbp).2
              rw [← pow_add]; congr 1; omega
  -- Part 2: `v(0) = m + 2` slice is `{mkCore3142 m false 0, mkCore3142 m true 0}`!
  · have hfilt_eq :
        (lowerInterval (core3142 m)).filter (fun v ↦ (v ⟨0, by omega⟩).val = m + 2) =
        {mkCore3142 m false ⟨0, by omega⟩, mkCore3142 m true ⟨0, by omega⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hv0⟩
        rcases hsurj v hv with ⟨⟨b, p⟩, hbp, rfl⟩
        have hp0 : p = ⟨0, by omega⟩ := by
          have hv0' : (mkCore3142 m b p).symm ⟨m + 2, by omega⟩ = ⟨0, by omega⟩ :=
            (mkCore3142 m b p).injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hv0.symm)
          rw [mkCore3142_symm_m2] at hv0'
          have hval := congrArg Fin.val hv0'
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hval
            rw [Fin.succAbove_of_castSucc_lt _ p (Fin.lt_def.mpr (by have := p.isLt; dsimp; omega))] at hval
            exact Fin.ext hval
          | true =>
            simp only [↓reduceIte] at hval
            have hp_lt := (Finset.mem_filter.mp hbp).2 rfl
            rw [Fin.succAbove_of_castSucc_lt _ p (Fin.lt_def.mpr (by dsimp at hp_lt ⊢; omega))] at hval
            exact Fin.ext hval
        dsimp only; rw [hp0]; cases b <;> simp
      · rintro (rfl | rfl)
        · refine ⟨hmem_core (false, ⟨0, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩), ?_⟩
          have hsym := mkCore3142_symm_m2 m false ⟨0, by omega⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hsym
          have h0 : (⟨m + 3, by omega⟩ : Fin (m + 4)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
          rw [h0] at hsym
          have h2 : mkCore3142 m false ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨m + 2, by omega⟩ := by
            rw [← hsym, Equiv.apply_symm_apply]
          exact congrArg Fin.val h2
        · refine ⟨hmem_core (true, ⟨0, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by dsimp; omega⟩), ?_⟩
          have hsym := mkCore3142_symm_m2 m true ⟨0, by omega⟩
          simp only [↓reduceIte] at hsym
          have h0 : (⟨m + 2, by omega⟩ : Fin (m + 4)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]; rfl
          rw [h0] at hsym
          have h2 : mkCore3142 m true ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨m + 2, by omega⟩ := by
            rw [← hsym, Equiv.apply_symm_apply]
          exact congrArg Fin.val h2
    have hne : mkCore3142 m false ⟨0, by omega⟩ ≠ mkCore3142 m true ⟨0, by omega⟩ := fun h ↦ by
      have := hinj (false, ⟨0, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (true, ⟨0, by omega⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ by dsimp; omega⟩) h
      simp at this
    rw [hfilt_eq, Finset.sum_pair hne,
        length_mkCore3142 m false ⟨0, by omega⟩ (by simp),
        length_mkCore3142 m true ⟨0, by omega⟩ (fun _ ↦ by dsimp; omega)]
    simp [qInt, Finset.sum_range_succ, pow_succ]; ring

/-! ## Section 3: Orbit #4 Inflation `omega4Perm m` and Structural Non-Triviality -/

public def omega4FunVal (m i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then m + 5
  else if i = 2 then 0
  else if i < m + 4 then i
  else if i = m + 4 then m + 6
  else if i = m + 5 then m + 4
  else 2

public def omega4InvVal (m v : ℕ) : ℕ :=
  if v = 0 then 2
  else if v = 1 then 0
  else if v = 2 then m + 6
  else if v < m + 4 then v
  else if v = m + 4 then m + 5
  else if v = m + 5 then 1
  else m + 4

/-- Orbit #4 infinite inflation family `ω₄(m) ∈ S_{m+7}`:
0-based `(1, m+5, 0, 3, 4, ..., m+3, m+6, m+4, 2)`. At `m = 0`, `omega4Perm 0 = perm2614753`. -/
public def omega4Perm (m : ℕ) : Perm (Fin (m + 7)) where
  toFun i := ⟨omega4FunVal m i.val, by have := i.isLt; unfold omega4FunVal; split_ifs <;> omega⟩
  invFun v := ⟨omega4InvVal m v.val, by have := v.isLt; unfold omega4InvVal; split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt; ext; change omega4InvVal m (omega4FunVal m i.val) = i.val
    unfold omega4FunVal; split_ifs <;> (unfold omega4InvVal; split_ifs <;> first | contradiction | omega)
  right_inv v := by
    have hv := v.isLt; ext; change omega4FunVal m (omega4InvVal m v.val) = v.val
    unfold omega4InvVal; split_ifs <;> (unfold omega4FunVal; split_ifs <;> first | contradiction | omega)

public lemma omega4Perm_zero : omega4Perm 0 = perm2614753 := by
  ext i; fin_cases i <;> rfl

private lemma omega4Perm_apply_val (m : ℕ) (i : Fin (m + 7)) :
    (omega4Perm m i).val = omega4FunVal m i.val := rfl

private lemma omega4Perm_symm_val (m : ℕ) (v : Fin (m + 7)) :
    ((omega4Perm m).symm v).val = omega4InvVal m v.val := rfl

private def liftO4Val {m : ℕ} (x : Fin (m + 4)) : Fin (m + 7) := ⟨x.val + 3, by have := x.isLt; omega⟩

private lemma liftO4Val_val {m : ℕ} (x : Fin (m + 4)) : (liftO4Val x).val = x.val + 3 := rfl

private lemma liftO4Val_strictMono {m : ℕ} {x y : Fin (m + 4)} :
    liftO4Val x < liftO4Val y ↔ x < y := by
  simp only [Fin.lt_def, liftO4Val_val]; omega

private lemma liftO4Val_injective {m : ℕ} : Function.Injective (@liftO4Val m) := by
  intro x y h; apply Fin.ext; have := congrArg Fin.val h; simp only [liftO4Val_val] at this; omega

private lemma exists_liftO4Val_of_ge {m : ℕ} {v : Fin (m + 7)} (hv : 3 ≤ v.val) :
    ∃ x : Fin (m + 4), liftO4Val x = v :=
  ⟨⟨v.val - 3, by have := v.isLt; omega⟩, Fin.ext (by simp [liftO4Val_val]; omega)⟩

public lemma mem_invSet_omega4Perm (m : ℕ) (a b : Fin (m + 7)) :
    (a, b) ∈ invSet (omega4Perm m) ↔
      a < b ∧
        ((a.val = 0 ∧ (b.val = 1 ∨ b.val = m + 5)) ∨
         a.val = 2 ∨
         (3 ≤ a.val ∧ a.val ≤ m + 4 ∧ b.val = m + 5) ∨
         (a.val = m + 4 ∧ b.val = m + 6)) := by
  rw [mem_invSet_mk]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨hab, hpos⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab; have hplt := Fin.lt_def.mp hpos
    rw [omega4Perm_symm_val, omega4Perm_symm_val] at hplt
    unfold omega4InvVal at hplt; split_ifs at hplt <;> omega
  · rintro ⟨hab, hcond⟩; refine ⟨hab, ?_⟩
    have hlt := Fin.lt_def.mp hab
    rw [Fin.lt_def, omega4Perm_symm_val, omega4Perm_symm_val]
    unfold omega4InvVal; split_ifs <;> omega

private lemma mem_invSet_omega4Perm_liftO4Val (m : ℕ) (x y : Fin (m + 4)) :
    (liftO4Val x, liftO4Val y) ∈ invSet (omega4Perm m) ↔ (x, y) ∈ invSet (core3142 m) := by
  rw [mem_invSet_omega4Perm, mem_invSet_core3142, liftO4Val_strictMono]
  simp only [liftO4Val_val]
  have hx := x.isLt; have hy := y.isLt
  constructor <;> (rintro ⟨hxy, h⟩; refine ⟨hxy, ?_⟩; omega)

public theorem not_isSeparable_omega4Perm (m : ℕ) : ¬ IsSeparable (omega4Perm m) := by
  intro hsep
  apply hsep.2
  -- Witness `3142` at indices `(1, 2, m+4, m+5)` with values `(m+5, 0, m+6, m+4)`!
  let f : Fin 4 → Fin (m + 7) :=
    ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m + 4, by omega⟩, ⟨m + 5, by omega⟩]
  have hf_mono : StrictMono f := by
    intro a b hab
    change (f a).val < (f b).val
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab ⊢ <;> simp at hab ⊢
  refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_⟩
  intro a b
  have hv0 : (omega4Perm m (f 0)).val = m + 5 := by
    rw [omega4Perm_apply_val]; simp [f, omega4FunVal]
  have hv1 : (omega4Perm m (f 1)).val = 0 := by
    rw [omega4Perm_apply_val]; simp [f, omega4FunVal]
  have hv2 : (omega4Perm m (f 2)).val = m + 6 := by
    rw [omega4Perm_apply_val]; dsimp [f]; unfold omega4FunVal
    simp only [show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
      lt_irrefl, ↓reduceIte]
  have hv3 : (omega4Perm m (f 3)).val = m + 4 := by
    rw [omega4Perm_apply_val]; dsimp [f]; unfold omega4FunVal
    simp only [show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega,
      show ¬ m + 5 < m + 4 by omega, show m + 5 ≠ m + 4 by omega, ↓reduceIte]
  change (omega4Perm m (f a)).val < (omega4Perm m (f b)).val ↔ (pattern3142 a).val < (pattern3142 b).val
  fin_cases a <;> fin_cases b <;> simp [hv0, hv1, hv2, hv3, pattern3142_apply]

public theorem not_involution_omega4Perm (m : ℕ) : (omega4Perm m)⁻¹ ≠ omega4Perm m := by
  intro h
  have h1 := congrArg (fun f : Perm (Fin (m + 7)) ↦ (f ⟨0, by omega⟩).val) h
  have hinv0 : ((omega4Perm m)⁻¹ ⟨0, by omega⟩).val = 2 := rfl
  have hval0 : (omega4Perm m ⟨0, by omega⟩).val = 1 := rfl
  rw [hinv0, hval0] at h1; omega

public theorem not_rcInvolution_omega4Perm (m : ℕ) :
    (omega4Perm m)⁻¹ ≠ reversePerm * omega4Perm m * reversePerm := by
  intro h
  have h1 := congrArg (fun f : Perm (Fin (m + 7)) ↦ (f ⟨0, by omega⟩).val) h
  change ((omega4Perm m).symm ⟨0, by omega⟩).val =
      (reversePerm (omega4Perm m (reversePerm ⟨0, by omega⟩))).val at h1
  rw [omega4Perm_symm_val] at h1
  have hrev0 : reversePerm (⟨0, by omega⟩ : Fin (m + 7)) = ⟨m + 6, by omega⟩ := by
    apply Fin.ext; simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev]; omega
  rw [hrev0] at h1
  have hom : omega4Perm m ⟨m + 6, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext; rw [omega4Perm_apply_val]; dsimp only; unfold omega4FunVal
    simp only [show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega,
      show ¬ m + 6 < m + 4 by omega, show m + 6 ≠ m + 4 by omega, show m + 6 ≠ m + 5 by omega, ↓reduceIte]
  rw [hom] at h1
  simp only [reversePerm, Equiv.coe_fn_mk, Fin.val_rev, omega4InvVal, ↓reduceIte] at h1
  omega

/-- For EVERY `m : ℕ`, `Lambda (omega4Perm m)` is **NOT self-dual**
(`adjPosDescentCount = 1 ≠ 0 = adjValDescentCount`). -/
public theorem not_isSelfDualLowerInterval_omega4Perm (m : ℕ) :
    ¬ IsSelfDualLowerInterval (omega4Perm m) := by
  have hpos : adjPosDescentCount (omega4Perm m) = 1 := by
    rw [adjPosDescentCount_eq]
    have hfilt : ((Finset.univ : Finset (Fin (m + 7))).filter fun i ↦
        ∃ hi : i.val + 2 < m + 7,
          omega4Perm m ⟨i.val + 1, by omega⟩ < omega4Perm m i ∧
          omega4Perm m ⟨i.val + 2, hi⟩ < omega4Perm m ⟨i.val + 1, by omega⟩) =
        {⟨m + 4, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, h1, h2⟩
        have h1' := Fin.lt_def.mp h1
        have h2' := Fin.lt_def.mp h2
        rw [omega4Perm_apply_val, omega4Perm_apply_val] at h1' h2'
        dsimp only at h1' h2'
        by_cases h0 : i.val = 0
        · unfold omega4FunVal at h1'
          simp only [h0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at h1'; omega
        · by_cases h1c : i.val = 1
          · unfold omega4FunVal at h2'
            simp only [h1c, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at h2'
            by_cases hm0 : 3 < m + 4
            · simp only [hm0, ↓reduceIte] at h2'; omega
            · omega
          · by_cases h2c : i.val = 2
            · unfold omega4FunVal at h1'
              simp only [h2c, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
                show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
                show (3 : ℕ) < m + 4 by omega, ↓reduceIte] at h1'; omega
            · by_cases h3 : i.val < m + 3
              · unfold omega4FunVal at h1'
                simp only [h0, h1c, h2c, show i.val < m + 4 by omega,
                  show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega, show i.val + 1 ≠ 2 by omega,
                  show i.val + 1 < m + 4 by omega, ↓reduceIte] at h1'; omega
              · by_cases h4 : i.val = m + 3
                · unfold omega4FunVal at h1'
                  simp only [h4, show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
                    show m + 3 < m + 4 by omega, show m + 3 + 1 ≠ 0 by omega, show m + 3 + 1 ≠ 1 by omega,
                    show m + 3 + 1 ≠ 2 by omega, show ¬ m + 3 + 1 < m + 4 by omega,
                    show m + 3 + 1 = m + 4 by omega, ↓reduceIte] at h1'; omega
                · exact Fin.ext (by dsimp; omega)
      · rintro rfl
        refine ⟨by dsimp; omega, ?_, ?_⟩
        · rw [Fin.lt_def, omega4Perm_apply_val, omega4Perm_apply_val]; dsimp only; unfold omega4FunVal
          simp only [show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
            lt_irrefl, show m + 4 + 1 ≠ 0 by omega, show m + 4 + 1 ≠ 1 by omega,
            show m + 4 + 1 ≠ 2 by omega, show ¬ m + 4 + 1 < m + 4 by omega,
            show m + 4 + 1 ≠ m + 4 by omega, show m + 4 + 1 = m + 5 by omega, ↓reduceIte]; omega
        · rw [Fin.lt_def, omega4Perm_apply_val, omega4Perm_apply_val]; dsimp only; unfold omega4FunVal
          simp only [show m + 4 + 1 ≠ 0 by omega, show m + 4 + 1 ≠ 1 by omega,
            show m + 4 + 1 ≠ 2 by omega, show ¬ m + 4 + 1 < m + 4 by omega,
            show m + 4 + 1 ≠ m + 4 by omega, show m + 4 + 1 = m + 5 by omega,
            show m + 4 + 2 ≠ 0 by omega, show m + 4 + 2 ≠ 1 by omega,
            show m + 4 + 2 ≠ 2 by omega, show ¬ m + 4 + 2 < m + 4 by omega,
            show m + 4 + 2 ≠ m + 4 by omega, show m + 4 + 2 ≠ m + 5 by omega, ↓reduceIte]; omega
    rw [hfilt, Finset.card_singleton]
  have hval : adjValDescentCount (omega4Perm m) = 0 := by
    unfold adjValDescentCount adjValDescentSet
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rintro ⟨hv2, h1, h2⟩
    have h1' := Fin.lt_def.mp (mem_invSet_mk.mp h1).2
    have h2' := Fin.lt_def.mp (mem_invSet_mk.mp h2).2
    change ((omega4Perm m).symm ⟨v.val + 1, _⟩).val < ((omega4Perm m).symm v).val at h1'
    change ((omega4Perm m).symm ⟨v.val + 2, _⟩).val < ((omega4Perm m).symm ⟨v.val + 1, _⟩).val at h2'
    rw [omega4Perm_symm_val, omega4Perm_symm_val] at h1' h2'
    dsimp only at h1' h2'
    by_cases h0 : v.val = 0
    · unfold omega4InvVal at h2'
      simp only [h0, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h2'; omega
    · by_cases h1c : v.val = 1
      · unfold omega4InvVal at h1'
        simp only [h1c, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h1'; omega
      · by_cases h2c : v.val = 2
        · unfold omega4InvVal at h2'
          simp only [h2c, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
            show (3 : ℕ) < m + 4 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
            show (4 : ℕ) ≠ 2 by omega, ↓reduceIte] at h2'
          by_cases hm0 : 4 < m + 4
          · simp only [hm0, ↓reduceIte] at h2'; omega
          · have hm : m = 0 := by omega
            subst hm; simp only [show ¬ (4 : ℕ) < 4 by omega, ↓reduceIte] at h2'; omega
        · by_cases h3 : v.val < m + 3
          · unfold omega4InvVal at h1'
            simp only [h0, h1c, h2c, show v.val < m + 4 by omega,
              show v.val + 1 ≠ 0 by omega, show v.val + 1 ≠ 1 by omega, show v.val + 1 ≠ 2 by omega,
              show v.val + 1 < m + 4 by omega, ↓reduceIte] at h1'; omega
          · by_cases h4 : v.val = m + 3
            · unfold omega4InvVal at h1'
              simp only [h4, show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
                show m + 3 < m + 4 by omega, show m + 3 + 1 ≠ 0 by omega, show m + 3 + 1 ≠ 1 by omega,
                show m + 3 + 1 ≠ 2 by omega, show ¬ m + 3 + 1 < m + 4 by omega,
                show m + 3 + 1 = m + 4 by omega, ↓reduceIte] at h1'; omega
            · have h5 : v.val = m + 4 := by omega
              unfold omega4InvVal at h2'
              simp only [h5, show m + 4 + 1 ≠ 0 by omega, show m + 4 + 1 ≠ 1 by omega,
                show m + 4 + 1 ≠ 2 by omega, show ¬ m + 4 + 1 < m + 4 by omega,
                show m + 4 + 1 ≠ m + 4 by omega, show m + 4 + 1 = m + 5 by omega,
                show m + 4 + 2 ≠ 0 by omega, show m + 4 + 2 ≠ 1 by omega,
                show m + 4 + 2 ≠ 2 by omega, show ¬ m + 4 + 2 < m + 4 by omega,
                show m + 4 + 2 ≠ m + 4 by omega, show m + 4 + 2 ≠ m + 5 by omega, ↓reduceIte] at h2'; omega
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  omega

/-! ## Section 4: Exact Uniform 3-Element Peeling `{2, 1, 0}` & `rankGenLower_omega4Perm` -/

/-- **Main Exact Rank Generating Function Theorem for `omega4Perm m`**:
for EVERY `m : ℕ`,
$$F(\Lambda_{\omega_4(m)}, q) = [2]_q \cdot \mathrm{omega4Quot}(m)
  = [2]_q \Bigl([m+5]_q [m+3]_q + q^2 [m+5]_q [m+2]_q + q^{m+5} [m+4]_q\Bigr).$$ -/
public theorem rankGenLower_omega4Perm (m : ℕ) :
    rankGenLower (omega4Perm m) = qInt 2 * omega4Quot m := by
  classical
  let T : Finset (Perm (Fin (m + 4)) × Fin (m + 6) × Fin (m + 7)) :=
    (lowerInterval (core3142 m) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦
      (t.2.1.val ≤ 1 ∧ 2 ≤ t.2.2.val) ∨
      (t.2.1.val = 2 ∧ (t.1 ⟨0, by omega⟩).val = m + 2 ∧ 3 ≤ t.2.2.val)
  let pos1 : Fin (m + 5) := ⟨0, by omega⟩
  let mkFun (t : Perm (Fin (m + 4)) × Fin (m + 6) × Fin (m + 7)) : Fin (m + 7) → Fin (m + 7) :=
    insertFin t.2.2 ⟨2, by omega⟩
      (insertFin t.2.1 ⟨0, by omega⟩
        (insertFin pos1 ⟨1, by omega⟩ (fun p : Fin (m + 4) ↦ liftO4Val (t.1 p))))
  have hmkFun_inj : ∀ t, Function.Injective (mkFun t) := by
    rintro ⟨v, c, j⟩ p₁ p₂ h
    dsimp only [mkFun] at h
    by_cases hp₁ : p₁ = j <;> by_cases hp₂ : p₂ = j
    · rw [hp₁, hp₂]
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [hp₁, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₂ : q₂ = c
      · rw [hq₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 2 = 0 at this; omega
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove] at h
        by_cases hr₂ : r₂ = pos1
        · rw [hr₂, insertFin_apply_same] at h; have := congrArg Fin.val h; change 2 = 1 at this; omega
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove] at h; have := congrArg Fin.val h; rw [liftO4Val_val] at this; change 2 = _ at this; omega
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      rw [hp₂, insertFin_apply_same, insertFin_apply_succAbove] at h
      by_cases hq₁ : q₁ = c
      · rw [hq₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 0 = 2 at this; omega
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [insertFin_apply_succAbove] at h
        by_cases hr₁ : r₁ = pos1
        · rw [hr₁, insertFin_apply_same] at h; have := congrArg Fin.val h; change 1 = 2 at this; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [insertFin_apply_succAbove] at h; have := congrArg Fin.val h; rw [liftO4Val_val] at this; change _ = 2 at this; omega
    · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp₁
      obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp₂
      rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
      congr 1
      by_cases hq₁ : q₁ = c <;> by_cases hq₂ : q₂ = c
      · rw [hq₁, hq₂]
      · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [hq₁, insertFin_apply_same, insertFin_apply_succAbove] at h
        by_cases hr₂ : r₂ = pos1
        · rw [hr₂, insertFin_apply_same] at h; have hv : 0 = 1 := congrArg Fin.val h; omega
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove] at h; have hv : 0 = (liftO4Val (v s₂)).val := congrArg Fin.val h
          rw [liftO4Val_val] at hv; omega
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        rw [hq₂, insertFin_apply_same, insertFin_apply_succAbove] at h
        by_cases hr₁ : r₁ = pos1
        · rw [hr₁, insertFin_apply_same] at h; have hv : 1 = 0 := congrArg Fin.val h; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [insertFin_apply_succAbove] at h; have hv : (liftO4Val (v s₁)).val = 0 := congrArg Fin.val h
          rw [liftO4Val_val] at hv; omega
      · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hq₁
        obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hq₂
        rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
        congr 1
        by_cases hr₁ : r₁ = pos1 <;> by_cases hr₂ : r₂ = pos1
        · rw [hr₁, hr₂]
        · obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [hr₁, insertFin_apply_same, insertFin_apply_succAbove] at h
          have hv : 1 = (liftO4Val (v s₂)).val := congrArg Fin.val h; rw [liftO4Val_val] at hv; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          rw [hr₂, insertFin_apply_same, insertFin_apply_succAbove] at h
          have hv : (liftO4Val (v s₁)).val = 1 := congrArg Fin.val h; rw [liftO4Val_val] at hv; omega
        · obtain ⟨s₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
          obtain ⟨s₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
          rw [insertFin_apply_succAbove, insertFin_apply_succAbove] at h
          congr 1; exact v.injective (liftO4Val_injective h)
  let mkPerm (t : Perm (Fin (m + 4)) × Fin (m + 6) × Fin (m + 7)) : Perm (Fin (m + 7)) :=
    Equiv.ofBijective (mkFun t) ((Finite.injective_iff_bijective).mp (hmkFun_inj t))
  have hsymm2 : ∀ v c j, (mkPerm (v, c, j)).symm ⟨2, by omega⟩ = j := by
    intro v c j; apply (mkPerm (v, c, j)).injective; rw [Equiv.apply_symm_apply]
    change ⟨2, by omega⟩ = mkFun (v, c, j) j; simp [mkFun, insertFin_apply_same]
  have hsymm0 : ∀ v c j, (mkPerm (v, c, j)).symm ⟨0, by omega⟩ = j.succAbove c := by
    intro v c j; apply (mkPerm (v, c, j)).injective; rw [Equiv.apply_symm_apply]
    change ⟨0, by omega⟩ = mkFun (v, c, j) (j.succAbove c)
    simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
  have hsymm1 : ∀ v c j, (mkPerm (v, c, j)).symm ⟨1, by omega⟩ = j.succAbove (c.succAbove pos1) := by
    intro v c j; apply (mkPerm (v, c, j)).injective; rw [Equiv.apply_symm_apply]
    change ⟨1, by omega⟩ = mkFun (v, c, j) (j.succAbove (c.succAbove pos1))
    simp [mkFun, insertFin_apply_succAbove, insertFin_apply_same]
  have hsymmLift : ∀ v c j x,
      (mkPerm (v, c, j)).symm (liftO4Val x) = j.succAbove (c.succAbove (pos1.succAbove (v.symm x))) := by
    intro v c j x; apply (mkPerm (v, c, j)).injective; rw [Equiv.apply_symm_apply]
    change liftO4Val x = mkFun (v, c, j) (j.succAbove (c.succAbove (pos1.succAbove (v.symm x))))
    simp [mkFun, insertFin_apply_succAbove]
  -- Uniform length formula on `T`: `length (mkPerm (v, c, j)) = length v + c.val + (j.val - 2)`!
  have hmkPerm_length : ∀ t ∈ T, length (mkPerm t) = length t.1 + t.2.1.val + (t.2.2.val - 2) := by
    rintro ⟨v, c, j⟩ ht
    have hcond := (Finset.mem_filter.mp ht).2
    dsimp only at hcond ⊢
    have hcj : c.val < j.val ∧ (c.succAbove pos1).val < j.val := by
      rcases hcond with ⟨hc1, hj2⟩ | ⟨hc2, _, hj3⟩
      · refine ⟨by omega, ?_⟩
        by_cases hc0 : c.val = 0
        · rw [Fin.succAbove_of_le_castSucc c pos1 (Fin.le_def.mpr (by dsimp [pos1]; omega))]
          change (0 : ℕ) + 1 < j.val; omega
        · rw [Fin.succAbove_of_castSucc_lt c pos1 (Fin.lt_def.mpr (by dsimp [pos1]; omega))]
          change (0 : ℕ) < j.val; omega
      · refine ⟨by omega, ?_⟩
        rw [Fin.succAbove_of_castSucc_lt c pos1 (Fin.lt_def.mpr (by dsimp [pos1]; omega))]
        change (0 : ℕ) < j.val; omega
    rw [← funcInv_perm (mkPerm (v, c, j))]
    let f1 : Fin (m + 5) → Fin (m + 7) := insertFin pos1 ⟨1, by omega⟩ (fun p : Fin (m + 4) ↦ liftO4Val (v p))
    let f2 : Fin (m + 6) → Fin (m + 7) := insertFin c ⟨0, by omega⟩ f1
    change funcInv (insertFin j ⟨2, by omega⟩ f2) = _
    rw [funcInv_insertFin, funcInv_insertFin, funcInv_insertFin]
    have hA : funcInv (fun p : Fin (m + 4) ↦ liftO4Val (v p)) = length v := by
      rw [← funcInv_perm v]; unfold funcInv
      exact congrArg Finset.card (by ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, liftO4Val_strictMono])
    have hB1 : ((Finset.univ : Finset (Fin (m + 4))).filter fun p ↦
        p.val < pos1.val ∧ ⟨1, by omega⟩ < liftO4Val (v p)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ ⟨hp, _⟩; dsimp [pos1] at hp; omega
    have hB2 : ((Finset.univ : Finset (Fin (m + 4))).filter fun p ↦
        pos1.val ≤ p.val ∧ liftO4Val (v p) < ⟨1, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ ⟨_, hlt⟩
      have hv : (liftO4Val (v p)).val < 1 := Fin.lt_def.mp hlt; rw [liftO4Val_val] at hv; omega
    have hC1 : ((Finset.univ : Finset (Fin (m + 5))).filter fun q ↦
        q.val < c.val ∧ ⟨0, by omega⟩ < f1 q).card = c.val := by
      have hall : ∀ q : Fin (m + 5), ⟨0, by omega⟩ < f1 q := by
        intro q; by_cases hq : q = pos1
        · rw [hq]; simp only [f1, insertFin_apply_same]; exact Fin.lt_def.mpr (show (0 : ℕ) < 1 by omega)
        · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
          simp only [f1, insertFin_apply_succAbove]
          exact Fin.lt_def.mpr (show 0 < (liftO4Val (v p)).val by rw [liftO4Val_val]; omega)
      calc _ = (Finset.range c.val).card := by
            symm
            refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := c.isLt; omega⟩) ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hall _⟩
            · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
            · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.1, Fin.ext rfl⟩
        _ = c.val := Finset.card_range _
    have hC2 : ((Finset.univ : Finset (Fin (m + 5))).filter fun q ↦
        c.val ≤ q.val ∧ f1 q < ⟨0, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro q _ h; exact absurd (Fin.lt_def.mp h.2) (by dsimp; omega)
    have hf2_lt2 : ∀ q : Fin (m + 6), f2 q < ⟨2, by omega⟩ ↔ q = c ∨ q = c.succAbove pos1 := by
      intro q
      by_cases hq : q = c
      · subst hq; simp only [f2, insertFin_apply_same, true_or, iff_true]; exact Fin.lt_def.mpr (show (0 : ℕ) < 2 by omega)
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        simp only [f2, insertFin_apply_succAbove, Fin.succAbove_ne c r, false_or, Fin.succAbove_right_inj]
        by_cases hr : r = pos1
        · subst hr; simp only [f1, insertFin_apply_same, iff_true]; exact Fin.lt_def.mpr (show (1 : ℕ) < 2 by omega)
        · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
          simp only [f1, insertFin_apply_succAbove, Fin.succAbove_ne pos1 p, iff_false]
          intro hlt; have hv : (liftO4Val (v p)).val < 2 := Fin.lt_def.mp hlt; rw [liftO4Val_val] at hv; omega
    have hf2_ne2 : ∀ q : Fin (m + 6), f2 q ≠ ⟨2, by omega⟩ := by
      intro q hq
      by_cases hc : q = c
      · rw [hc] at hq; simp [f2, insertFin_apply_same] at hq
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hc
        simp only [f2, insertFin_apply_succAbove] at hq
        by_cases hr : r = pos1
        · rw [hr] at hq; simp [f1, insertFin_apply_same] at hq
        · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
          simp only [f1, insertFin_apply_succAbove] at hq
          have hv : (liftO4Val (v p)).val = 2 := congrArg Fin.val hq; rw [liftO4Val_val] at hv; omega
    have hD1 : ((Finset.univ : Finset (Fin (m + 6))).filter fun q ↦
        q.val < j.val ∧ ⟨2, by omega⟩ < f2 q).card = j.val - 2 := by
      let Slt := (Finset.univ : Finset (Fin (m + 6))).filter fun q ↦ q.val < j.val
      have hSlt_card : Slt.card = j.val := by
        calc Slt.card = (Finset.range j.val).card := by
              symm
              refine Finset.card_bij (fun a ha ↦ ⟨a, by rw [Finset.mem_range] at ha; have := j.isLt; omega⟩) ?_ ?_ ?_
              · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
              · intro q hq; exact ⟨q.val, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, Fin.ext rfl⟩
          _ = j.val := Finset.card_range _
      have heq_erase :
          ((Finset.univ : Finset (Fin (m + 6))).filter fun q ↦ q.val < j.val ∧ ⟨2, by omega⟩ < f2 q) =
          (Slt.erase c).erase (c.succAbove pos1) := by
        ext q; simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hqj, hgt⟩
          have hnot : ¬ (f2 q < ⟨2, by omega⟩) := not_lt.mpr (le_of_lt hgt)
          rw [hf2_lt2] at hnot; push Not at hnot
          exact ⟨hnot.2, hnot.1, hqj⟩
        · rintro ⟨hne1, hne0, hqj⟩
          refine ⟨hqj, lt_of_le_of_ne (not_lt.mp ?_) (hf2_ne2 q).symm⟩
          rw [hf2_lt2]; rintro (rfl | rfl) <;> contradiction
      have hc_mem : c ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj.1⟩
      have h1_mem : c.succAbove pos1 ∈ Slt.erase c :=
        Finset.mem_erase.mpr ⟨Fin.succAbove_ne c pos1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj.2⟩⟩
      rw [heq_erase, Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem hc_mem, hSlt_card]; omega
    have hD2 : ((Finset.univ : Finset (Fin (m + 6))).filter fun q ↦
        j.val ≤ q.val ∧ f2 q < ⟨2, by omega⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ ⟨hge, hlt⟩
      rcases (hf2_lt2 q).mp hlt with rfl | rfl <;> omega
    rw [hA, hB1, hB2, hC1, hC2, hD1, hD2]; omega
  -- Biject `T` onto `lowerInterval (omega4Perm m)`!
  have hbij_sum :
      rankGenLower (omega4Perm m) =
        ∑ t ∈ T, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + t.2.1.val + (t.2.2.val - 2)) := by
    rw [rankGenLower]; symm
    refine Finset.sum_bij (fun t _ ↦ mkPerm t) ?_ ?_ ?_ ?_
    · -- Maps `T` into `lowerInterval (omega4Perm m)`
      rintro ⟨v, c, j⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hcond⟩
      dsimp only at hcond
      have hv_sub := mem_lowerInterval.mp (Finset.mem_product.mp ht_mem).1
      rw [mem_lowerInterval]; intro ⟨a, b⟩ hab
      rcases mem_invSet_mk.mp hab with ⟨hlt, hpos⟩
      have ha := a.isLt; have hb := b.isLt; have hltv := Fin.lt_def.mp hlt
      by_cases ha0 : a.val = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq, hsymm0] at hpos
        by_cases hb1 : b.val = 1
        · rw [mem_invSet_omega4Perm]; exact ⟨hlt, Or.inl ⟨ha0, Or.inl hb1⟩⟩
        · by_cases hb2 : b.val = 2
          · exfalso
            rw [show b = ⟨2, by omega⟩ from Fin.ext hb2, hsymm2] at hpos
            have hlt' : j.val ≤ c.val := (lt_succAbove_iff j c).mp hpos
            rcases hcond with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
          · obtain ⟨y, hy⟩ := exists_liftO4Val_of_ge (by omega : 3 ≤ b.val)
            rw [← hy, hsymmLift] at hpos
            have hlt' := (succAbove_lt_iff c (pos1.succAbove (v.symm y))).mp
              (Fin.succAbove_lt_succAbove_iff.mp hpos)
            rw [Fin.succAbove_of_le_castSucc pos1 _ (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hlt'
            dsimp at hlt'
            rcases hcond with ⟨hc1, _⟩ | ⟨hc2, hv0, _⟩
            · omega
            · have hvsy : v.symm y = ⟨0, by omega⟩ := Fin.ext (by omega)
              have hy_val : y.val = m + 2 := by
                have := congrArg (fun p ↦ (v p).val) hvsy; rw [v.apply_symm_apply] at this; omega
              have hbv : b.val = m + 5 := by have := congrArg Fin.val hy; rw [liftO4Val_val] at this; omega
              rw [mem_invSet_omega4Perm]; exact ⟨hlt, Or.inl ⟨ha0, Or.inr hbv⟩⟩
      · by_cases ha1 : a.val = 1
        · exfalso
          have ha_eq : a = ⟨1, by omega⟩ := Fin.ext ha1
          rw [ha_eq, hsymm1] at hpos
          by_cases hb2 : b.val = 2
          · rw [show b = ⟨2, by omega⟩ from Fin.ext hb2, hsymm2] at hpos
            have hlt' := (lt_succAbove_iff j (c.succAbove pos1)).mp hpos
            rcases hcond with ⟨hc1, hj2⟩ | ⟨hc2, _, hj3⟩
            · by_cases hc0 : c.val = 0
              · rw [Fin.succAbove_of_le_castSucc c pos1 (Fin.le_def.mpr (by dsimp [pos1]; omega))] at hlt'
                change j.val ≤ 0 + 1 at hlt'; omega
              · rw [Fin.succAbove_of_castSucc_lt c pos1 (Fin.lt_def.mpr (by dsimp [pos1]; omega))] at hlt'
                change j.val ≤ 0 at hlt'; omega
            · rw [Fin.succAbove_of_castSucc_lt c pos1 (Fin.lt_def.mpr (by dsimp [pos1]; omega))] at hlt'
              change j.val ≤ 0 at hlt'; omega
          · obtain ⟨y, hy⟩ := exists_liftO4Val_of_ge (by omega : 3 ≤ b.val)
            rw [← hy, hsymmLift] at hpos
            have hlt' := Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos)
            have := (lt_succAbove_iff pos1 (v.symm y)).mpr (by dsimp [pos1]; omega)
            exact lt_asymm hlt' this
        · by_cases ha2 : a.val = 2
          · rw [mem_invSet_omega4Perm]; exact ⟨hlt, Or.inr (Or.inl ha2)⟩
          · obtain ⟨x, hx⟩ := exists_liftO4Val_of_ge (by omega : 3 ≤ a.val)
            obtain ⟨y, hy⟩ := exists_liftO4Val_of_ge (by omega : 3 ≤ b.val)
            rw [← hx, ← hy, mem_invSet_omega4Perm_liftO4Val]
            apply hv_sub; rw [mem_invSet_mk]
            refine ⟨liftO4Val_strictMono.mp (by rw [hx, hy]; exact hlt), ?_⟩
            rw [← hx, ← hy, hsymmLift, hsymmLift] at hpos
            exact Fin.succAbove_lt_succAbove_iff.mp
              (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp hpos))
    · -- Injective
      rintro ⟨v₁, c₁, j₁⟩ _ ⟨v₂, c₂, j₂⟩ _ heq
      have hj : j₁ = j₂ := by rw [← hsymm2 v₁ c₁ j₁, ← hsymm2 v₂ c₂ j₂, heq]
      subst hj
      have hc : c₁ = c₂ := Fin.succAbove_right_injective (p := j₁)
        (by rw [← hsymm0 v₁ c₁ j₁, ← hsymm0 v₂ c₂ j₁, heq])
      subst hc
      have hv : v₁ = v₂ := by
        apply Equiv.Perm.ext; intro p; apply liftO4Val_injective
        have h := congrArg (fun u : Perm (Fin (m + 7)) ↦ u (j₁.succAbove (c₁.succAbove (pos1.succAbove p)))) heq
        change mkFun (v₁, c₁, j₁) _ = mkFun (v₂, c₁, j₁) _ at h
        simpa [mkFun, insertFin_apply_succAbove] using h
      exact Prod.ext hv rfl
    · -- Surjective
      intro u hu
      have hsub := mem_lowerInterval.mp hu
      have hnot_inv : ∀ a b : Fin (m + 7), a < b → (a, b) ∉ invSet (omega4Perm m) → u.symm a < u.symm b := by
        intro a b hab hnot
        have hnot_u : (a, b) ∉ invSet u := fun h ↦ hnot (hsub h)
        rw [mem_invSet_mk] at hnot_u
        exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot_u ⟨hab, hlt⟩) (u.symm.injective.ne (ne_of_lt hab))
      let j := u.symm ⟨2, by omega⟩
      have h0ne : u.symm ⟨0, by omega⟩ ≠ j := fun h ↦ by
        have hv : 0 = 2 := congrArg Fin.val (u.symm.injective h); omega
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq h0ne
      have h1ne2 : u.symm ⟨1, by omega⟩ ≠ j := fun h ↦ by
        have hv : 1 = 2 := congrArg Fin.val (u.symm.injective h); omega
      obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq h1ne2
      have h1ne0 : q1 ≠ c := fun h ↦ by
        have h10 : u.symm ⟨1, by omega⟩ = u.symm ⟨0, by omega⟩ := by rw [← hq1, h, hc]
        have hv : 1 = 0 := congrArg Fin.val (u.symm.injective h10); omega
      obtain ⟨r1, hr1⟩ := Fin.exists_succAbove_eq h1ne0
      have hr1_full : j.succAbove (c.succAbove r1) = u.symm ⟨1, by omega⟩ := by rw [hr1, hq1]
      -- Forced `r1 = pos1 = 0` since `u.symm 1 < u.symm b` for all `b ≥ 3`!
      have hr1_eq : r1 = pos1 := by
        apply Fin.ext; dsimp [pos1]
        by_contra hne0
        let b := u (j.succAbove (c.succAbove pos1))
        have hb_ge3 : 3 ≤ b.val := by
          have hb2 : b.val ≠ 2 := fun h ↦
            Fin.succAbove_ne j _ (u.injective ((Fin.ext h).trans (u.apply_symm_apply _).symm))
          have hb0 : b.val ≠ 0 := fun h ↦ by
            have h1 : u (j.succAbove (c.succAbove pos1)) = u (j.succAbove c) := by
              rw [hc, u.apply_symm_apply]; exact Fin.ext h
            exact Fin.succAbove_ne c _ (Fin.succAbove_right_injective (u.injective h1))
          have hb1 : b.val ≠ 1 := fun h ↦ by
            have h1 : u (j.succAbove (c.succAbove pos1)) = u (j.succAbove (c.succAbove r1)) := by
              rw [hr1_full, u.apply_symm_apply]; exact Fin.ext h
            exact hne0 (congrArg Fin.val (Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective h1)))).symm
          omega
        have h1b : u.symm ⟨1, by omega⟩ < u.symm b := by
          apply hnot_inv ⟨1, by omega⟩ b (Fin.lt_def.mpr (show 1 < b.val by omega))
          rw [mem_invSet_omega4Perm]; rintro ⟨_, h⟩
          rcases h with ⟨h0, _⟩ | h2 | ⟨h3, _⟩ | ⟨h4, _⟩
          · change (1 : ℕ) = 0 at h0; omega
          · change (1 : ℕ) = 2 at h2; omega
          · change (3 : ℕ) ≤ 1 at h3; omega
          · change (1 : ℕ) = m + 4 at h4; omega
        rw [u.symm_apply_apply, ← hr1_full] at h1b
        have := Fin.lt_def.mp (Fin.succAbove_lt_succAbove_iff.mp (Fin.succAbove_lt_succAbove_iff.mp h1b))
        dsimp [pos1] at this; omega
      subst hr1_eq
      have hval_ex : ∀ p : Fin (m + 4), ∃ x : Fin (m + 4),
          liftO4Val x = u (j.succAbove (c.succAbove (pos1.succAbove p))) := by
        intro p; apply exists_liftO4Val_of_ge
        have hne2 : (u (j.succAbove (c.succAbove (pos1.succAbove p)))).val ≠ 2 := fun h ↦ by
          have h1 : u (j.succAbove (c.succAbove (pos1.succAbove p))) = ⟨2, by omega⟩ := Fin.ext h
          exact Fin.succAbove_ne j _ (u.injective (h1.trans (u.apply_symm_apply ⟨2, by omega⟩).symm))
        have hne0 : (u (j.succAbove (c.succAbove (pos1.succAbove p)))).val ≠ 0 := fun h ↦ by
          have h1 : u (j.succAbove (c.succAbove (pos1.succAbove p))) = u (j.succAbove c) := by
            rw [hc, u.apply_symm_apply]; exact Fin.ext h
          exact Fin.succAbove_ne c _ (Fin.succAbove_right_injective (u.injective h1))
        have hne1 : (u (j.succAbove (c.succAbove (pos1.succAbove p)))).val ≠ 1 := fun h ↦ by
          have h1 : u (j.succAbove (c.succAbove (pos1.succAbove p))) = u (j.succAbove (c.succAbove pos1)) := by
            rw [hr1_full, u.apply_symm_apply]; exact Fin.ext h
          exact Fin.succAbove_ne pos1 p (Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective h1)))
        omega
      let f : Fin (m + 4) → Fin (m + 4) := fun p ↦ Classical.choose (hval_ex p)
      have hf : ∀ p, liftO4Val (f p) = u (j.succAbove (c.succAbove (pos1.succAbove p))) :=
        fun p ↦ Classical.choose_spec (hval_ex p)
      have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
        have := congrArg liftO4Val h; rw [hf, hf] at this
        exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (Fin.succAbove_right_injective (u.injective this)))
      let v : Perm (Fin (m + 4)) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
      have hu_eq : mkPerm (v, c, j) = u := by
        ext p; change (mkFun (v, c, j) p).val = (u p).val
        dsimp only [mkFun]
        by_cases hp : p = j
        · rw [hp, insertFin_apply_same, u.apply_symm_apply]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
          rw [insertFin_apply_succAbove]
          by_cases hq : q = c
          · rw [hq, insertFin_apply_same, hc, u.apply_symm_apply]
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
            rw [insertFin_apply_succAbove]
            by_cases hr : r = pos1
            · rw [hr, insertFin_apply_same, hr1_full, u.apply_symm_apply]
            · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
              rw [insertFin_apply_succAbove]; exact congrArg Fin.val (hf s)
      have hv_low : v ∈ lowerInterval (core3142 m) := by
        rw [mem_lowerInterval]; intro ⟨x, y⟩ hxy
        rcases mem_invSet_mk.mp hxy with ⟨h1, h2⟩
        rw [← mem_invSet_omega4Perm_liftO4Val]
        apply hsub; rw [← hu_eq, mem_invSet_mk]
        refine ⟨liftO4Val_strictMono.mpr h1, ?_⟩
        rw [hsymmLift, hsymmLift]
        exact Fin.succAbove_lt_succAbove_iff.mpr
          (Fin.succAbove_lt_succAbove_iff.mpr (Fin.succAbove_lt_succAbove_iff.mpr h2))
      -- Check `(0, 2)` and `(1, 2)` are NOT inversions → `c < j` and `c.succAbove 0 < j`!
      have hc_lt_j : c.val < j.val := by
        have h02 : u.symm ⟨0, by omega⟩ < u.symm ⟨2, by omega⟩ :=
          hnot_inv ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (0 : ℕ) < 2 by omega))
            (by rw [mem_invSet_omega4Perm]; rintro ⟨_, h⟩
                rcases h with ⟨_, h1 | h5⟩ | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ <;> dsimp at * <;> omega)
        rw [← hc] at h02; exact (succAbove_lt_iff j c).mp h02
      have h1_lt_j : (c.succAbove pos1).val < j.val := by
        have h12 : u.symm ⟨1, by omega⟩ < u.symm ⟨2, by omega⟩ :=
          hnot_inv ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (show (1 : ℕ) < 2 by omega))
            (by rw [mem_invSet_omega4Perm]; rintro ⟨_, h⟩
                rcases h with ⟨h0, _⟩ | h2 | ⟨h3, _⟩ | ⟨h4, _⟩
                · change (1 : ℕ) = 0 at h0; omega
                · change (1 : ℕ) = 2 at h2; omega
                · change (3 : ℕ) ≤ 1 at h3; omega
                · change (1 : ℕ) = m + 4 at h4; omega)
        rw [← hr1_full] at h12; exact (succAbove_lt_iff j (c.succAbove pos1)).mp h12
      -- Check `c ≤ 2` (at most `1` and `m + 5` can precede `0`!), and if `c = 2`, `v 0 = m + 2`!
      have hcond : (c.val ≤ 1 ∧ 2 ≤ j.val) ∨ (c.val = 2 ∧ (v ⟨0, by omega⟩).val = m + 2 ∧ 3 ≤ j.val) := by
        by_cases hc1 : c.val ≤ 1
        · left; refine ⟨hc1, ?_⟩
          by_cases hc0 : c.val = 0
          · rw [Fin.succAbove_of_le_castSucc c pos1 (Fin.le_def.mpr (by dsimp [pos1]; omega))] at h1_lt_j
            change 0 + 1 < j.val at h1_lt_j; omega
          · omega
        · right
          -- For every `p : Fin (m + 4)` with `p.val + 1 < c.val`, `(0, liftO4Val (v p)) ∈ invSet u ⊆ invSet (omega4Perm m)`,
          -- which forces `(liftO4Val (v p)).val = m + 5`, i.e., `v p = m + 2`! By injectivity of `v`, at most ONE such `p` exists (`p = 0`)!
          have hpre_val : ∀ p : Fin (m + 4), p.val + 1 < c.val → (v p).val = m + 2 := by
            intro p hp
            have hinv : (⟨0, by omega⟩, liftO4Val (v p)) ∈ invSet (omega4Perm m) := by
              apply hsub; rw [← hu_eq, mem_invSet_mk]
              refine ⟨Fin.lt_def.mpr (by rw [liftO4Val_val]; dsimp; omega), ?_⟩
              rw [hsymm0, hsymmLift, v.symm_apply_apply]
              apply Fin.succAbove_lt_succAbove_iff.mpr
              rw [Fin.succAbove_of_le_castSucc pos1 p (Fin.le_def.mpr (by dsimp [pos1]; omega))]
              exact (succAbove_lt_iff c _).mpr (by dsimp; omega)
            rcases (mem_invSet_omega4Perm m _ _).mp hinv with ⟨_, h⟩
            rcases h with ⟨_, h1 | h5⟩ | h2 | ⟨h3, _⟩ | ⟨h4, _⟩
            · rw [liftO4Val_val] at h1; omega
            · rw [liftO4Val_val] at h5; omega
            · dsimp at h2; omega
            · dsimp at h3; omega
            · dsimp at h4; omega
          have hc2 : c.val = 2 := by
            by_contra hne2
            have hv0 := hpre_val ⟨0, by omega⟩ (show 0 + 1 < c.val by omega)
            have hv1 := hpre_val ⟨1, by omega⟩ (show 1 + 1 < c.val by omega)
            have heq01 := v.injective (Fin.ext (hv0.trans hv1.symm))
            have h01 : 0 = 1 := congrArg Fin.val heq01; omega
          exact ⟨hc2, hpre_val ⟨0, by omega⟩ (show 0 + 1 < c.val by omega), by omega⟩
      exact ⟨(v, c, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
         hcond⟩, hu_eq⟩
    · intro t ht; rw [hmkPerm_length t ht]
  rw [hbij_sum]
  -- Split `T` into `T1` (`c ≤ 1 ∧ 2 ≤ j`) and `T2` (`c = 2 ∧ v 0 = m + 2 ∧ 3 ≤ j`)!
  let T1 := T.filter fun t ↦ t.2.1.val ≤ 1
  let T2 := T.filter fun t ↦ t.2.1.val = 2
  have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : T = T1 ∪ T2 := by
    ext t; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht; rcases (Finset.mem_filter.mp ht).2 with ⟨h, _⟩ | ⟨h, _, _⟩
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  rw [hunion, Finset.sum_union hdisj]
  have hcore := rankGenLower_core3142_and_slice m
  -- Compute sum over `T1` = `qInt 2 * qInt (m + 5) * rankGenLower (core3142 m)`
  have hS1 :
      (∑ t ∈ T1, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + t.2.1.val + (t.2.2.val - 2))) =
      qInt 2 * qInt (m + 5) * (qInt (m + 3) + Polynomial.X ^ 2 * qInt (m + 2)) := by
    rw [← hcore.1, rankGenLower]
    let C1 := (Finset.univ : Finset (Fin (m + 6))).filter fun c ↦ c.val ≤ 1
    let J1 := (Finset.univ : Finset (Fin (m + 7))).filter fun j ↦ 2 ≤ j.val
    have hT1_eq : T1 = lowerInterval (core3142 m) ×ˢ (C1 ×ˢ J1) := by
      ext ⟨v, c, j⟩
      simp only [T1, T, C1, J1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨hv, ⟨hc1, hj2⟩ | ⟨hc2, _, _⟩⟩, hc1'⟩
        · exact ⟨hv, hc1, hj2⟩
        · omega
      · rintro ⟨hv, hc1, hj2⟩; exact ⟨⟨hv, Or.inl ⟨hc1, hj2⟩⟩, hc1⟩
    have hC1 : ∑ c ∈ C1, (Polynomial.X : Polynomial ℤ) ^ c.val = qInt 2 := by
      rw [qInt]
      refine Finset.sum_nbij' (fun c ↦ c.val) (fun a ↦ ⟨min a (m + 5), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro c hc; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hc).2; omega)
      · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro c _; exact Fin.ext (by dsimp; have := c.isLt; omega)
      · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
      · intro _ _; rfl
    have hJ1 : ∑ j ∈ J1, (Polynomial.X : Polynomial ℤ) ^ (j.val - 2) = qInt (m + 5) := by
      rw [qInt]
      refine Finset.sum_nbij' (fun j ↦ j.val - 2) (fun a ↦ ⟨min (a + 2) (m + 6), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_range.mpr (by omega)
      · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Fin.ext (by dsimp; omega)
      · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
      · intro _ _; rfl
    rw [hT1_eq, Finset.sum_product]
    calc ∑ v ∈ lowerInterval (core3142 m), ∑ cj ∈ C1 ×ˢ J1,
            (Polynomial.X : Polynomial ℤ) ^ (length v + cj.1.val + (cj.2.val - 2))
        = (∑ v ∈ lowerInterval (core3142 m), (Polynomial.X : Polynomial ℤ) ^ length v) *
            ((∑ c ∈ C1, (Polynomial.X : Polynomial ℤ) ^ c.val) *
              (∑ j ∈ J1, (Polynomial.X : Polynomial ℤ) ^ (j.val - 2))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_product, Finset.sum_mul (s := C1), Finset.mul_sum (s := C1)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
      _ = _ := by rw [hC1, hJ1]; ring
  -- Compute sum over `T2` = `X ^ (m + 5) * qInt 2 * qInt (m + 4)`
  have hS2 :
      (∑ t ∈ T2, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + t.2.1.val + (t.2.2.val - 2))) =
      Polynomial.X ^ (m + 5) * qInt 2 * qInt (m + 4) := by
    let V2 := (lowerInterval (core3142 m)).filter fun v ↦ (v ⟨0, by omega⟩).val = m + 2
    let J2 := (Finset.univ : Finset (Fin (m + 7))).filter fun j ↦ 3 ≤ j.val
    let c2 : Fin (m + 6) := ⟨2, by omega⟩
    have hJ2 : ∑ j ∈ J2, (Polynomial.X : Polynomial ℤ) ^ (j.val - 2) =
        Polynomial.X * qInt (m + 4) := by
      rw [qInt, Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ j.val - 3) (fun a ↦ ⟨min (a + 3) (m + 6), by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Finset.mem_range.mpr (by omega)
      · intro a ha; rw [Finset.mem_range] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; exact Fin.ext (by dsimp; omega)
      · intro a ha; rw [Finset.mem_range] at ha; dsimp; omega
      · intro j hj; have := (Finset.mem_filter.mp hj).2; rw [← pow_succ']; congr 1; omega
    calc ∑ t ∈ T2, (Polynomial.X : Polynomial ℤ) ^ (length t.1 + t.2.1.val + (t.2.2.val - 2))
        = ∑ p ∈ V2 ×ˢ J2, (Polynomial.X : Polynomial ℤ) ^ (length p.1 + 2 + (p.2.val - 2)) := by
          refine Finset.sum_nbij' (fun t ↦ (t.1, t.2.2)) (fun p ↦ (p.1, c2, p.2)) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨v, c, j⟩ ht
            rcases Finset.mem_filter.mp ht with ⟨htT, hc2⟩
            rcases Finset.mem_filter.mp htT with ⟨hprod, ⟨hc1, _⟩ | ⟨_, hv0, hj3⟩⟩
            · dsimp at hc1 hc2; omega
            · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hv0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj3⟩⟩
          · rintro ⟨v, j⟩ hp
            rcases Finset.mem_product.mp hp with ⟨hv, hj⟩
            rcases Finset.mem_filter.mp hv with ⟨hv_low, hv0⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hv_low, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
               Or.inr ⟨rfl, hv0, (Finset.mem_filter.mp hj).2⟩⟩, rfl⟩
          · rintro ⟨v, c, j⟩ ht; have := (Finset.mem_filter.mp ht).2
            exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp [c2] at this ⊢; omega)) rfl)
          · intro _ _; rfl
          · rintro ⟨v, c, j⟩ ht; have := (Finset.mem_filter.mp ht).2; dsimp at this; rw [this]
      _ = (∑ v ∈ V2, (Polynomial.X : Polynomial ℤ) ^ length v) *
            (Polynomial.X ^ 2 * ∑ j ∈ J2, (Polynomial.X : Polynomial ℤ) ^ (j.val - 2)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
      _ = _ := by
          rw [hcore.2, hJ2]
          have hpow : (Polynomial.X : Polynomial ℤ) ^ (m + 5) =
              Polynomial.X ^ (m + 2) * Polynomial.X ^ 2 * Polynomial.X := by
            rw [← pow_add, ← pow_succ]
          rw [hpow]; ring
  rw [hS1, hS2, omega4Quot]
  ring

/-! ## Section 5: Universal `F(-1) = 0`, Unimodality, and Prime-Degree Non-Cyclotomicity -/

/-- For EVERY `m : ℕ`, `F(Λ_{ω₄(m)}, -1) = 0` (the `P(-1) ≥ 0` barrier is blind to the entire family!). -/
public theorem eval_neg_one_rankGenLower_omega4Perm (m : ℕ) :
    (rankGenLower (omega4Perm m)).eval (-1) = 0 := by
  rw [rankGenLower_omega4Perm, Polynomial.eval_mul]
  have hq2 : (qInt 2).eval (-1) = 0 := by simp [qInt, Finset.sum_range_succ]
  rw [hq2, zero_mul]

/-- Exact cardinality of `Λ_{ω₄(m)}`: `F(Λ_{ω₄(m)}, 1) = 2 * (2 * (m + 4)^2 - 3)`. -/
public theorem eval_one_rankGenLower_omega4Perm (m : ℕ) :
    (rankGenLower (omega4Perm m)).eval 1 = 2 * (2 * ((m : ℤ) + 4) ^ 2 - 3) := by
  have hq : ∀ n : ℕ, (qInt n).eval 1 = (n : ℤ) := by
    intro n; simp [qInt]
  rw [rankGenLower_omega4Perm, omega4Quot]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, one_mul, hq]
  push_cast; ring

public theorem natDegree_rankGenLower_omega4Perm (m : ℕ) :
    (rankGenLower (omega4Perm m)).natDegree = 2 * m + 9 := by
  have hq2_deg : (qInt 2).natDegree = 1 := by
    have hq2 : qInt 2 = 1 + Polynomial.X := by simp [qInt, Finset.sum_range_succ]
    rw [hq2, add_comm]; exact Polynomial.natDegree_X_add_C 1
  rw [rankGenLower_omega4Perm,
      Polynomial.natDegree_mul (qInt_ne_zero (by omega)) (omega4Quot_ne_zero m),
      hq2_deg, natDegree_omega4Quot]
  omega

/-- For EVERY `m : ℕ`, `omega4Perm m` is **rank-symmetric AND rank-unimodal**. -/
public theorem isRankSymmetricUnimodal_omega4Perm (m : ℕ) :
    IsRankSymmetricUnimodal (omega4Perm m) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_omega4Perm]
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) (omega4Quot_ne_zero m)
    (nonnegPoly_qInt 2) (nonnegPoly_omega4Quot m)
    (symmetricUnimodalPoly_qInt (by omega)) (symmetricUnimodalPoly_omega4Quot m)

/-- For EVERY `m : ℕ`, `omega4Perm m` belongs to Problem **26(a)** (`IsRankSymmetric`). -/
public theorem isRankSymmetric_omega4Perm (m : ℕ) : IsRankSymmetric (omega4Perm m) :=
  (isRankSymmetricUnimodal_omega4Perm m).1

/-- **Universal Prime-Degree Obstruction for `omega4Perm m`**:
whenever a prime `p ≥ 2*m + 11` divides `2 * (m + 4)^2 - 3`, `F(Λ_{ω₄(m)}, q)` is **NOT**
a product of cyclotomic polynomials (**NOT in Problem 26(c)**), despite being rank-symmetric,
rank-unimodal, and satisfying `F(-1) = 0`! -/
public theorem not_isCyclotomicProduct_omega4Perm_of_prime_dvd {m p : ℕ}
    (hp : p.Prime) (hgt : 2 * m + 11 ≤ p) (hdvd : (p : ℤ) ∣ 2 * ((m : ℤ) + 4) ^ 2 - 3) :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm m)) := by
  intro hcyc
  have hpdvd : (p : ℤ) ∣ (rankGenLower (omega4Perm m)).eval 1 := by
    rw [eval_one_rankGenLower_omega4Perm]
    exact dvd_mul_of_dvd_right hdvd 2
  have hle := prime_le_natDegree_add_one_of_isCyclotomicProduct hcyc hp hpdvd
  rw [natDegree_rankGenLower_omega4Perm] at hle
  omega

/-- Certified concrete non-cyclotomic instances beyond the `P(-1) ≥ 0` barrier (`m = 0, 1, 2, 3, 5, 6, 7`):
`n = 7` (`p = 29`), `n = 8` (`p = 47`), `n = 9` (`p = 23`), `n = 10` (`p = 19`),
`n = 12` (`p = 53`), `n = 13` (`p = 197`), `n = 14` (`p = 239`). -/
public theorem not_isCyclotomicProduct_omega4Perm_one :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 1)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 47) (by decide) (by omega) ⟨1, by norm_num⟩

public theorem not_isCyclotomicProduct_omega4Perm_two :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 2)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 23) (by decide) (by omega) ⟨3, by norm_num⟩

public theorem not_isCyclotomicProduct_omega4Perm_three :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 3)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 19) (by decide) (by omega) ⟨5, by norm_num⟩

public theorem not_isCyclotomicProduct_omega4Perm_five :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 5)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 53) (by decide) (by omega) ⟨3, by norm_num⟩

public theorem not_isCyclotomicProduct_omega4Perm_six :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 6)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 197)
    (Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd1 hd2 ↦ by
      have hsq : d * d ≤ 197 := le_trans (Nat.mul_le_mul hd2 hd2) (Nat.sqrt_le 197)
      have : d ≤ 14 := by nlinarith
      interval_cases d <;> omega⟩)
    (by omega) ⟨1, by norm_num⟩

/-- Block sizes realizing `omega4Perm m` as `perm2614753[id_1, id_1, id_1, id_{m+1}, id_1, id_1, id_1]`. -/
public def sizeOmega4 (m : ℕ) : Fin 7 → ℕ := ![1, 1, 1, m + 1, 1, 1, 1]

/-- Total size of `sizeOmega4 m`. -/
public lemma sum_sizeOmega4 (m : ℕ) : (∑ r : Fin 7, sizeOmega4 m r) = m + 7 := by
  simp [sizeOmega4, Fin.sum_univ_succ]; omega

private lemma posBlockEquiv_omega4_val (m : ℕ) (r : Fin 7) (j : Fin (sizeOmega4 m r)) :
    (posBlockEquiv (sizeOmega4 m) ⟨r, j⟩).val =
      if r.val ≤ 3 then r.val + j.val else r.val + m + j.val := by
  change (finSigmaFinEquiv (n := sizeOmega4 m) ⟨r, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  match r with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [sizeOmega4]
  | ⟨2, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4]
  | ⟨3, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4]
  | ⟨4, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4]; omega
  | ⟨5, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4]; omega
  | ⟨6, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4]; omega

private lemma valBlockEquiv_omega4_val (m : ℕ) (v : Fin 7)
    (j : Fin (sizeOmega4 m (perm2614753.symm v))) :
    (valBlockEquiv perm2614753 (sizeOmega4 m) ⟨v, j⟩).val =
      if v.val ≤ 3 then v.val + j.val else v.val + m + j.val := by
  change (finSigmaFinEquiv (n := fun u ↦ sizeOmega4 m (perm2614753.symm u)) ⟨v, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  have h0 : perm2614753.symm 0 = 2 := by decide
  have h1 : perm2614753.symm 1 = 0 := by decide
  have h2 : perm2614753.symm 2 = 6 := by decide
  have h3 : perm2614753.symm 3 = 3 := by decide
  have h4 : perm2614753.symm 4 = 5 := by decide
  have h5 : perm2614753.symm 5 = 1 := by decide
  match v with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [sizeOmega4, h0]
  | ⟨2, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4, h0, h1]
  | ⟨3, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4, h0, h1, h2]
  | ⟨4, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4, h0, h1, h2, h3]; omega
  | ⟨5, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4, h0, h1, h2, h3, h4]; omega
  | ⟨6, _⟩ => simp [Fin.sum_univ_succ, sizeOmega4, h0, h1, h2, h3, h4, h5]; omega

private lemma sizeOmega4_symm (m : ℕ) (v : Fin 7) :
    sizeOmega4 m (perm2614753.symm v) = if v.val = 3 then m + 1 else 1 := by
  have h0 : perm2614753.symm 0 = 2 := by decide
  have h1 : perm2614753.symm 1 = 0 := by decide
  have h2 : perm2614753.symm 2 = 6 := by decide
  have h3 : perm2614753.symm 3 = 3 := by decide
  have h4 : perm2614753.symm 4 = 5 := by decide
  have h5 : perm2614753.symm 5 = 1 := by decide
  have h6 : perm2614753.symm 6 = 4 := by decide
  fin_cases v <;> simp [sizeOmega4, h0, h1, h2, h3, h4, h5, h6]

/-- `omega4Perm m` equals the identity inflation
`perm2614753[id_1, id_1, id_1, id_{m+1}, id_1, id_1, id_1]`. -/
public theorem omega4Perm_eq_inflateIdPerm (m : ℕ) :
    omega4Perm m = castPerm (sum_sizeOmega4 m) (inflateIdPerm perm2614753 (sizeOmega4 m)) := by
  symm
  apply Equiv.symm_bijective.injective
  ext x
  obtain ⟨⟨v, j⟩, hx⟩ := (valBlockEquiv perm2614753 (sizeOmega4 m)).surjective
    (finCongr (sum_sizeOmega4 m).symm x)
  have hx' : x = finCongr (sum_sizeOmega4 m) (valBlockEquiv perm2614753 (sizeOmega4 m) ⟨v, j⟩) := by
    rw [hx]; simp
  rw [hx']
  have hlhs : ((castPerm (sum_sizeOmega4 m) (inflateIdPerm perm2614753 (sizeOmega4 m))).symm
      (finCongr (sum_sizeOmega4 m) (valBlockEquiv perm2614753 (sizeOmega4 m) ⟨v, j⟩))).val =
      (posBlockEquiv (sizeOmega4 m) ⟨perm2614753.symm v, j⟩).val := by
    simp only [castPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      inflateIdPerm, inflatePerm_symm_valBlockEquiv]
    rfl
  rw [hlhs, posBlockEquiv_omega4_val, omega4Perm_symm_val]
  change _ = omega4InvVal m (valBlockEquiv perm2614753 (sizeOmega4 m) ⟨v, j⟩).val
  rw [valBlockEquiv_omega4_val]
  have hj := lt_of_lt_of_eq j.isLt (sizeOmega4_symm m v)
  clear hlhs hx' hx x
  match v with
  | ⟨0, _⟩ =>
    have hp : (perm2614753.symm ⟨0, by decide⟩).val = 2 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show (2 : ℕ) ≤ 3 by decide, show (0 : ℕ) ≤ 3 by decide, ↓reduceIte,
      omega4InvVal, Nat.add_zero]
  | ⟨1, _⟩ =>
    have hp : (perm2614753.symm ⟨1, by decide⟩).val = 0 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show (0 : ℕ) ≤ 3 by decide, show (1 : ℕ) ≤ 3 by decide, ↓reduceIte,
      Nat.add_zero, omega4InvVal, show (1 : ℕ) ≠ 0 by omega]
  | ⟨2, _⟩ =>
    have hp : (perm2614753.symm ⟨2, by decide⟩).val = 6 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show ¬ (6 : ℕ) ≤ 3 by decide, show (2 : ℕ) ≤ 3 by decide, ↓reduceIte,
      Nat.add_zero, omega4InvVal, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    omega
  | ⟨3, _⟩ =>
    have hp : (perm2614753.symm ⟨3, by decide⟩).val = 3 := by decide
    have hlt : j.val < m + 1 := by simp at hj; omega
    dsimp only; rw [hp]
    simp only [show (3 : ℕ) ≤ 3 by decide, ↓reduceIte]
    have h0 : 3 + j.val ≠ 0 := by omega
    have h1 : 3 + j.val ≠ 1 := by omega
    have h2 : 3 + j.val ≠ 2 := by omega
    have hlt4 : 3 + j.val < m + 4 := by omega
    simp only [omega4InvVal, h0, h1, h2, hlt4, ↓reduceIte]
  | ⟨4, _⟩ =>
    have hp : (perm2614753.symm ⟨4, by decide⟩).val = 5 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show ¬ (5 : ℕ) ≤ 3 by decide, show ¬ (4 : ℕ) ≤ 3 by decide, ↓reduceIte, Nat.add_zero]
    rw [show 4 + m = m + 4 by omega]
    simp only [omega4InvVal, show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega,
      show m + 4 ≠ 2 by omega, show ¬ m + 4 < m + 4 by omega, ↓reduceIte]
    omega
  | ⟨5, _⟩ =>
    have hp : (perm2614753.symm ⟨5, by decide⟩).val = 1 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show (1 : ℕ) ≤ 3 by decide, show ¬ (5 : ℕ) ≤ 3 by decide, ↓reduceIte, Nat.add_zero]
    rw [show 5 + m = m + 5 by omega]
    simp only [omega4InvVal, show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega,
      show m + 5 ≠ 2 by omega, show ¬ m + 5 < m + 4 by omega,
      show m + 5 ≠ m + 4 by omega, ↓reduceIte]
  | ⟨6, _⟩ =>
    have hp : (perm2614753.symm ⟨6, by decide⟩).val = 4 := by decide
    have hj0 : j.val = 0 := by simp at hj; omega
    dsimp only; rw [hp, hj0]
    simp only [show ¬ (4 : ℕ) ≤ 3 by decide, show ¬ (6 : ℕ) ≤ 3 by decide, ↓reduceIte,
      Nat.add_zero, omega4InvVal, show 6 + m ≠ 0 by omega, show 6 + m ≠ 1 by omega,
      show 6 + m ≠ 2 by omega, show ¬ 6 + m < m + 4 by omega,
      show 6 + m ≠ m + 4 by omega, show 6 + m ≠ m + 5 by omega]
    omega

public theorem not_isCyclotomicProduct_omega4Perm_seven :
    ¬ IsCyclotomicProduct (rankGenLower (omega4Perm 7)) :=
  not_isCyclotomicProduct_omega4Perm_of_prime_dvd (p := 239)
    (Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd1 hd2 ↦ by
      have hsq : d * d ≤ 239 := le_trans (Nat.mul_le_mul hd2 hd2) (Nat.sqrt_le 239)
      have : d ≤ 15 := by nlinarith
      interval_cases d <;> omega⟩)
    (by omega) ⟨1, by norm_num⟩

/-- **Unconditional Infinite Non-Cyclotomicity for Orbit #4 Inflation (`ω₄(m)`)**:
for every `N : ℕ`, there exists `m ≥ N` (`n = m + 7`) such that `F(Λ_{ω₄(m)}, q)`
is NOT a product of cyclotomic polynomials. -/
public theorem exists_infinitely_many_not_isCyclotomicProduct_omega4Perm (N : ℕ) :
    ∃ m ≥ N, ¬ IsCyclotomicProduct (rankGenLower (omega4Perm m)) := by
  let B : ℕ := max 10 (2 * (N + 4) ^ 2)
  let P : ℕ := Nat.factorial B
  have hB10 : 10 ≤ B := le_max_left 10 _
  have hBN : 2 * (N + 4) ^ 2 ≤ B := le_max_right 10 _
  have hPpos : 1 ≤ P := Nat.factorial_pos B
  have h2dvdP : 2 ∣ P := Nat.dvd_factorial (by omega) (by omega)
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos h2dvdP
  let K : ℕ := 6 * P ^ 2 - 1
  have hK1 : K ≠ 1 := by
    have : 4 ≤ P ^ 2 := by nlinarith
    omega
  obtain ⟨p, hp, hpdvdK⟩ := Nat.exists_prime_and_dvd hK1
  have hBp : B < p := by
    by_contra hle
    have hpB : p ≤ B := not_lt.mp hle
    have hpdvdP : p ∣ P := Nat.dvd_factorial hp.pos hpB
    have hpdvd6P2 : p ∣ 6 * P ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpdvdP (by decide)) 6
    have hKeq : 6 * P ^ 2 - K = 1 := by
      have : 4 ≤ P ^ 2 := by nlinarith
      omega
    have hpdvd1 : p ∣ 1 := hKeq ▸ Nat.dvd_sub hpdvd6P2 hpdvdK
    exact hp.not_dvd_one hpdvd1
  have hp10 : 10 < p := lt_of_le_of_lt hB10 hBp
  have hpN : 2 * (N + 4) ^ 2 < p := lt_of_le_of_lt hBN hBp
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let r : ℕ := (3 * P) % p
  have hr_lt : r < p := Nat.mod_lt _ hp.pos
  let x₀ : ℕ := min r (p - r)
  have hx0_2 : 2 * x₀ ≤ p := by omega
  have hpdvd_quad : (p : ℤ) ∣ 9 * (P : ℤ) ^ 2 - (x₀ : ℤ) ^ 2 := by
    have hdiv := Nat.div_add_mod (3 * P) p
    change p * ((3 * P) / p) + r = 3 * P at hdiv
    by_cases hrx : r ≤ p - r
    · have hx0 : x₀ = r := Nat.min_eq_left hrx
      refine ⟨((3 * P) / p : ℤ) * (3 * (P : ℤ) + (x₀ : ℤ)), ?_⟩
      zify at hdiv ⊢
      nlinarith
    · have hx0 : x₀ = p - r := Nat.min_eq_right (le_of_not_ge hrx)
      refine ⟨(((3 * P) / p + 1 : ℕ) : ℤ) * (3 * (P : ℤ) - (x₀ : ℤ)), ?_⟩
      zify [le_of_lt hr_lt] at hdiv hx0 ⊢
      nlinarith
  have hpdvdK_Z : (p : ℤ) ∣ 6 * (P : ℤ) ^ 2 - 1 := by
    have hle : 1 ≤ 6 * P ^ 2 := by nlinarith
    have := Int.natCast_dvd_natCast.mpr hpdvdK
    rwa [show ((K : ℕ) : ℤ) = 6 * (P : ℤ) ^ 2 - 1 by simp only [K]; zify [hle]] at this
  have hpdvd_poly : (p : ℤ) ∣ 2 * (x₀ : ℤ) ^ 2 - 3 := by
    have hcomb : (p : ℤ) ∣ 3 * (6 * (P : ℤ) ^ 2 - 1) - 2 * (9 * (P : ℤ) ^ 2 - (x₀ : ℤ) ^ 2) :=
      dvd_sub (dvd_mul_of_dvd_right hpdvdK_Z 3) (dvd_mul_of_dvd_right hpdvd_quad 2)
    convert hcomb using 1
    ring
  have hx0_ge2 : 2 ≤ x₀ := by
    by_contra hlt2
    have h01 : x₀ = 0 ∨ x₀ = 1 := by omega
    rcases h01 with hx0 | hx0
    · rw [hx0] at hpdvd_poly
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_sub, dvd_neg] at hpdvd_poly
      have := Int.natCast_dvd.mp hpdvd_poly
      have := Nat.le_of_dvd (by decide) this
      omega
    · rw [hx0] at hpdvd_poly
      simp only [Nat.cast_one, one_pow, mul_one] at hpdvd_poly
      have h1 : (p : ℤ) ∣ -1 := by simpa using hpdvd_poly
      rw [dvd_neg] at h1
      exact hp.not_dvd_one (Int.natCast_dvd.mp h1)
  have hpoly_pos : (0 : ℤ) < 2 * (x₀ : ℤ) ^ 2 - 3 := by nlinarith
  have hp_le_poly : (p : ℤ) ≤ 2 * (x₀ : ℤ) ^ 2 - 3 := Int.le_of_dvd hpoly_pos hpdvd_poly
  have hx0_sq : (N + 4) ^ 2 < x₀ ^ 2 := by zify; linarith
  have hx0_gt : N + 4 < x₀ := by nlinarith
  have h2x0_ne : 2 * x₀ ≠ p - 1 := by
    intro heq
    have hmul : (p : ℤ) ∣ 4 * (2 * (x₀ : ℤ) ^ 2 - 3) := dvd_mul_of_dvd_right hpdvd_poly 4
    have hident : 4 * (2 * (x₀ : ℤ) ^ 2 - 3) = (p : ℤ) * (2 * (p : ℤ) - 4) - 10 := by
      have : (2 * (x₀ : ℤ)) = (p : ℤ) - 1 := by omega
      nlinarith
    rw [hident] at hmul
    have hp10_dvd : (p : ℤ) ∣ 10 := by
      have hsub := dvd_sub (dvd_mul_right (p : ℤ) (2 * (p : ℤ) - 4)) hmul
      convert hsub using 1
      ring
    have := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hp10_dvd)
    omega
  refine ⟨x₀ - 4, by omega, not_isCyclotomicProduct_omega4Perm_of_prime_dvd hp (by omega) ?_⟩
  simpa [show ((x₀ - 4 : ℕ) : ℤ) + 4 = (x₀ : ℤ) by omega] using hpdvd_poly

end WeakBruhat
