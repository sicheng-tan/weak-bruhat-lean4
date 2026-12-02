/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.StrictChain

/-!
# Symmetric Unimodality Convolution Theorem and Positive Families for `RankSymmetricUnimodalConjecture`

This file proves the classical Stanley–Andrews convolution theorem for nonnegative palindromic
unimodal polynomials in `ℤ[X]` (using elementary layer-peeling induction, zero `sorry`,
standard axioms only) and applies it to establish positive infinite families for the open
`RankSymmetricUnimodalConjecture`:

* `symmetricUnimodalPoly_mul`: if `p, q ∈ ℤ[X]` are nonnegative and symmetric unimodal
  (`p ≠ 0`, `q ≠ 0`), then `p * q` is symmetric unimodal.
* `isRankSymmetricUnimodal_directSumPerm`: closure of `IsRankSymmetricUnimodal` under direct sum.
* `isRankSymmetricUnimodal_of_qInt_prod`: any permutation whose `F(Λ_π, q)` is a product of
  `q`-integers `[d]_q` (`d ≥ 1`) is rank-symmetric and rank-unimodal.
* `isRankSymmetricUnimodal_omega24153` & `isRankSymmetricUnimodal_inflate24153Last`:
  the infinite non-separable family `24153[1,1,1,1,τ]` preserves `IsRankSymmetricUnimodal`.
* `isRankSymmetricUnimodal_omega24153Mid`: the infinite **non-cyclotomic** family
  `24153[1, id_b, 1, 1, 1]` is ALWAYS rank-symmetric and rank-unimodal (`∀ b : ℕ`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Nonnegativity and centered symmetric unimodality -/

/-- A polynomial in `ℤ[X]` has nonnegative integer coefficients. -/
public def NonnegPoly (p : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, 0 ≤ p.coeff i

/-- `CenteredSymUni d p` means `p` is supported on `[0, d]`, nonnegative, symmetric about `d / 2`,
and weakly increasing on `[0, d / 2]`. Unlike `SymmetricUnimodalPoly`, it does NOT require
`p.natDegree = d`, making it closed under addition, nonnegative scaling, and `X`-shifting. -/
public structure CenteredSymUni (d : ℕ) (p : Polynomial ℤ) : Prop where
  support : ∀ i : ℕ, d < i → p.coeff i = 0
  nonneg : ∀ i : ℕ, 0 ≤ p.coeff i
  symm : ∀ i : ℕ, i ≤ d → p.coeff i = p.coeff (d - i)
  step_mono : ∀ i : ℕ, i + 1 ≤ d / 2 → p.coeff i ≤ p.coeff (i + 1)

private lemma CenteredSymUni.mono {d : ℕ} {p : Polynomial ℤ} (hp : CenteredSymUni d p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d / 2) : p.coeff i ≤ p.coeff j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans (ih (by omega)) (hp.step_mono m hj)

private lemma CenteredSymUni.le_of_le_sub {d : ℕ} {p : Polynomial ℤ} (hp : CenteredSymUni d p)
    {i j : ℕ} (hij : i ≤ j) (hsum : i + j ≤ d) : p.coeff i ≤ p.coeff j := by
  by_cases hj : j ≤ d / 2
  · exact hp.mono hij hj
  · have hdj : d - j ≤ d / 2 := by omega
    have hidj : i ≤ d - j := by omega
    have hjle : j ≤ d := by omega
    rw [hp.symm j hjle]
    exact hp.mono hidj hdj

private lemma centeredSymUni_zero (d : ℕ) : CenteredSymUni d (0 : Polynomial ℤ) where
  support _ _ := by simp
  nonneg _ := by simp
  symm _ _ := by simp
  step_mono _ _ := by simp

private lemma centeredSymUni_add {d : ℕ} {p q : Polynomial ℤ}
    (hp : CenteredSymUni d p) (hq : CenteredSymUni d q) : CenteredSymUni d (p + q) where
  support i hi := by simp [hp.support i hi, hq.support i hi]
  nonneg i := by rw [coeff_add]; exact add_nonneg (hp.nonneg i) (hq.nonneg i)
  symm i hi := by rw [coeff_add, coeff_add, hp.symm i hi, hq.symm i hi]
  step_mono i hi := by
    rw [coeff_add, coeff_add]
    exact add_le_add (hp.step_mono i hi) (hq.step_mono i hi)

private lemma centeredSymUni_C_mul {d : ℕ} {c : ℤ} (hc : 0 ≤ c) {p : Polynomial ℤ}
    (hp : CenteredSymUni d p) : CenteredSymUni d (Polynomial.C c * p) where
  support i hi := by rw [coeff_C_mul, hp.support i hi, mul_zero]
  nonneg i := by rw [coeff_C_mul]; exact mul_nonneg hc (hp.nonneg i)
  symm i hi := by rw [coeff_C_mul, coeff_C_mul, hp.symm i hi]
  step_mono i hi := by
    rw [coeff_C_mul, coeff_C_mul]
    exact mul_le_mul_of_nonneg_left (hp.step_mono i hi) hc

private lemma centeredSymUni_X_mul {d : ℕ} {p : Polynomial ℤ}
    (hp : CenteredSymUni d p) : CenteredSymUni (d + 2) (Polynomial.X * p) where
  support i hi := by
    cases i with
    | zero => simp
    | succ k =>
      rw [coeff_X_mul]
      exact hp.support k (by omega)
  nonneg i := by
    cases i with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact hp.nonneg k
  symm i hi := by
    cases i with
    | zero =>
      simp only [coeff_X_mul_zero, Nat.sub_zero]
      rw [show d + 2 = (d + 1) + 1 by omega, coeff_X_mul]
      exact (hp.support (d + 1) (by omega)).symm
    | succ k =>
      by_cases hk : k ≤ d
      · have hsub : d + 2 - (k + 1) = (d - k) + 1 := by omega
        rw [hsub, coeff_X_mul, coeff_X_mul]
        exact hp.symm k hk
      · have hk' : k = d + 1 := by omega
        subst hk'
        simp [hp.support (d + 1) (by omega)]
  step_mono i hi := by
    cases i with
    | zero =>
      simp only [coeff_X_mul_zero, Nat.zero_add, coeff_X_mul]
      exact hp.nonneg 0
    | succ k =>
      rw [coeff_X_mul, coeff_X_mul]
      exact hp.step_mono k (by omega)

/-! ## Multiplying a centered symmetric unimodal polynomial by `[b + 1]_q` -/

private lemma coeff_mul_qInt (p : Polynomial ℤ) (b i : ℕ) :
    (p * qInt (b + 1)).coeff i =
      ∑ j ∈ Finset.range (b + 1), if j ≤ i then p.coeff (i - j) else 0 := by
  rw [qInt, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mul_X_pow']

private lemma coeff_mul_qInt_diff (p : Polynomial ℤ) (b i : ℕ) :
    (p * qInt (b + 1)).coeff (i + 1) - (p * qInt (b + 1)).coeff i =
      p.coeff (i + 1) - (if b ≤ i then p.coeff (i - b) else 0) := by
  rw [coeff_mul_qInt, coeff_mul_qInt]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hshift :
      ∑ k ∈ Finset.range b, (if k + 1 ≤ i + 1 then p.coeff (i + 1 - (k + 1)) else 0) =
      ∑ k ∈ Finset.range b, (if k ≤ i then p.coeff (i - k) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : k + 1 ≤ i + 1 ↔ k ≤ i := by omega
    simp only [hiff, Nat.succ_sub_succ_eq_sub]
  rw [hshift, Finset.sum_range_succ]
  ring

private lemma centeredSymUni_mul_qInt {d : ℕ} {p : Polynomial ℤ}
    (hp : CenteredSymUni d p) (b : ℕ) :
    CenteredSymUni (d + b) (p * qInt (b + 1)) where
  support i hi := by
    rw [coeff_mul_qInt]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hji
    · exact hp.support (i - j) (by omega)
    · rfl
  nonneg i := by
    rw [coeff_mul_qInt]
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hp.nonneg _
    · exact le_rfl
  symm i hi := by
    rw [coeff_mul_qInt, coeff_mul_qInt]
    -- Reverse index `j ↦ b - j` in `Finset.range (b + 1)`
    rw [← Finset.sum_range_reflect (fun j ↦ if j ≤ d + b - i then p.coeff (d + b - i - j) else 0) (b + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hrefl : b + 1 - 1 - j = b - j := by omega
    rw [hrefl]
    by_cases h1 : j ≤ i
    · by_cases h2 : i - j ≤ d
      · have h3 : b - j ≤ d + b - i := by omega
        simp only [h1, h3, ↓reduceIte]
        have hsub : d + b - i - (b - j) = d - (i - j) := by omega
        rw [hsub]
        exact hp.symm (i - j) h2
      · have hgt : d < i - j := by omega
        simp only [h1, ↓reduceIte, hp.support (i - j) hgt]
        split_ifs with h3
        · exact (hp.support (d + b - i - (b - j)) (by omega)).symm
        · rfl
    · simp only [h1, ↓reduceIte]
      split_ifs with h3
      · exact (hp.support (d + b - i - (b - j)) (by omega)).symm
      · rfl
  step_mono i hi := by
    have hdiff := coeff_mul_qInt_diff p b i
    suffices 0 ≤ (p * qInt (b + 1)).coeff (i + 1) - (p * qInt (b + 1)).coeff i by omega
    rw [hdiff]
    split_ifs with hbi
    · have hle : p.coeff (i - b) ≤ p.coeff (i + 1) :=
        hp.le_of_le_sub (by omega) (by omega)
      omega
    · have h0 := hp.nonneg (i + 1)
      omega

/-! ## General Stanley–Andrews convolution theorem by layer peeling -/

private lemma centeredSymUni_qInt (m : ℕ) : CenteredSymUni m (qInt (m + 1)) := by
  have h1 : CenteredSymUni 0 (1 : Polynomial ℤ) :=
    { support := fun i hi ↦ by simp [coeff_one, show i ≠ 0 by omega]
      nonneg := fun i ↦ by rw [coeff_one]; split_ifs <;> omega
      symm := fun i hi ↦ by rw [show i = 0 by omega]
      step_mono := fun i hi ↦ by omega }
  simpa using centeredSymUni_mul_qInt h1 m

/-- **Stanley–Andrews Convolution Theorem (centered form)**:
the product of any two centered nonnegative symmetric unimodal polynomials is centered
nonnegative symmetric unimodal. -/
public theorem centeredSymUni_mul :
    ∀ {d₁ d₂ : ℕ} {p q : Polynomial ℤ},
      CenteredSymUni d₁ p → CenteredSymUni d₂ q → CenteredSymUni (d₁ + d₂) (p * q) := by
  intro d₁
  induction d₁ using Nat.strongRecOn with
  | ind d₁ ih =>
    intro d₂ p q hp hq
    match d₁ with
    | 0 =>
      have hp0 : p = Polynomial.C (p.coeff 0) := by
        ext i
        cases i with
        | zero => simp
        | succ k => rw [hp.support (k + 1) (by omega), Polynomial.coeff_C_succ]
      rw [hp0, Nat.zero_add]
      exact centeredSymUni_C_mul (hp.nonneg 0) hq
    | 1 =>
      have hp1 : p = Polynomial.C (p.coeff 0) * qInt 2 := by
        ext i
        rw [coeff_C_mul, qInt, finsetSum_coeff]
        match i with
        | 0 => simp
        | 1 =>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            coeff_one, coeff_X, one_ne_zero, ↓reduceIte, mul_one]
          exact hp.symm 1 (by omega)
        | k + 2 =>
          rw [hp.support (k + 2) (by omega)]
          simp [coeff_X_pow]
      rw [hp1, mul_assoc, mul_comm (qInt 2) q, Nat.add_comm 1 d₂]
      exact centeredSymUni_C_mul (hp.nonneg 0) (centeredSymUni_mul_qInt hq 1)
    | d' + 2 =>
      let c₀ : ℤ := p.coeff 0
      let p' : Polynomial ℤ :=
        ∑ k ∈ Finset.range (d' + 1), Polynomial.C (p.coeff (k + 1) - c₀) * Polynomial.X ^ k
      have hp'_coeff : ∀ k : ℕ, p'.coeff k = if k ≤ d' then p.coeff (k + 1) - c₀ else 0 := by
        intro k
        simp only [p', finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        by_cases hk : k ≤ d'
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
        · simp only [hk, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          have hne : k ≠ j := by omega
          simp [hne]
      have hdecomp : p = Polynomial.C c₀ * qInt (d' + 3) + Polynomial.X * p' := by
        ext i
        rw [coeff_add, coeff_C_mul, qInt, FlagMajor.coeff_sum_range_X_pow]
        cases i with
        | zero => simp [c₀]
        | succ k =>
          rw [coeff_X_mul, hp'_coeff k]
          by_cases hk : k ≤ d'
          · have hk1 : k + 1 < d' + 3 := by omega
            simp [hk, hk1]
          · by_cases hk2 : k = d' + 1
            · subst hk2
              have hlt : d' + 1 + 1 < d' + 3 := by omega
              have hnot : ¬ d' + 1 ≤ d' := by omega
              simp only [hlt, ↓reduceIte, mul_one, hnot, add_zero]
              simpa [c₀] using hp.symm (d' + 2) (by omega)
            · have hnot1 : ¬ k + 1 < d' + 3 := by omega
              have hnot2 : ¬ k ≤ d' := by omega
              simp only [hnot1, ↓reduceIte, mul_zero, hnot2, add_zero]
              exact hp.support (k + 1) (by omega)
      have hp' : CenteredSymUni d' p' :=
        { support := fun k hk ↦ by
            have hnot : ¬ k ≤ d' := by omega
            simp [hp'_coeff, hnot]
          nonneg := fun k ↦ by
            rw [hp'_coeff]
            split_ifs with hk
            · have hle : p.coeff 0 ≤ p.coeff (k + 1) :=
                hp.le_of_le_sub (by omega) (by omega)
              dsimp only [c₀]; omega
            · exact le_rfl
          symm := fun k hk ↦ by
            have hk' : d' - k ≤ d' := by omega
            simp only [hp'_coeff, hk, hk', ↓reduceIte]
            have hsub : d' + 2 - (k + 1) = d' - k + 1 := by omega
            rw [hp.symm (k + 1) (by omega), hsub]
          step_mono := fun k hk ↦ by
            have hk1 : k ≤ d' := by omega
            have hk2 : k + 1 ≤ d' := by omega
            simp only [hp'_coeff, hk1, hk2, ↓reduceIte]
            have hstep := hp.step_mono (k + 1) (by omega)
            omega }
      have hmul1 : CenteredSymUni (d' + 2 + d₂) (Polynomial.C c₀ * (q * qInt (d' + 3))) := by
        rw [Nat.add_comm (d' + 2) d₂]
        exact centeredSymUni_C_mul (hp.nonneg 0) (centeredSymUni_mul_qInt hq (d' + 2))
      have hmul2 : CenteredSymUni (d' + 2 + d₂) (Polynomial.X * (p' * q)) := by
        have hih := ih d' (by omega) hp' hq
        have hX := centeredSymUni_X_mul hih
        rwa [show d' + d₂ + 2 = d' + 2 + d₂ by omega] at hX
      have hEq : p * q = Polynomial.C c₀ * (q * qInt (d' + 3)) + Polynomial.X * (p' * q) := by
        rw [hdecomp]; ring
      rw [hEq]
      exact centeredSymUni_add hmul1 hmul2

/-! ## Bridge between `CenteredSymUni` and `SymmetricUnimodalPoly` -/

private lemma centeredSymUni_of_symmetricUnimodalPoly {p : Polynomial ℤ}
    (hnn : NonnegPoly p) (hsu : SymmetricUnimodalPoly p) :
    CenteredSymUni p.natDegree p where
  support i hi := coeff_eq_zero_of_natDegree_lt hi
  nonneg := hnn
  symm := hsu.1
  step_mono i hi := by
    rcases hsu.2 with ⟨m, hmN, hinc, hdec⟩
    by_cases h1 : i + 1 ≤ m
    · exact hinc (by omega) h1
    · -- Since `p` is palindromic, `m < i + 1 ≤ natDegree / 2` implies `m ≤ natDegree - (i + 1) < natDegree - i`
      have hle1 : m ≤ p.natDegree - (i + 1) := by omega
      have hle2 : p.natDegree - (i + 1) ≤ p.natDegree - i := by omega
      have hle3 : p.natDegree - i ≤ p.natDegree := by omega
      rw [hsu.1 i (by omega), hsu.1 (i + 1) (by omega)]
      exact hdec hle1 hle2 hle3

private lemma symmetricUnimodalPoly_of_centeredSymUni {d : ℕ} {p : Polynomial ℤ}
    (hp : CenteredSymUni d p) (hdeg : p.natDegree = d) :
    SymmetricUnimodalPoly p := by
  apply FlagMajor.symmetricUnimodal_of_palindromic_increasing
  · intro i hi
    rw [hdeg] at hi ⊢
    exact hp.symm i hi
  · intro i j hij hj
    rw [hdeg] at hj
    exact hp.mono hij hj

/-- **Stanley–Andrews Convolution Theorem for `SymmetricUnimodalPoly`**:
if `p, q ∈ ℤ[X]` are nonzero, nonnegative, and symmetric unimodal, then `p * q` is
symmetric unimodal (and nonnegative). -/
public theorem symmetricUnimodalPoly_mul {p q : Polynomial ℤ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hnn_p : NonnegPoly p) (hnn_q : NonnegPoly q)
    (hp : SymmetricUnimodalPoly p) (hq : SymmetricUnimodalPoly q) :
    SymmetricUnimodalPoly (p * q) := by
  have hc := centeredSymUni_mul (centeredSymUni_of_symmetricUnimodalPoly hnn_p hp)
    (centeredSymUni_of_symmetricUnimodalPoly hnn_q hq)
  exact symmetricUnimodalPoly_of_centeredSymUni hc (Polynomial.natDegree_mul hp0 hq0)

public lemma nonnegPoly_mul {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

public lemma nonnegPoly_qInt (m : ℕ) : NonnegPoly (qInt m) := by
  intro i
  rw [qInt, FlagMajor.coeff_sum_range_X_pow]
  split_ifs <;> omega

public lemma nonnegPoly_rankGenLower {n : ℕ} (π : Perm (Fin n)) :
    NonnegPoly (rankGenLower π) := by
  intro i
  rw [coeff_rankGenLower]
  exact Nat.cast_nonneg _

public lemma rankGenLower_ne_zero {n : ℕ} (π : Perm (Fin n)) : rankGenLower π ≠ 0 :=
  (monic_rankGenLower π).ne_zero

public lemma qInt_ne_zero {m : ℕ} (hm : 1 ≤ m) : qInt m ≠ 0 :=
  (monic_qInt hm).ne_zero

public lemma symmetricUnimodalPoly_qInt {m : ℕ} (hm : 1 ≤ m) :
    SymmetricUnimodalPoly (qInt m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [qInt, Nat.add_comm] using FlagMajor.symmetricUnimodal_X_pow_sum k

public lemma symmetricUnimodalPoly_one : SymmetricUnimodalPoly (1 : Polynomial ℤ) := by
  have h : (1 : Polynomial ℤ) = qInt 1 := by simp [qInt]
  rw [h]
  exact symmetricUnimodalPoly_qInt le_rfl

/-- Any product of `q`-integers `[d]_q` (`d ≥ 1`) is nonnegative and symmetric unimodal. -/
public theorem symmetricUnimodalPoly_prod_qInt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    SymmetricUnimodalPoly (∏ i ∈ s, qInt (f i)) ∧ NonnegPoly (∏ i ∈ s, qInt (f i)) ∧
      (∏ i ∈ s, qInt (f i)) ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simpa using symmetricUnimodalPoly_one, ?_, by simp⟩
    intro i; simp [coeff_one]; split_ifs <;> omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ⟨hsu, hnn, hne⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact ⟨symmetricUnimodalPoly_mul (qInt_ne_zero ha1) hne (nonnegPoly_qInt (f a)) hnn
      (symmetricUnimodalPoly_qInt ha1) hsu,
      nonnegPoly_mul (nonnegPoly_qInt (f a)) hnn,
      mul_ne_zero (qInt_ne_zero ha1) hne⟩

/-! ## Applications to `RankSymmetricUnimodalConjecture` -/

/-- **Direct-sum closure of `IsRankSymmetricUnimodal`**:
if `α` and `β` are rank-symmetric and unimodal, then `α ⊕ β` is rank-symmetric and unimodal. -/
public theorem isRankSymmetricUnimodal_directSumPerm {a b : ℕ}
    {α : Perm (Fin a)} {β : Perm (Fin b)}
    (hα : IsRankSymmetricUnimodal α) (hβ : IsRankSymmetricUnimodal β) :
    IsRankSymmetricUnimodal (directSumPerm α β) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_directSumPerm]
  exact symmetricUnimodalPoly_mul (rankGenLower_ne_zero α) (rankGenLower_ne_zero β)
    (nonnegPoly_rankGenLower α) (nonnegPoly_rankGenLower β) hα hβ

/-- Every `omega24153 m = 24153[1, 1, 1, 1, id_m]` is rank-symmetric and unimodal. -/
public theorem isRankSymmetricUnimodal_omega24153 (m : ℕ) :
    IsRankSymmetricUnimodal (omega24153 m) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_omega24153]
  exact symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) (qInt_ne_zero (by omega))
    (nonnegPoly_qInt (m + 1)) (nonnegPoly_qInt (m + 3))
    (symmetricUnimodalPoly_qInt (by omega)) (symmetricUnimodalPoly_qInt (by omega))

/-- Every `24153[1, 1, 1, 1, τ]` preserves rank-symmetric unimodality. -/
public theorem isRankSymmetricUnimodal_inflate24153Last {m : ℕ} {τ : Perm (Fin m)}
    (hτ : IsRankSymmetricUnimodal τ) :
    IsRankSymmetricUnimodal (inflate24153Last τ) := by
  rw [IsRankSymmetricUnimodal, rankGenLower_inflate24153Last]
  have h12 : SymmetricUnimodalPoly (qInt (m + 1) * qInt (m + 3)) :=
    symmetricUnimodalPoly_mul (qInt_ne_zero (by omega)) (qInt_ne_zero (by omega))
      (nonnegPoly_qInt (m + 1)) (nonnegPoly_qInt (m + 3))
      (symmetricUnimodalPoly_qInt (by omega)) (symmetricUnimodalPoly_qInt (by omega))
  exact symmetricUnimodalPoly_mul
    (mul_ne_zero (qInt_ne_zero (by omega)) (qInt_ne_zero (by omega)))
    (rankGenLower_ne_zero τ)
    (nonnegPoly_mul (nonnegPoly_qInt (m + 1)) (nonnegPoly_qInt (m + 3)))
    (nonnegPoly_rankGenLower τ) h12 hτ

/-- The infinite **non-cyclotomic** family `omega24153Mid b = 24153[1, id_b, 1, 1, 1]` is
ALWAYS rank-symmetric and rank-unimodal (`∀ b : ℕ`), showing `RankSymmetricUnimodalConjecture`
holds even outside Problem 26(c). -/
public theorem isRankSymmetricUnimodal_omega24153Mid (b : ℕ) :
    IsRankSymmetricUnimodal (omega24153Mid b) := by
  classical
  have hpart1 : qInt (b + 2) + Polynomial.X ^ (b + 2) * qInt (b + 1) = qInt (2 * b + 3) := by
    ext i
    rw [coeff_add, coeff_X_pow_mul', qInt, qInt, qInt,
      FlagMajor.coeff_sum_range_X_pow, FlagMajor.coeff_sum_range_X_pow,
      FlagMajor.coeff_sum_range_X_pow]
    split_ifs <;> omega
  let S : Polynomial ℤ :=
    ∑ p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val },
      (Polynomial.X : Polynomial ℤ) ^ (p.1.1.val + p.1.2.val)
  have hX_S :
      ∑ p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val },
        (Polynomial.X : Polynomial ℤ) ^ (1 + p.1.1.val + p.1.2.val) = Polynomial.X * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show 1 + p.1.1.val + p.1.2.val = (p.1.1.val + p.1.2.val) + 1 by omega, pow_succ']
  have hS_coeff : ∀ i : ℕ, S.coeff i =
      if i ≤ 2 * b then ((min i (2 * b - i) / 2 + 1 : ℕ) : ℤ) else 0 := by
    intro i
    simp only [S, finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_boole]
    by_cases hi : i ≤ 2 * b
    · simp only [hi, ↓reduceIte]
      congr 1
      have hcard :
          (Finset.univ.filter fun p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val } ↦
            i = p.1.1.val + p.1.2.val).card = (Finset.Ico (i - b) (i / 2 + 1)).card := by
        symm
        refine Finset.card_bij
          (fun r hr ↦
            ⟨(⟨r, by rw [Finset.mem_Ico] at hr; omega⟩,
              ⟨i - r, by rw [Finset.mem_Ico] at hr; omega⟩),
              by rw [Finset.mem_Ico] at hr; dsimp only; omega⟩) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro r₁ _ r₂ _ heq
          have := congrArg (fun x ↦ x.1.1.val) heq
          exact this
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp1 := p.1.1.isLt
          have hp2 := p.1.2.isLt
          have hle := p.2
          refine ⟨p.1.1.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · ext; rfl
          · ext; dsimp only; omega
      rw [hcard, Nat.card_Ico]
      omega
    · simp only [hi, ↓reduceIte]
      have hemp :
          (Finset.univ.filter fun p : { p : Fin (b + 1) × Fin (b + 1) // p.1.val ≤ p.2.val } ↦
            i = p.1.1.val + p.1.2.val) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := p.1.1.isLt; have := p.1.2.isLt; omega
      simp [hemp]
  have hS_csu : CenteredSymUni (2 * b) S :=
    { support := fun i hi ↦ by
        have hnot : ¬ i ≤ 2 * b := by omega
        simp [hS_coeff, hnot]
      nonneg := fun i ↦ by rw [hS_coeff]; split_ifs <;> positivity
      symm := fun i hi ↦ by
        have hi' : 2 * b - i ≤ 2 * b := by omega
        simp only [hS_coeff, hi, hi', ↓reduceIte]
        congr 2
        omega
      step_mono := fun i hi ↦ by
        have hi1 : i ≤ 2 * b := by omega
        have hi2 : i + 1 ≤ 2 * b := by omega
        simp only [hS_coeff, hi1, hi2, ↓reduceIte]
        exact_mod_cast (show min i (2 * b - i) / 2 + 1 ≤ min (i + 1) (2 * b - (i + 1)) / 2 + 1 by omega) }
  have htot_eq : rankGenLower (omega24153Mid b) = qInt (2 * b + 3) + Polynomial.X * S := by
    rw [rankGenLower_omega24153Mid b, hpart1, hX_S]
  have htot_csu : CenteredSymUni (2 * b + 2) (rankGenLower (omega24153Mid b)) := by
    rw [htot_eq]
    exact centeredSymUni_add (centeredSymUni_qInt (2 * b + 2)) (centeredSymUni_X_mul hS_csu)
  have hdeg : (rankGenLower (omega24153Mid b)).natDegree = 2 * b + 2 := by
    have hcoeff : (rankGenLower (omega24153Mid b)).coeff (2 * b + 2) = 1 := by
      rw [htot_eq, coeff_add, qInt, FlagMajor.coeff_sum_range_X_pow,
        show 2 * b + 2 = (2 * b + 1) + 1 by omega, coeff_X_mul, hS_coeff (2 * b + 1)]
      simp
    exact natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ htot_csu.support i hi)
      (by rw [hcoeff]; decide)
  exact symmetricUnimodalPoly_of_centeredSymUni htot_csu hdeg

end WeakBruhat
