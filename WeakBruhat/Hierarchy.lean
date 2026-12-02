/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import WeakBruhat.Family24153

/-!
# Universal Inclusion Chain for Problems 26(a), 26(b), 26(c)

This file establishes the complete universal hierarchy among the four classes of permutations
in Problem #26 (Fan Wei, *European J. Combin.* 33 (2012) 572–582):

$$\mathrm{IsSeparable}(\pi) \;\Longrightarrow\; \mathrm{DividesQFact}(\pi) \;\Longrightarrow\;
  \mathrm{IsCyclotomicProduct}(F(\Lambda_\pi, q)) \;\Longrightarrow\; \mathrm{IsRankSymmetric}(\pi)$$

together with the universal necessary condition for Problem 26(c):
$$\mathrm{IsCyclotomicProduct}(P) \;\Longrightarrow\; P(-1) \ge 0.$$

Main theorems proved in this file (with zero `sorry`, standard axioms only):
* `monic_rankGenLower`: `F(Λ_π, q)` is always monic in `ℤ[X]`.
* `isCyclotomicProduct_qFact`: `[n]!_q` is always a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`).
* `isCyclotomicProduct_of_dvd_of_monic`: any monic divisor of a cyclotomic product in `ℤ[X]`
  is itself a cyclotomic product.
* `isCyclotomicProduct_qBinom`: every `q`-binomial coefficient `qBinom a b` is a cyclotomic product.
* `isCyclotomicProduct_of_dividesQFact`: **26(b) ⊆ 26(c)** universally for all `n` and `π ∈ S_n`.
* `palindromicPoly_cyclotomic`: every cyclotomic polynomial `Φ_d` (`d ≥ 2`) is palindromic.
* `isRankSymmetric_of_isCyclotomicProduct`: **26(c) ⊆ 26(a)** universally for all `n` and `π ∈ S_n`.
* `eval_neg_one_nonneg_of_isCyclotomicProduct`: every cyclotomic product satisfies `P(-1) ≥ 0`.
* `hierarchy_inclusions`: bundled universal chain `Separable ⊆ 26(b) ⊆ 26(c) ⊆ 26(a)`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-! ## Monicity of `rankGenLower` and `qBinom` -/

/-- `F(Λ_π, q)` is always monic: its unique top-rank element is `π` itself. -/
public lemma monic_rankGenLower (π : Perm (Fin n)) : (rankGenLower π).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_rankGenLower, coeff_rankGenLower]
  have hsing : (lowerInterval π).filter (fun u ↦ length u = length π) = {π} := by
    ext u
    simp only [Finset.mem_filter, mem_lowerInterval, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hlen⟩
      have hsub : invSet u ⊆ invSet π := hle
      have hcard : (invSet u).card = (invSet π).card := hlen
      exact invSet_inj (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    · rintro rfl
      exact ⟨weakLE_refl u, rfl⟩
  simp [hsing]

/-- `qInt k` (`k ≥ 1`) is monic. -/
public lemma monic_qInt {k : ℕ} (hk : 1 ≤ k) : (qInt k).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdeg : (qInt (m + 1)).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [qInt, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [coeff_X_pow]
      have : j ≠ i := by omega
      simp [this]
    · rw [qInt, finsetSum_coeff]
      simp only [coeff_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i hi hne
        have : m ≠ i := hne.symm
        simp [this]
      · intro hm; simp at hm
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, qInt, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ hne
    have : m ≠ i := hne.symm
    simp [this]
  · intro hm; simp at hm

/-- `qFact n` is always monic. -/
public lemma monic_qFact (n : ℕ) : (qFact n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_one
  | succ m ih => exact ih.mul (monic_qInt (by omega))

/-- Every `q`-binomial coefficient `qBinom a b` is monic. -/
public lemma monic_qBinom (a b : ℕ) : (qBinom a b).Monic := by
  have h := qBinom_mul_qFact_mul_qFact a b
  have hprod : (qBinom a b * (qFact a * qFact b)).Monic := by
    rw [← mul_assoc, h]
    exact monic_qFact (a + b)
  have hden : (qFact a * qFact b).Monic := (monic_qFact a).mul (monic_qFact b)
  rw [Polynomial.Monic] at hprod hden ⊢
  rw [Polynomial.leadingCoeff_mul, hden, mul_one] at hprod
  exact hprod

/-! ## Universal inclusion 26(b) ⊆ 26(c) -/

/-- The constant polynomial `1` is an empty cyclotomic product. -/
public lemma isCyclotomicProduct_one : IsCyclotomicProduct 1 :=
  ⟨0, by simp, by simp⟩

/-- `[n]!_q` is always a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public lemma isCyclotomicProduct_qFact (n : ℕ) : IsCyclotomicProduct (qFact n) := by
  induction n with
  | zero => exact isCyclotomicProduct_one
  | succ m ih => exact isCyclotomicProduct_mul ih (isCyclotomicProduct_qInt (by omega))

/-- Any monic polynomial in `ℤ[X]` that divides a product of cyclotomic polynomials `Φ_d`
(`d ≥ 2`) is itself a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public theorem isCyclotomicProduct_of_dvd_of_monic {p q : Polynomial ℤ}
    (hp : p.Monic) (hdvd : p ∣ q) (hq : IsCyclotomicProduct q) :
    IsCyclotomicProduct p := by
  rcases hq with ⟨s, hs, rfl⟩
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero] at hdvd
    have hunit : IsUnit p := isUnit_of_dvd_one hdvd
    have hdeg : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hp1 : p = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      have hlc : p.coeff 0 = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hp
      rw [hlc, map_one]
    rw [hp1]
    exact isCyclotomicProduct_one
  | cons d t ih =>
    have hd2 : 2 ≤ d := hs d (Multiset.mem_cons_self d t)
    have ht : ∀ k ∈ t, 2 ≤ k := fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
    rw [Multiset.map_cons, Multiset.prod_cons] at hdvd
    have hprime : Prime (Polynomial.cyclotomic d ℤ) :=
      (Polynomial.cyclotomic.irreducible (by omega : 0 < d)).prime
    have hne : Polynomial.cyclotomic d ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero d ℤ
    by_cases hdp : Polynomial.cyclotomic d ℤ ∣ p
    · rcases hdp with ⟨p', rfl⟩
      have hp'_monic : p'.Monic := by
        rw [Polynomial.Monic] at hp ⊢
        rw [Polynomial.leadingCoeff_mul, (Polynomial.cyclotomic.monic d ℤ).leadingCoeff, one_mul] at hp
        exact hp
      have hp'_dvd : p' ∣ (t.map fun k ↦ Polynomial.cyclotomic k ℤ).prod :=
        (mul_dvd_mul_iff_left hne).mp hdvd
      rcases ih hp'_monic ht hp'_dvd with ⟨u, hu, rfl⟩
      refine ⟨d ::ₘ u, ?_, ?_⟩
      · intro k hk
        rcases Multiset.mem_cons.mp hk with rfl | hku
        · exact hd2
        · exact hu k hku
      · rw [Multiset.map_cons, Multiset.prod_cons]
    · rcases hdvd with ⟨r, hr⟩
      have hpr : Polynomial.cyclotomic d ℤ ∣ p * r := ⟨(t.map fun k ↦ Polynomial.cyclotomic k ℤ).prod, hr.symm⟩
      have hdr : Polynomial.cyclotomic d ℤ ∣ r :=
        (hprime.dvd_or_dvd hpr).resolve_left hdp
      rcases hdr with ⟨r', rfl⟩
      have hcancel : (t.map fun k ↦ Polynomial.cyclotomic k ℤ).prod = p * r' := by
        apply mul_left_cancel₀ hne
        calc Polynomial.cyclotomic d ℤ * (t.map fun k ↦ Polynomial.cyclotomic k ℤ).prod
            = p * (Polynomial.cyclotomic d ℤ * r') := hr
          _ = Polynomial.cyclotomic d ℤ * (p * r') := by ring
      exact ih hp ht ⟨r', hcancel⟩

/-- Every `q`-binomial coefficient `qBinom a b` is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public theorem isCyclotomicProduct_qBinom (a b : ℕ) : IsCyclotomicProduct (qBinom a b) := by
  have hdvd : qBinom a b ∣ qFact (a + b) := by
    refine ⟨qFact a * qFact b, ?_⟩
    rw [← mul_assoc, qBinom_mul_qFact_mul_qFact]
  exact isCyclotomicProduct_of_dvd_of_monic (monic_qBinom a b) hdvd (isCyclotomicProduct_qFact (a + b))

/-- **Universal inclusion 26(b) ⊆ 26(c)**:
if `F(Λ_π, q) ∣ [n]!_q`, then `F(Λ_π, q)` is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`). -/
public theorem isCyclotomicProduct_of_dividesQFact {π : Perm (Fin n)} (h : DividesQFact π) :
    IsCyclotomicProduct (rankGenLower π) :=
  isCyclotomicProduct_of_dvd_of_monic (monic_rankGenLower π) h (isCyclotomicProduct_qFact n)

/-! ## Universal inclusion 26(c) ⊆ 26(a) -/

private lemma reverse_one_int : (1 : Polynomial ℤ).reverse = 1 := by
  rw [← Polynomial.C_1, Polynomial.reverse_C]

private lemma reverse_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reverse_one_int]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

/-- Every cyclotomic polynomial `Φ_d(X)` (`d ≥ 2`) is palindromic (`Φ_d.reverse = Φ_d`). -/
public theorem palindromicPoly_cyclotomic (d : ℕ) (hd : 2 ≤ d) :
    PalindromicPoly (Polynomial.cyclotomic d ℤ) := by
  rw [palindromicPoly_iff_reverse]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hd_pos : 0 < d := by omega
    have hmem : d ∈ d.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
    have hgeom : (∏ k ∈ d.divisors.erase 1, Polynomial.cyclotomic k ℤ) = qInt d := by
      rw [qInt, Polynomial.prod_cyclotomic_eq_geom_sum hd_pos ℤ]
    rw [← Finset.mul_prod_erase _ _ hmem] at hgeom
    let P := ∏ k ∈ (d.divisors.erase 1).erase d, Polynomial.cyclotomic k ℤ
    have hP_rev : P.reverse = P := by
      dsimp only [P]
      rw [reverse_finset_prod]
      apply Finset.prod_congr rfl
      intro k hk
      have hk1 : k ≠ d := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkdvd : k ∣ d := (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hd_pos
      have hk_le : k ≤ d := Nat.le_of_dvd hd_pos hkdvd
      exact ih k (by omega) (by omega)
    have hP_ne : P ≠ 0 := by
      dsimp only [P]
      rw [Finset.prod_ne_zero_iff]
      intro k _
      exact Polynomial.cyclotomic_ne_zero k ℤ
    have hq_rev : (qInt d).reverse = qInt d :=
      (palindromicPoly_iff_reverse _).mp (palindromicPoly_qInt d)
    have heq : (Polynomial.cyclotomic d ℤ).reverse * P = Polynomial.cyclotomic d ℤ * P := by
      calc (Polynomial.cyclotomic d ℤ).reverse * P
          = (Polynomial.cyclotomic d ℤ).reverse * P.reverse := by rw [hP_rev]
        _ = (Polynomial.cyclotomic d ℤ * P).reverse := (reverse_mul_of_domain _ _).symm
        _ = (qInt d).reverse := by rw [hgeom]
        _ = qInt d := hq_rev
        _ = Polynomial.cyclotomic d ℤ * P := hgeom.symm
    exact mul_right_cancel₀ hP_ne heq

/-- Every product of cyclotomic polynomials `Φ_d` (`d ≥ 2`) is palindromic. -/
public theorem palindromicPoly_of_isCyclotomicProduct {p : Polynomial ℤ}
    (hp : IsCyclotomicProduct p) : PalindromicPoly p := by
  rcases hp with ⟨s, hs, rfl⟩
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, palindromicPoly_iff_reverse, reverse_one_int]
  | cons d t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact palindromicPoly_mul
      (palindromicPoly_cyclotomic d (hs d (Multiset.mem_cons_self d t)))
      (ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk))

/-- **Universal inclusion 26(c) ⊆ 26(a)**:
if `F(Λ_π, q)` is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`), then `π` is rank-symmetric. -/
public theorem isRankSymmetric_of_isCyclotomicProduct {π : Perm (Fin n)}
    (h : IsCyclotomicProduct (rankGenLower π)) : IsRankSymmetric π :=
  palindromicPoly_of_isCyclotomicProduct h

/-! ## Universal necessary condition for Problem 26(c): `P(-1) ≥ 0` -/

/-- Every cyclotomic polynomial `Φ_d` (`d ≥ 2`) evaluates nonnegatively at `-1`. -/
public lemma eval_neg_one_cyclotomic_nonneg (d : ℕ) (hd : 2 ≤ d) :
    0 ≤ (Polynomial.cyclotomic d ℤ).eval (-1) := by
  by_cases h2 : d = 2
  · subst h2
    simp [Polynomial.cyclotomic_two]
  · exact le_of_lt (Polynomial.cyclotomic_pos (by omega : 2 < d) (-1 : ℤ))

/-- **Universal necessary condition for Problem 26(c)**:
every product of cyclotomic polynomials `Φ_d` (`d ≥ 2`) satisfies `p.eval (-1) ≥ 0`. -/
public theorem eval_neg_one_nonneg_of_isCyclotomicProduct {p : Polynomial ℤ}
    (hp : IsCyclotomicProduct p) : 0 ≤ p.eval (-1) := by
  rcases hp with ⟨s, hs, rfl⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul]
    exact mul_nonneg
      (eval_neg_one_cyclotomic_nonneg d (hs d (Multiset.mem_cons_self d t)))
      (ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk))

/-! ## Universal Prime-Degree Cyclotomic Obstruction -/

/-- For every `d ≥ 2` and every prime `p`, if `(p : ℤ) ∣ (cyclotomic d ℤ).eval 1`, then
`p ≤ (cyclotomic d ℤ).natDegree + 1`. -/
public lemma prime_le_natDegree_add_one_cyclotomic {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval 1) :
    p ≤ (Polynomial.cyclotomic d ℤ).natDegree + 1 := by
  by_cases hpp : ∃ q k, q.Prime ∧ q ^ k = d
  · rcases hpp with ⟨q, k, hq, rfl⟩
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · simp at hd
      · omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : Fact q.Prime := ⟨hq⟩
    rw [Polynomial.eval_one_cyclotomic_prime_pow] at hdvd
    have hqp : p ∣ q := Int.ofNat_dvd.mp hdvd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hqp
    subst hpq
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
    have hpow : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    have hmul : p - 1 ≤ p ^ m * (p - 1) := by
      calc p - 1 = 1 * (p - 1) := (one_mul _).symm
        _ ≤ p ^ m * (p - 1) := Nat.mul_le_mul_right _ hpow
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · push Not at hpp
    rw [Polynomial.eval_one_cyclotomic_not_prime_pow (fun {q} hq k ↦ hpp q k hq)] at hdvd
    have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact absurd (Nat.dvd_one.mp h1) hp.ne_one

/-- **Universal Prime-Degree Cyclotomic Obstruction**:
if `P ∈ ℤ[X]` is a product of cyclotomic polynomials `Φ_d` (`d ≥ 2`) and a prime `p` divides
`P.eval 1`, then `p ≤ P.natDegree + 1`.

In particular, any rank-symmetric permutation `π` whose lower-interval cardinality
`|Λ_π| = F(Λ_π, 1)` has a prime factor `p > ℓ(π) + 1` CANNOT belong to Problem **26(c)**
(`IsCyclotomicProduct`), even when `F(Λ_π, -1) = 0` renders the `P(-1) ≥ 0` obstruction blind
(as happens for the simple `S_7` atom `2614753`, where `|Λ| = 58 = 2 · 29` while `ℓ = 9`). -/
public theorem prime_le_natDegree_add_one_of_isCyclotomicProduct {P : Polynomial ℤ}
    (hP : IsCyclotomicProduct P) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ P.eval 1) :
    p ≤ P.natDegree + 1 := by
  rcases hP with ⟨s, hs, rfl⟩
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.eval_one] at hdvd
    exact absurd (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)) hp.ne_one
  | cons d t ih =>
    have hd2 : 2 ≤ d := hs d (Multiset.mem_cons_self d t)
    have ht : ∀ k ∈ t, 2 ≤ k := fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
    rw [Multiset.map_cons, Multiset.prod_cons] at hdvd ⊢
    have hne1 : Polynomial.cyclotomic d ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero d ℤ
    have hne2 : (t.map fun k ↦ Polynomial.cyclotomic k ℤ).prod ≠ 0 := by
      intro hzero
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hzero) with ⟨k, _, hk0⟩
      exact Polynomial.cyclotomic_ne_zero k ℤ hk0
    rw [Polynomial.natDegree_mul hne1 hne2]
    rw [Polynomial.eval_mul] at hdvd
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpInt.dvd_or_dvd hdvd with h1 | h2
    · have := prime_le_natDegree_add_one_cyclotomic hd2 hp h1
      omega
    · have := ih ht h2
      omega

/-! ## Bundled Universal Hierarchy Theorem -/

/-- **Universal Inclusion Chain for Problems 26(a), 26(b), 26(c)**:
for every `n : ℕ` and every `π : Perm (Fin n)`,
`IsSeparable π → DividesQFact π → IsCyclotomicProduct (rankGenLower π) → IsRankSymmetric π`. -/
public theorem hierarchy_inclusions (π : Perm (Fin n)) :
    (IsSeparable π → DividesQFact π) ∧
    (DividesQFact π → IsCyclotomicProduct (rankGenLower π)) ∧
    (IsCyclotomicProduct (rankGenLower π) → IsRankSymmetric π) :=
  ⟨dividesQFact_of_separable,
   isCyclotomicProduct_of_dividesQFact,
   isRankSymmetric_of_isCyclotomicProduct⟩

end WeakBruhat
