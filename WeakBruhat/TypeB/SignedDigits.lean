/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedEvaluation
import Mathlib.Tactic.Ring

/-!
# Reading coefficients from a signed interval evaluation

Recover all coefficients and the degree from one integer. The argument
for the degree avoids recomputing the inversion sets on every row.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open Polynomial FlagMajor RankColumns

/-- Coefficients strictly below the base can be read off individually. -/
theorem coeff_eq_nat_div_mod {p : Polynomial ℤ} {B n : ℕ}
    (hB : 0 < B) (hnn : NonnegPoly p) (hbound : ∀ i, p.coeff i < (B : ℤ))
    (heval : (n : ℤ) = p.eval (B : ℤ)) (k : ℕ) :
    (((n / B ^ k) % B : ℕ) : ℤ) = p.coeff k := by
  let c : ℕ → ℕ := fun i ↦ (p.coeff i).toNat
  have hc_cast : ∀ i, (c i : ℤ) = p.coeff i := fun i ↦ Int.toNat_of_nonneg (hnn i)
  have hc_lt : ∀ i, c i < B := fun i ↦ by
    have := hbound i
    have := hc_cast i
    omega
  have hlo : ∀ m : ℕ, ∑ i ∈ Finset.range m, c i * B ^ i < B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hcm := hc_lt m
      calc (∑ i ∈ Finset.range m, c i * B ^ i) + c m * B ^ m
          < B ^ m + c m * B ^ m := Nat.add_lt_add_right ih _
        _ = (c m + 1) * B ^ m := by ring
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ (m + 1) := by ring
  set N := max (p.natDegree + 1) (k + 1)
  have hp_sum : p.eval (B : ℤ) = ∑ i ∈ Finset.range N, (c i : ℤ) * (B : ℤ) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsplit : Finset.range N = Finset.range (p.natDegree + 1) ∪
        Finset.Ico (p.natDegree + 1) N := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega)]
    have hzero : ∑ i ∈ Finset.Ico (p.natDegree + 1) N, (c i : ℤ) * (B : ℤ) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hci : (c i : ℤ) = 0 := by rw [hc_cast]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hci]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc_cast]
  have hn_nat : n = ∑ i ∈ Finset.range N, c i * B ^ i := by
    have hcast : (n : ℤ) = ((∑ i ∈ Finset.range N, c i * B ^ i : ℕ) : ℤ) := by
      rw [heval, hp_sum]; push_cast; rfl
    exact Int.ofNat.inj hcast
  have hdecomp : n = (∑ i ∈ Finset.range k, c i * B ^ i) +
      B ^ k * (c k + B * ∑ j ∈ Finset.range (N - (k + 1)), c (k + 1 + j) * B ^ j) := by
    rw [hn_nat]
    have hsplit1 : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit1, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega)]
    congr 1
    have hsplit2 : Finset.Ico k N = Insert.insert k (Finset.Ico (k + 1) N) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have hshift : ∑ i ∈ Finset.Ico (k + 1) N, c i * B ^ i =
        ∑ j ∈ Finset.range (N - (k + 1)), c (k + 1 + j) * B ^ (k + 1 + j) := by
      refine Finset.sum_bij (fun i _ ↦ i - (k + 1)) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨k + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [show k + 1 + (i - (k + 1)) = i by omega]
    rw [hshift, mul_add, mul_comm (B ^ k) (c k)]
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_add, pow_one]
    ring
  have hBk : 0 < B ^ k := Nat.pow_pos hB
  have hdiv : n / B ^ k = c k + B * ∑ j ∈ Finset.range (N - (k + 1)), c (k + 1 + j) * B ^ j := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hBk, Nat.div_eq_of_lt (hlo k), zero_add]
  have hmod : (n / B ^ k) % B = c k := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc_lt k)]
  rw [hmod, hc_cast]

def radix : ℕ := 2 ^ bits

def digit (v k : ℕ) : ℕ := (v >>> (bits * k)) % radix

theorem digit_eq (v k : ℕ) : digit v k = (v / radix ^ k) % radix := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul, radix]

theorem coeff_digit {p : Polynomial ℤ} {v : ℕ} (hp : NonnegPoly p)
    (hb : ∀ k, p.coeff k < (radix : ℤ)) (he : (v : ℤ) = p.eval (2 ^ bits)) (k : ℕ) :
    p.coeff k = (digit v k : ℤ) := by
  have hv : (v : ℤ) = p.eval (radix : ℤ) := by simpa [radix] using he
  rw [digit_eq]
  exact (coeff_eq_nat_div_mod (by decide : 0 < radix) hp hb hv k).symm

theorem degree_digits {p : Polynomial ℤ} {v : ℕ} (hp : p ≠ 0)
    (h : ∀ k, p.coeff k = (digit v k : ℤ)) : p.natDegree = v.log2 / bits := by
  have hn : digit v p.natDegree ≠ 0 := by
    have ht : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
    rw [h] at ht
    exact fun hh ↦ ht (by simp [hh])
  have hv : v ≠ 0 := fun h0 ↦ hn (by simp [digit_eq, h0])
  have small : radix ^ (v.log2 / bits) ≤ v := by
    rw [radix, ← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)) (Nat.log2_self_le hv)
  have large : v < radix ^ (v.log2 / bits + 1) := by
    rw [radix, ← pow_mul]
    apply lt_of_lt_of_le Nat.lt_log2_self
    apply Nat.pow_le_pow_right (by decide)
    unfold bits
    omega
  apply le_antisymm
  · by_contra! hgt
    have lt : v < radix ^ p.natDegree :=
      lt_of_lt_of_le large (Nat.pow_le_pow_right (by decide) hgt)
    exact hn (by rw [digit_eq, Nat.div_eq_of_lt lt, Nat.zero_mod])
  · by_contra! hlt
    have hd := coeff_eq_zero_of_natDegree_lt hlt
    rw [h, digit_eq, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by unfold radix bits; positivity)).mpr
      (by rwa [mul_comm, ← pow_succ]))] at hd
    have hh := Nat.div_pos small (by unfold radix bits; positivity)
    omega

def good (v : ℕ) : Bool :=
  let d := v.log2 / bits
  ((List.range (d / 2)).all fun k ↦ decide (digit v k ≤ digit v (k + 1))) ||
    ((List.range ((d + 1) / 2)).any fun k ↦ digit v k != digit v (d - k))

theorem good_sound {p : Polynomial ℤ} {v : ℕ} (hp : p ≠ 0)
    (hc : ∀ k, p.coeff k = (digit v k : ℤ)) (hg : good v = true)
    (hs : PalindromicPoly p) : SymmetricUnimodalPoly p := by
  have hd := degree_digits hp hc
  simp only [good, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, bne_iff_ne] at hg
  rcases hg with h | ⟨k, hk, hne⟩
  · apply symmetricUnimodal_of_palindromic_increasing hs
    intro i j hij hj
    rw [hd] at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply le_trans (ih (by omega))
      rw [hc, hc]
      exact_mod_cast h j (by omega)
  · have he := hs k (by omega)
    rw [hd, hc, hc] at he
    exact (hne (Int.ofNat_inj.mp he)).elim

variable {n : ℕ}

theorem bound_B (h : n.factorial * 2 ^ n < radix) (w : PermB n) (k : ℕ) :
    (rankGenLowerB w).coeff k < (radix : ℤ) := by
  rw [coeff_rankGenLowerB]
  have hb := Finset.card_le_univ ((lowerIntervalB w).filter (fun u ↦ lengthB u = k))
  rw [PermB.card_permB] at hb
  exact_mod_cast lt_of_le_of_lt hb h

end WeakBruhat.SignedInsertion
