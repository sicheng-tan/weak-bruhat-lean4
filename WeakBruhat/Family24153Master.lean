/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Hierarchy

/-!
# Three-Parameter Master Formula for `24153` Inflations & Sharp 26(b) ⊊ 26(c) Separation

This file proves the full three-parameter closed-form theorem discovered by automated conjecturing:
for all `k ≥ 1` (written `k = k' + 1`), `a ≥ 0`, `c ≥ 0`, let
`ω(k', a, c) = 24153[id_{k'+1}, 1, id_a, id_{k'+1}, id_c] ∈ S_{a + c + 2k' + 3}`.
Then:

$$[k' + 2]_q \cdot F(\Lambda_{\omega(k', a, c)}, q) =
  \binom{a + k' + 1}{k' + 1}_q \binom{c + k' + 1}{k' + 1}_q [a + c + k' + 2]_q.$$

Combined with our universal cyclotomic divisor theorem (`Hierarchy.lean`), we obtain:
1. `isCyclotomicProduct_omega24153KAC`: `F(Λ_{ω(k', a, c)}, q)` is **always** a product of
   cyclotomic polynomials `Φ_d` (`d ≥ 2`) (and hence always rank-symmetric) for all `k', a, c`.
2. `not_dividesQFact_omega24153KAC_diag`: at `k' = 0, a = c = m ≥ 2`, `Φ_{m+1}^3` divides
   `[2]_q · F(Λ_{ω(0, m, m)}, q)` while `Φ_{m+1}^3 ∤ [2]_q · [n]!_q` for `n ∈ {2m + 3, 2m + 4}`.
3. `exists_isCyclotomicProduct_not_dividesQFact`: **sharp infinite separation 26(b) ⊊ 26(c)**
   for every `n ≥ 7`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-! ## Section 1: Pure `q`-binomial identities for the 3-parameter master formula -/

/-- Symmetry `qBinom a b = qBinom b a`. -/
public lemma qBinom_comm (a b : ℕ) : qBinom a b = qBinom b a := by
  have h1 := qBinom_mul_qFact_mul_qFact a b
  have h2 := qBinom_mul_qFact_mul_qFact b a
  have hne : qFact a * qFact b ≠ 0 :=
    mul_ne_zero (monic_qFact a).ne_zero (monic_qFact b).ne_zero
  apply mul_right_cancel₀ hne
  calc qBinom a b * (qFact a * qFact b)
      = qBinom a b * qFact a * qFact b := by ring
    _ = qFact (a + b) := h1
    _ = qFact (b + a) := by rw [Nat.add_comm]
    _ = qBinom b a * qFact b * qFact a := h2.symm
    _ = qBinom b a * (qFact a * qFact b) := by ring

/-- Dual `q`-Pascal recurrence:
`qBinom (a + 1) (b + 1) = qBinom (a + 1) b + X ^ (b + 1) * qBinom a (b + 1)`. -/
public lemma qBinom_succ_succ_right (a b : ℕ) :
    qBinom (a + 1) (b + 1) = qBinom (a + 1) b + Polynomial.X ^ (b + 1) * qBinom a (b + 1) := by
  rw [qBinom_comm (a + 1) (b + 1), qBinom_succ_succ b a, qBinom_comm b (a + 1), qBinom_comm (b + 1) a]

/-- `qBinom m 1 = qInt (m + 1)`. -/
public lemma qBinom_one_right (m : ℕ) : qBinom m 1 = qInt (m + 1) := by
  have h := qBinom_mul_qFact_mul_qFact m 1
  have h1 : qFact 1 = 1 := by simp [qFact, qInt]
  have hne : qFact m ≠ 0 := (monic_qFact m).ne_zero
  apply mul_right_cancel₀ hne
  calc qBinom m 1 * qFact m
      = qBinom m 1 * qFact m * qFact 1 := by rw [h1, mul_one]
    _ = qFact (m + 1) := h
    _ = qFact m * qInt (m + 1) := rfl
    _ = qInt (m + 1) * qFact m := mul_comm _ _

/-- Absorption identity: `qBinom m (k' + 1) * [k' + 1]_q = qBinom (m + 1) k' * [m + 1]_q`. -/
private lemma qBinom_absorption (m k' : ℕ) :
    qBinom m (k' + 1) * qInt (k' + 1) = qBinom (m + 1) k' * qInt (m + 1) := by
  have h1 := qBinom_mul_qFact_mul_qFact m (k' + 1)
  have h2 := qBinom_mul_qFact_mul_qFact (m + 1) k'
  have hne : qFact m * qFact k' ≠ 0 :=
    mul_ne_zero (monic_qFact m).ne_zero (monic_qFact k').ne_zero
  apply mul_right_cancel₀ hne
  have heq : m + (k' + 1) = (m + 1) + k' := by omega
  calc qBinom m (k' + 1) * qInt (k' + 1) * (qFact m * qFact k')
      = qBinom m (k' + 1) * qFact m * (qFact k' * qInt (k' + 1)) := by ring
    _ = qBinom m (k' + 1) * qFact m * qFact (k' + 1) := rfl
    _ = qFact (m + (k' + 1)) := h1
    _ = qFact ((m + 1) + k') := by rw [heq]
    _ = qBinom (m + 1) k' * qFact (m + 1) * qFact k' := h2.symm
    _ = qBinom (m + 1) k' * (qFact m * qInt (m + 1)) * qFact k' := rfl
    _ = qBinom (m + 1) k' * qInt (m + 1) * (qFact m * qFact k') := by ring

/-- Telescoping identity: `(1 - X) * [m]_q = 1 - X ^ m`. -/
private lemma one_sub_X_mul_qInt (m : ℕ) :
    (1 - Polynomial.X) * qInt m = 1 - Polynomial.X ^ m := by
  induction m with
  | zero => simp [qInt]
  | succ k ih =>
    rw [qInt, Finset.sum_range_succ, ← qInt, mul_add, ih]
    ring

private lemma qInt_succ_top (m : ℕ) :
    qInt (m + 1) = qInt m + Polynomial.X ^ m := by
  rw [qInt, Finset.sum_range_succ, ← qInt]

private lemma qInt_succ_shift (m : ℕ) :
    qInt (m + 1) = 1 + Polynomial.X * qInt m := by
  induction m with
  | zero => simp [qInt]
  | succ k ih =>
    conv_lhs => rw [qInt_succ_top (k + 1), ih]
    conv_rhs => rw [qInt_succ_top k]
    ring

/-- Hockey-stick sum `S1`: `∑_{s=0}^c X ^ s * qBinom s k' = qBinom c (k' + 1)`. -/
private lemma sum_qBinom_S1 (k' c : ℕ) :
    ∑ s ∈ Finset.range (c + 1), Polynomial.X ^ s * qBinom s k' = qBinom c (k' + 1) := by
  induction c with
  | zero => simp [qBinom_zero_left]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← qBinom_succ_succ m k']

/-- Dual hockey-stick sum `S0`: `∑_{r=0}^a X ^ ((k' + 1) * r) * qBinom (a - r) k' = qBinom a (k' + 1)`. -/
private lemma sum_qBinom_S0 (k' a : ℕ) :
    ∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' =
      qBinom a (k' + 1) := by
  induction a with
  | zero => simp [qBinom_zero_left]
  | succ m ih =>
    rw [Finset.sum_range_succ', mul_zero, pow_zero, one_mul, Nat.sub_zero]
    have hshift :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.X ^ ((k' + 1) * (r + 1)) * qBinom (m + 1 - (r + 1)) k') =
        Polynomial.X ^ (k' + 1) *
          ∑ r ∈ Finset.range (m + 1), Polynomial.X ^ ((k' + 1) * r) * qBinom (m - r) k' := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have heq : (k' + 1) * (r + 1) = (k' + 1) + (k' + 1) * r := by ring
      rw [heq, pow_add, Nat.succ_sub_succ, mul_assoc]
    rw [hshift, ih, add_comm, ← qBinom_succ_succ_right m k']

/-- Weighted sum `S2`:
`[k' + 2]_q * ∑_{s=0}^c X ^ (2 * s) * qBinom s k' = qBinom c (k' + 1) * (1 + X ^ (c + 1) * [k' + 1]_q)`. -/
private lemma sum_qBinom_S2 (k' c : ℕ) :
    qInt (k' + 2) * (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ (2 * s) * qBinom s k') =
      qBinom c (k' + 1) * (1 + Polynomial.X ^ (c + 1) * qInt (k' + 1)) := by
  induction c with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
      qBinom_zero_left, zero_add, pow_one, mul_one]
    exact qInt_succ_shift (k' + 1)
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have habs := qBinom_absorption m k'
    have htel := one_sub_X_mul_qInt (m + 1)
    have hshift := qInt_succ_shift (k' + 1)
    rw [qBinom_succ_succ m k']
    have hkey : (Polynomial.X - 1) * qInt (m + 1) = Polynomial.X ^ (m + 1) - 1 := by
      linear_combination -htel
    linear_combination
      -(Polynomial.X ^ (m + 1) * (Polynomial.X - 1)) * habs -
      Polynomial.X ^ (m + 1) * qBinom (m + 1) k' * hkey +
      Polynomial.X ^ (2 * (m + 1)) * qBinom (m + 1) k' * hshift

/-- Weighted sum `S3`:
`[k' + 2]_q * ∑_{r=0}^a X ^ ((k' + 2) * r) * qBinom (a - r) k' = qBinom a (k' + 1) * ([k' + 1]_q + X ^ (a + k' + 1))`. -/
private lemma sum_qBinom_S3 (k' a : ℕ) :
    qInt (k' + 2) * (∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 2) * r) * qBinom (a - r) k') =
      qBinom a (k' + 1) * (qInt (k' + 1) + Polynomial.X ^ (a + k' + 1)) := by
  induction a with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
      Nat.sub_self, qBinom_zero_left, zero_add, mul_one]
    exact qInt_succ_top (k' + 1)
  | succ m ih =>
    rw [Finset.sum_range_succ', mul_zero, pow_zero, one_mul, Nat.sub_zero]
    have hshift :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.X ^ ((k' + 2) * (r + 1)) * qBinom (m + 1 - (r + 1)) k') =
        Polynomial.X ^ (k' + 2) *
          ∑ r ∈ Finset.range (m + 1), Polynomial.X ^ ((k' + 2) * r) * qBinom (m - r) k' := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have heq : (k' + 2) * (r + 1) = (k' + 2) + (k' + 2) * r := by ring
      rw [heq, pow_add, Nat.succ_sub_succ, mul_assoc]
    rw [hshift, mul_add, ← mul_assoc, mul_comm (qInt (k' + 2)) (Polynomial.X ^ (k' + 2)),
      mul_assoc, ih]
    have habs := qBinom_absorption m k'
    have htel := one_sub_X_mul_qInt (m + 1)
    have htop := qInt_succ_top (k' + 1)
    rw [qBinom_succ_succ_right m k']
    have hpow1 : (Polynomial.X : Polynomial ℤ) ^ (k' + 2) = Polynomial.X ^ (k' + 1) * Polynomial.X := by ring
    have hpow2 : (Polynomial.X : Polynomial ℤ) ^ (m + 1 + k' + 1) = Polynomial.X ^ (k' + 2) * Polynomial.X ^ m := by ring
    have hpow3 : (Polynomial.X : Polynomial ℤ) ^ (m + k' + 1) = Polynomial.X ^ (k' + 1) * Polynomial.X ^ m := by ring
    have hpow4 : (Polynomial.X : Polynomial ℤ) ^ (k' + 1) * Polynomial.X ^ (m + 1) =
        Polynomial.X ^ (k' + 2) * Polynomial.X ^ m := by ring
    linear_combination
      Polynomial.X ^ (k' + 1) * (Polynomial.X - 1) * habs -
      Polynomial.X ^ (k' + 1) * qBinom (m + 1) k' * htel +
      qBinom (m + 1) k' * htop +
      qBinom m (k' + 1) * qInt (k' + 1) * hpow1 -
      qBinom (m + 1) k' * hpow4 +
      qBinom m (k' + 1) * Polynomial.X ^ (k' + 1) * (Polynomial.X * hpow3 - hpow2)

/-- **Master Algebraic `q`-Binomial Identity**:
$$[k' + 2]_q \sum_{r=0}^a \sum_{s=0}^c X^{(k'+1)r} \mathrm{qBinom}(a-r, k') \cdot
  X^{2s} \mathrm{qBinom}(s, k') \cdot [r + c - s + 1]_q =
  \mathrm{qBinom}(a, k'+1) \cdot \mathrm{qBinom}(c, k'+1) \cdot [a + c + k' + 2]_q.$$ -/
private theorem master_qBinom_identity (k' a c : ℕ) :
    qInt (k' + 2) *
      (∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (c + 1),
        Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
        (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1)) =
      qBinom a (k' + 1) * qBinom c (k' + 1) * qInt (a + c + k' + 2) := by
  have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h
    simp [Polynomial.coeff_one] at this
  apply mul_left_cancel₀ hne
  have h1 : (1 - Polynomial.X) *
      (∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (c + 1),
        Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
        (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1)) =
      (∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k') *
        (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ (2 * s) * qBinom s k') -
      Polynomial.X ^ (c + 1) *
        (∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 2) * r) * qBinom (a - r) k') *
        (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ s * qBinom s k') := by
    rw [Finset.mul_sum]
    have hsplit : ∀ r ∈ Finset.range (a + 1),
        (1 - Polynomial.X) *
          (∑ s ∈ Finset.range (c + 1),
            Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
            (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1)) =
        (Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k') *
          (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ (2 * s) * qBinom s k') -
        Polynomial.X ^ (c + 1) * (Polynomial.X ^ ((k' + 2) * r) * qBinom (a - r) k') *
          (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ s * qBinom s k') := by
      intro r _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hs_le : s ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have htel := one_sub_X_mul_qInt (r + c - s + 1)
      have hkr : (k' + 2) * r = (k' + 1) * r + r := by ring
      have hexp : (k' + 1) * r + 2 * s + (r + c - s + 1) = (c + 1) + (k' + 2) * r + s := by
        omega
      have hpow : (Polynomial.X : Polynomial ℤ) ^ ((k' + 1) * r) * Polynomial.X ^ (2 * s) *
          Polynomial.X ^ (r + c - s + 1) =
          Polynomial.X ^ (c + 1) * Polynomial.X ^ ((k' + 2) * r) * Polynomial.X ^ s := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
      linear_combination
        Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
          (Polynomial.X ^ (2 * s) * qBinom s k') * htel -
        qBinom (a - r) k' * qBinom s k' * hpow
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
  have hS0 := sum_qBinom_S0 k' a
  have hS1 := sum_qBinom_S1 k' c
  have hS2 := sum_qBinom_S2 k' c
  have hS3 := sum_qBinom_S3 k' a
  have htelR := one_sub_X_mul_qInt (a + c + k' + 2)
  have hpowR : (Polynomial.X : Polynomial ℤ) ^ (c + 1) * Polynomial.X ^ (a + k' + 1) =
      Polynomial.X ^ (a + c + k' + 2) := by
    rw [← pow_add]; congr 1; omega
  calc (1 - Polynomial.X) * (qInt (k' + 2) *
          (∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (c + 1),
            Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
            (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1)))
      = qInt (k' + 2) * ((1 - Polynomial.X) *
          (∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (c + 1),
            Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
            (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1))) := by ring
    _ = qInt (k' + 2) *
          ((∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k') *
            (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ (2 * s) * qBinom s k') -
           Polynomial.X ^ (c + 1) *
            (∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 2) * r) * qBinom (a - r) k') *
            (∑ s ∈ Finset.range (c + 1), Polynomial.X ^ s * qBinom s k')) := by rw [h1]
    _ = qBinom a (k' + 1) *
          (qInt (k' + 2) * ∑ s ∈ Finset.range (c + 1), Polynomial.X ^ (2 * s) * qBinom s k') -
        Polynomial.X ^ (c + 1) *
          (qInt (k' + 2) * ∑ r ∈ Finset.range (a + 1), Polynomial.X ^ ((k' + 2) * r) * qBinom (a - r) k') *
          qBinom c (k' + 1) := by rw [hS0, hS1]; ring
    _ = qBinom a (k' + 1) * (qBinom c (k' + 1) * (1 + Polynomial.X ^ (c + 1) * qInt (k' + 1))) -
        Polynomial.X ^ (c + 1) * (qBinom a (k' + 1) * (qInt (k' + 1) + Polynomial.X ^ (a + k' + 1))) *
          qBinom c (k' + 1) := by rw [hS2, hS3]
    _ = qBinom a (k' + 1) * qBinom c (k' + 1) * (1 - Polynomial.X ^ (a + c + k' + 2)) := by
        linear_combination -qBinom a (k' + 1) * qBinom c (k' + 1) * hpowR
    _ = (1 - Polynomial.X) * (qBinom a (k' + 1) * qBinom c (k' + 1) * qInt (a + c + k' + 2)) := by
        linear_combination -qBinom a (k' + 1) * qBinom c (k' + 1) * htelR

/-! ## Section 2: Generating function of monotone tuples `Fin k → Fin (m + 1)` -/

/-- Monotone `k`-tuples with entries in `{0, ..., m}`. -/
public abbrev MonoTuple (m k : ℕ) := { f : Fin k → Fin (m + 1) // Monotone f }

/-- Total indexing of a `MonoTuple` by a natural number (avoids dependent proofs in predicates). -/
public def tupAt {m k : ℕ} (f : MonoTuple m k) (idx : ℕ) : ℕ :=
  if h : idx < k then (f.1 ⟨idx, h⟩).val else 0

private lemma tupAt_lt {m k : ℕ} (f : MonoTuple m k) {idx : ℕ} (h : idx < k) :
    tupAt f idx = (f.1 ⟨idx, h⟩).val := by
  simp only [tupAt, h, ↓reduceDIte]

private lemma tupAt_fin {m k : ℕ} (f : MonoTuple m k) (j : Fin k) :
    tupAt f j.val = (f.1 j).val := by
  rw [tupAt_lt f j.isLt]

private lemma tupAt_mono {m k : ℕ} (f : MonoTuple m k) {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    tupAt f i ≤ tupAt f j := by
  rw [tupAt_lt f (lt_of_le_of_lt hij hj), tupAt_lt f hj]
  exact f.2 (Fin.le_def.mpr hij)

/-- Sum of all entries of a monotone tuple. -/
private def tupleWeight {m k : ℕ} (f : MonoTuple m k) : ℕ :=
  ∑ i : Fin k, (f.1 i).val

/-- Helper: appending a maximum element `s ≥ g i` preserves monotonicity. -/
private lemma monotone_snoc {m k' s : ℕ} (hs : s ≤ m) (g : MonoTuple s k') :
    Monotone (Fin.snoc (fun i : Fin k' ↦ (⟨(g.1 i).val, by have := (g.1 i).isLt; omega⟩ : Fin (m + 1)))
      ⟨s, by omega⟩) := by
  intro i j hij
  revert j hij
  refine Fin.lastCases ?_ ?_ i
  · intro j hij
    have hj : j = Fin.last k' := le_antisymm (Fin.le_last j) hij
    subst hj; exact le_rfl
  · intro i' j hij
    revert hij
    refine Fin.lastCases ?_ ?_ j
    · intro _
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      show (g.1 i').val ≤ s
      have := (g.1 i').isLt; omega
    · intro j' hij
      simp only [Fin.snoc_castSucc]
      exact g.2 (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Generating polynomial of monotone tuples `Fin k → Fin (m + 1)` equals `qBinom m k`. -/
private lemma sum_monoTuple_eq_qBinom (m k : ℕ) :
    (∑ f : MonoTuple m k, (Polynomial.X : Polynomial ℤ) ^ tupleWeight f) = qBinom m k := by
  classical
  induction k generalizing m with
  | zero =>
    have huniv : (Finset.univ : Finset (MonoTuple m 0)) =
        {⟨Fin.elim0, fun i _ _ ↦ i.elim0⟩} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (funext fun i ↦ i.elim0)
    rw [huniv, Finset.sum_singleton, tupleWeight, Finset.univ_eq_empty, Finset.sum_empty,
      pow_zero, qBinom_zero_right]
  | succ k' ih =>
    rw [← sum_qBinom_S1 k' m]
    have hpart : (∑ f : MonoTuple m (k' + 1), (Polynomial.X : Polynomial ℤ) ^ tupleWeight f) =
        ∑ s ∈ Finset.range (m + 1),
          ∑ f ∈ (Finset.univ : Finset (MonoTuple m (k' + 1))).filter
            (fun f ↦ (f.1 ⟨k', Nat.lt_succ_self k'⟩).val = s),
            (Polynomial.X : Polynomial ℤ) ^ tupleWeight f := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : MonoTuple m (k' + 1) ↦
          (f.1 ⟨k', Nat.lt_succ_self k'⟩).val)]
      intro f _
      exact Finset.mem_range.mpr (f.1 ⟨k', Nat.lt_succ_self k'⟩).isLt
    rw [hpart]
    apply Finset.sum_congr rfl
    intro s hs
    have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← ih s, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun g _ ↦
      ⟨Fin.snoc (fun i : Fin k' ↦ ⟨(g.1 i).val, by have := (g.1 i).isLt; omega⟩) ⟨s, by omega⟩,
       monotone_snoc hs_le g⟩) ?_ ?_ ?_ ?_
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)) = Fin.last k' := rfl
      rw [hlast, Fin.snoc_last]
    · intro g₁ _ g₂ _ h
      apply Subtype.ext; funext i
      have hi := congrArg (fun f : MonoTuple m (k' + 1) ↦ (f.1 i.castSucc).val) h
      simp only [Fin.snoc_castSucc] at hi
      exact Fin.ext hi
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let g : MonoTuple s k' :=
        ⟨fun i ↦ ⟨(f.1 i.castSucc).val, by
          have hle : f.1 i.castSucc ≤ f.1 ⟨k', Nat.lt_succ_self k'⟩ :=
            f.2 (Fin.le_def.mpr (by show i.val ≤ k'; omega))
          show (f.1 i.castSucc).val < s + 1
          have : (f.1 i.castSucc).val ≤ (f.1 ⟨k', Nat.lt_succ_self k'⟩).val := hle
          omega⟩,
         fun i j hij ↦ f.2 (Fin.castSucc_le_castSucc_iff.mp hij)⟩
      refine ⟨g, Finset.mem_univ _, Subtype.ext (funext fun i ↦ ?_)⟩
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        exact Fin.ext hf.symm
      · intro j; simp only [Fin.snoc_castSucc]; rfl
    · intro g _
      rw [← pow_add]
      congr 1
      simp only [tupleWeight]
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      omega

/-- Monotone `(k' + 1)`-tuples with minimum entry `f 0 = r` have generating function
`X ^ ((k' + 1) * r) * qBinom (a - r) k'`. -/
private lemma sum_monoTuple_min_eq (k' a r : ℕ) (hr : r ≤ a) :
    (∑ f ∈ (Finset.univ : Finset (MonoTuple a (k' + 1))).filter
        (fun f ↦ (f.1 ⟨0, Nat.zero_lt_succ k'⟩).val = r),
      (Polynomial.X : Polynomial ℤ) ^ tupleWeight f) =
      Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' := by
  classical
  rw [← sum_monoTuple_eq_qBinom (a - r) k', Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun g _ ↦
    ⟨Fin.cons ⟨r, by omega⟩ (fun i : Fin k' ↦ ⟨r + (g.1 i).val, by have := (g.1 i).isLt; omega⟩),
     by
       intro i j hij
       revert j hij
       refine Fin.cases ?_ ?_ i
       · intro j _
         refine Fin.cases (by exact le_rfl) (fun j' ↦ ?_) j
         simp only [Fin.cons_zero, Fin.cons_succ]
         show r ≤ r + (g.1 j').val; omega
       · intro i' j hij
         revert hij
         refine Fin.cases ?_ ?_ j
         · intro h
           have : i'.succ.val ≤ (0 : Fin (k' + 1)).val := h
           simp at this
         · intro j' hij'
           simp only [Fin.cons_succ]
           have hle : (g.1 i').val ≤ (g.1 j').val := g.2 (Fin.succ_le_succ_iff.mp hij')
           show r + (g.1 i').val ≤ r + (g.1 j').val; omega⟩) ?_ ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · intro g₁ _ g₂ _ h
    apply Subtype.ext; funext i
    have hi := congrArg (fun f : MonoTuple a (k' + 1) ↦ (f.1 i.succ).val) h
    simp only [Fin.cons_succ] at hi
    exact Fin.ext (by omega)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let g : MonoTuple (a - r) k' :=
      ⟨fun i ↦ ⟨(f.1 i.succ).val - r, by have := (f.1 i.succ).isLt; omega⟩,
       fun i j hij ↦ by
         have hle : (f.1 i.succ).val ≤ (f.1 j.succ).val := f.2 (Fin.succ_le_succ_iff.mpr hij)
         show (f.1 i.succ).val - r ≤ (f.1 j.succ).val - r; omega⟩
    refine ⟨g, Finset.mem_univ _, Subtype.ext (funext fun i ↦ ?_)⟩
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      exact Fin.ext hf.symm
    · intro j
      simp only [Fin.cons_succ]
      have hge : r ≤ (f.1 j.succ).val := by
        have := f.2 (Fin.zero_le j.succ)
        have h0 : (f.1 0).val = r := hf
        have : (f.1 0).val ≤ (f.1 j.succ).val := this
        omega
      exact Fin.ext (by dsimp [g]; omega)
  · intro g _
    rw [← pow_add]
    congr 1
    simp only [tupleWeight]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring

/-- Monotone `(k' + 1)`-tuples with maximum entry `f ⟨k', _⟩ = s` have generating function
`X ^ s * qBinom s k'`. -/
private lemma sum_monoTuple_max_eq (k' c s : ℕ) (hs : s ≤ c) :
    (∑ g ∈ (Finset.univ : Finset (MonoTuple c (k' + 1))).filter
        (fun g ↦ (g.1 ⟨k', Nat.lt_succ_self k'⟩).val = s),
      (Polynomial.X : Polynomial ℤ) ^ tupleWeight g) =
      Polynomial.X ^ s * qBinom s k' := by
  classical
  rw [← sum_monoTuple_eq_qBinom s k', Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun g _ ↦
    ⟨Fin.snoc (fun i : Fin k' ↦ ⟨(g.1 i).val, by have := (g.1 i).isLt; omega⟩) ⟨s, by omega⟩,
     monotone_snoc hs g⟩) ?_ ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : (⟨k', Nat.lt_succ_self k'⟩ : Fin (k' + 1)) = Fin.last k' := rfl
    rw [hlast, Fin.snoc_last]
  · intro g₁ _ g₂ _ h
    apply Subtype.ext; funext i
    have hi := congrArg (fun f : MonoTuple c (k' + 1) ↦ (f.1 i.castSucc).val) h
    simp only [Fin.snoc_castSucc] at hi
    exact Fin.ext hi
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let g : MonoTuple s k' :=
      ⟨fun i ↦ ⟨(f.1 i.castSucc).val, by
        have hle : f.1 i.castSucc ≤ f.1 ⟨k', Nat.lt_succ_self k'⟩ :=
          f.2 (Fin.le_def.mpr (by show i.val ≤ k'; omega))
        show (f.1 i.castSucc).val < s + 1
        have : (f.1 i.castSucc).val ≤ (f.1 ⟨k', Nat.lt_succ_self k'⟩).val := hle
        omega⟩,
       fun i j hij ↦ f.2 (Fin.castSucc_le_castSucc_iff.mp hij)⟩
    refine ⟨g, Finset.mem_univ _, Subtype.ext (funext fun i ↦ ?_)⟩
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact Fin.ext hf.symm
    · intro j; simp only [Fin.snoc_castSucc]; rfl
  · intro g _
    rw [← pow_add]
    congr 1
    simp only [tupleWeight]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    omega

/-! ## Section 3: Universal Permutation Construction from a Strict Total Order -/

/-- Given any decidable strict total order `lt` on `Fin N`, construct the unique permutation
`u : Perm (Fin N)` whose value-order `u.symm x < u.symm y` coincides with `lt x y`. -/
public noncomputable def permOfStrictTotalOrder {N : ℕ} (lt : Fin N → Fin N → Prop)
    [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x) : Perm (Fin N) :=
  let pos : Fin N → ℕ := fun v ↦ (Finset.univ.filter fun w ↦ lt w v).card
  have hlt : ∀ v, pos v < N := by
    intro v
    have hss : (Finset.univ.filter fun w ↦ lt w v) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨v, Finset.mem_univ v, by simp [hirr v]⟩
    simpa [pos] using Finset.card_lt_card hss
  have hmono : ∀ x y, lt x y → pos x < pos y := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩, by simp [hirr x]⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact htrans w x y hw hxy
  have hinj : Function.Injective (fun v : Fin N ↦ (⟨pos v, hlt v⟩ : Fin N)) := by
    intro x y h
    have hpeq : pos x = pos y := congrArg Fin.val h
    rcases htri x y with hxy | rfl | hyx
    · exact absurd hpeq (ne_of_lt (hmono x y hxy))
    · rfl
    · exact absurd hpeq (ne_of_gt (hmono y x hyx))
  (Equiv.ofBijective (fun v ↦ ⟨pos v, hlt v⟩) (Finite.injective_iff_bijective.mp hinj)).symm

private lemma permOfStrictTotalOrder_symm_lt_iff {N : ℕ} (lt : Fin N → Fin N → Prop)
    [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (x y : Fin N) :
    (permOfStrictTotalOrder lt hirr htrans htri).symm x <
      (permOfStrictTotalOrder lt hirr htrans htri).symm y ↔ lt x y := by
  have hmono : ∀ a b, lt a b →
      (Finset.univ.filter fun w ↦ lt w a).card < (Finset.univ.filter fun w ↦ lt w b).card := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp [hirr a]⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact htrans w a b hw hab
  have hsymm : ∀ v : Fin N,
      ((permOfStrictTotalOrder lt hirr htrans htri).symm v).val =
        (Finset.univ.filter fun w ↦ lt w v).card := by
    intro v; unfold permOfStrictTotalOrder; simp
  rw [Fin.lt_def, hsymm x, hsymm y]
  constructor
  · intro h
    rcases htri x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd h (lt_irrefl _)
    · exact absurd (lt_trans h (hmono y x hyx)) (lt_irrefl _)
  · exact hmono x y

private lemma mem_invSet_permOfStrictTotalOrder {N : ℕ} (lt : Fin N → Fin N → Prop)
    [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    {x y : Fin N} :
    (x, y) ∈ invSet (permOfStrictTotalOrder lt hirr htrans htri) ↔ x < y ∧ lt y x := by
  rw [mem_invSet_mk, permOfStrictTotalOrder_symm_lt_iff]

/-! ## Section 4: The 3-parameter permutation `omega24153KAC k' a c` and its lower interval -/

/-- The target inversion predicate on `Fin (a + c + 2 * k' + 3)` for a state `(lam, mu, t)`:
* `B_2 = [0, a)`, `B_0 = [a, a + k' + 1)`, `B_4 = [a + k' + 1, a + k' + 1 + c)`,
* `v* = a + k' + 1 + c`, `B_3 = [a + k' + 2 + c, a + c + 2 * k' + 3)`. -/
public def kacInv (k' a c : ℕ) (lam : MonoTuple a (k' + 1)) (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (x y : Fin (a + c + 2 * k' + 3)) : Prop :=
  let s := (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val
  let M2 := t - (c - s)
  let M4 := min c (s + t)
  (x.val < a ∧ a ≤ y.val ∧ y.val < a + k' + 1 ∧
      a - tupAt lam (a + k' - y.val) ≤ x.val) ∨
  (x.val < a ∧ y.val = a + k' + 1 + c ∧ a - M2 ≤ x.val) ∨
  (a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧ y.val = a + k' + 1 + c ∧
      a + k' + 1 + c - M4 ≤ x.val) ∨
  (a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧ a + k' + 2 + c ≤ y.val ∧
      a + k' + 1 + c - tupAt mu (a + c + 2 * k' + 2 - y.val) ≤ x.val)

public instance instDecidableKacInv (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ) :
    DecidableRel (kacInv k' a c lam mu t) := by
  intro x y; unfold kacInv; infer_instance

/-- The strict total order induced by `kacInv` on `Fin (a + c + 2 * k' + 3)`. -/
public def kacLt (k' a c : ℕ) (lam : MonoTuple a (k' + 1)) (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (x y : Fin (a + c + 2 * k' + 3)) : Prop :=
  (x < y ∧ ¬ kacInv k' a c lam mu t x y) ∨ (y < x ∧ kacInv k' a c lam mu t y x)

public instance instDecidableKacLt (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ) :
    DecidableRel (kacLt k' a c lam mu t) := by
  intro x y; unfold kacLt; infer_instance

/-- Biconvexity of `kacInv`: for any valid `(lam, mu, t)` (`t ≤ lam 0 + c - mu k'`),
`kacInv` is transitive and its complement among ordered pairs is transitive. -/
private lemma kacInv_biconvex (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) :
    (∀ x y z : Fin (a + c + 2 * k' + 3), x < y → y < z →
      kacInv k' a c lam mu t x y → kacInv k' a c lam mu t y z → kacInv k' a c lam mu t x z) ∧
    (∀ x y z : Fin (a + c + 2 * k' + 3), x < y → y < z →
      kacInv k' a c lam mu t x z → kacInv k' a c lam mu t x y ∨ kacInv k' a c lam mu t y z) := by
  let r := (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val
  let s := (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val
  have hr_le : ∀ idx < k' + 1, r ≤ tupAt lam idx := fun idx hidx ↦ by
    rw [tupAt_lt lam hidx]; exact lam.2 (Fin.zero_le ⟨idx, hidx⟩)
  have hs_ge : ∀ idx < k' + 1, tupAt mu idx ≤ s := fun idx hidx ↦ by
    rw [tupAt_lt mu hidx]; exact mu.2 (Fin.le_def.mpr (by show idx ≤ k'; omega))
  have hs_le_c : s ≤ c := Nat.lt_succ_iff.mp (mu.1 ⟨k', Nat.lt_succ_self k'⟩).isLt
  have hM2_le_r : t - (c - s) ≤ r := by omega
  have hM4_ge_s : s ≤ min c (s + t) := by omega
  constructor
  · intro x y z _ _ hxy hyz
    unfold kacInv at hxy hyz
    rcases hxy with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      rcases hyz with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
      omega
  · intro x y z hxy hyz hxz
    have hxyv : x.val < y.val := hxy
    have hyzv : y.val < z.val := hyz
    have hzlt := z.isLt
    unfold kacInv at hxz ⊢
    rcases hxz with ⟨hx1, hz1, hz2, hxb⟩ | ⟨hx1, hz1, hxb⟩ | ⟨hx1, hx2, hz1, hxb⟩ | ⟨hx1, hx2, hz1, hxb⟩
    · by_cases hy : y.val < a
      · right; left; exact ⟨hy, hz1, hz2, by omega⟩
      · left; left
        have hmono := tupAt_mono lam (i := a + k' - z.val) (j := a + k' - y.val)
          (by omega) (by omega)
        exact ⟨hx1, by omega, by omega, by omega⟩
    · by_cases hy1 : y.val < a
      · right; right; left; exact ⟨hy1, hz1, by omega⟩
      · by_cases hy2 : y.val < a + k' + 1
        · left; left
          have hle := hr_le (a + k' - y.val) (by omega)
          exact ⟨hx1, by omega, hy2, by omega⟩
        · right; right; right; left
          have hM2_pos : 0 < t - (c - s) := by omega
          have hM4_eq : min c (s + t) = c := by omega
          exact ⟨by omega, by omega, hz1, by omega⟩
    · right; right; right; left
      exact ⟨by omega, by omega, hz1, by omega⟩
    · by_cases hy1 : y.val < a + k' + 1 + c
      · right; right; right; right
        exact ⟨by omega, hy1, hz1, by omega⟩
      · by_cases hy2 : y.val = a + k' + 1 + c
        · left; right; right; left
          have hle := hs_ge (a + c + 2 * k' + 2 - z.val) (by omega)
          exact ⟨hx1, hx2, hy2, by omega⟩
        · left; right; right; right
          have hmono := tupAt_mono mu (i := a + c + 2 * k' + 2 - z.val)
            (j := a + c + 2 * k' + 2 - y.val) (by omega) (by omega)
          exact ⟨hx1, hx2, by omega, by omega⟩

public lemma kacLt_strictTotalOrder (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) :
    (∀ x, ¬ kacLt k' a c lam mu t x x) ∧
    (∀ x y z, kacLt k' a c lam mu t x y → kacLt k' a c lam mu t y z → kacLt k' a c lam mu t x z) ∧
    (∀ x y, kacLt k' a c lam mu t x y ∨ x = y ∨ kacLt k' a c lam mu t y x) := by
  have ⟨hinv_tr, hnot_tr⟩ := kacInv_biconvex k' a c lam mu t ht
  refine ⟨?_, ?_, ?_⟩
  · intro x h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl x h
  · intro x y z hxy hyz
    rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
      rcases hyz with ⟨hyz1, hyz2⟩ | ⟨hyz1, hyz2⟩
    · left
      refine ⟨lt_trans hxy1 hyz1, fun hxz ↦ ?_⟩
      rcases hnot_tr x y z hxy1 hyz1 hxz with h | h
      · exact hxy2 h
      · exact hyz2 h
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · left; exact ⟨hxz, fun h ↦ hxy2 (hinv_tr x z y hxz hyz1 h hyz2)⟩
      · exact absurd hyz2 hxy2
      · right
        rcases hnot_tr z x y hzx hxy1 hyz2 with h | h
        · exact ⟨hzx, h⟩
        · exact absurd h hxy2
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · left; exact ⟨hxz, fun h ↦ hyz2 (hinv_tr y x z hxy1 hxz hxy2 h)⟩
      · exact absurd hxy2 hyz2
      · right
        rcases hnot_tr y z x hyz1 hzx hxy2 with h | h
        · exact absurd h hyz2
        · exact ⟨hzx, h⟩
    · right
      exact ⟨lt_trans hyz1 hxy1, hinv_tr z y x hyz1 hxy1 hyz2 hxy2⟩
  · intro x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · by_cases hi : kacInv k' a c lam mu t x y
      · right; right; exact Or.inr ⟨hxy, hi⟩
      · left; exact Or.inl ⟨hxy, hi⟩
    · right; left; rfl
    · by_cases hi : kacInv k' a c lam mu t y x
      · left; exact Or.inr ⟨hyx, hi⟩
      · right; right; exact Or.inl ⟨hyx, hi⟩

/-- State permutation in `Perm (Fin (a + c + 2 * k' + 3))` associated to `(lam, mu, t)`. -/
public noncomputable def kacStatePerm (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) :
    Perm (Fin (a + c + 2 * k' + 3)) :=
  let h := kacLt_strictTotalOrder k' a c lam mu t ht
  permOfStrictTotalOrder (kacLt k' a c lam mu t) h.1 h.2.1 h.2.2

private lemma mem_invSet_kacStatePerm (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val)
    {x y : Fin (a + c + 2 * k' + 3)} :
    (x, y) ∈ invSet (kacStatePerm k' a c lam mu t ht) ↔ kacInv k' a c lam mu t x y := by
  unfold kacStatePerm
  rw [mem_invSet_permOfStrictTotalOrder]
  unfold kacLt
  constructor
  · rintro ⟨hxy, ⟨hyx, _⟩ | ⟨_, hinv⟩⟩
    · exact absurd (lt_trans hxy hyx) (lt_irrefl _)
    · exact hinv
  · intro hinv
    have hxy : x < y := by
      unfold kacInv at hinv
      rcases hinv with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
        exact Fin.lt_def.mpr (by omega)
    exact ⟨hxy, Or.inr ⟨hxy, hinv⟩⟩

/-- The maximal state `lam ≡ a`, `mu ≡ c`, `t = a` defines `omega24153KAC k' a c`
(equal to `24153[id_{k'+1}, 1, id_a, id_{k'+1}, id_c] ∈ S_{a + c + 2 * k' + 3}`). -/
public noncomputable def omega24153KAC (k' a c : ℕ) : Perm (Fin (a + c + 2 * k' + 3)) :=
  let lamMax : MonoTuple a (k' + 1) := ⟨fun _ ↦ ⟨a, Nat.lt_succ_self a⟩, fun _ _ _ ↦ le_rfl⟩
  let muMax : MonoTuple c (k' + 1) := ⟨fun _ ↦ ⟨c, Nat.lt_succ_self c⟩, fun _ _ _ ↦ le_rfl⟩
  kacStatePerm k' a c lamMax muMax a (by simp [lamMax, muMax])

private lemma mem_invSet_omega24153KAC (k' a c : ℕ) {x y : Fin (a + c + 2 * k' + 3)} :
    (x, y) ∈ invSet (omega24153KAC k' a c) ↔
      (x.val < a ∧ a ≤ y.val ∧ y.val < a + k' + 1) ∨
      (x.val < a ∧ y.val = a + k' + 1 + c) ∨
      (a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧ y.val = a + k' + 1 + c) ∨
      (a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧ a + k' + 2 + c ≤ y.val) := by
  have hylt := y.isLt
  unfold omega24153KAC
  rw [mem_invSet_kacStatePerm]
  unfold kacInv
  constructor
  · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩)
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left
      have hidx : a + k' - y.val < k' + 1 := by omega
      rw [tupAt_lt _ hidx]
      exact ⟨h1, h2, h3, by simp⟩
    · right; left
      exact ⟨h1, h2, by simp⟩
    · right; right; left
      exact ⟨h1, h2, h3, by simp; omega⟩
    · right; right; right
      have hidx : a + c + 2 * k' + 2 - y.val < k' + 1 := by omega
      rw [tupAt_lt _ hidx]
      exact ⟨h1, h2, h3, by simp; omega⟩

/-- Block sizes realizing `omega24153KAC k' a c` as `perm24153[id_{k'+1}, id_1, id_a, id_{k'+1}, id_c]`. -/
public def size24153KAC (k' a c : ℕ) : Fin 5 → ℕ := ![k' + 1, 1, a, k' + 1, c]

/-- Total size of `size24153KAC k' a c`. -/
public lemma sum_size24153KAC (k' a c : ℕ) :
    (∑ r : Fin 5, size24153KAC k' a c r) = a + c + 2 * k' + 3 := by
  simp [size24153KAC, Fin.sum_univ_five]; omega

private lemma mem_invSet_castPerm_kac {m n : ℕ} (h : m = n) (π : Perm (Fin m)) (x y : Fin n) :
    (x, y) ∈ invSet (castPerm h π) ↔ (finCongr h.symm x, finCongr h.symm y) ∈ invSet π := by
  rw [mem_invSet_mk, mem_invSet_mk]
  change (x < y ∧ finCongr h (π.symm (finCongr h.symm y)) <
      finCongr h (π.symm (finCongr h.symm x))) ↔
    finCongr h.symm x < finCongr h.symm y ∧
      π.symm (finCongr h.symm y) < π.symm (finCongr h.symm x)
  simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]

private lemma mem_invSet_perm24153_kac (a b : Fin 5) :
    (a, b) ∈ invSet perm24153 ↔
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 3) ∨
      (a.val = 2 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 4) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma valBlockEquiv_24153KAC_val (k' a c : ℕ) (v : Fin 5)
    (j : Fin (size24153KAC k' a c (perm24153.symm v))) :
    (valBlockEquiv perm24153 (size24153KAC k' a c) ⟨v, j⟩).val =
      match v with
      | ⟨0, _⟩ => j.val
      | ⟨1, _⟩ => a + j.val
      | ⟨2, _⟩ => a + k' + 1 + j.val
      | ⟨3, _⟩ => a + k' + 1 + c + j.val
      | ⟨4, _⟩ => a + k' + 2 + c + j.val := by
  change (finSigmaFinEquiv (n := fun u ↦ size24153KAC k' a c (perm24153.symm u)) ⟨v, j⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  have h0 : perm24153.symm 0 = 2 := by decide
  have h1 : perm24153.symm 1 = 0 := by decide
  have h2 : perm24153.symm 2 = 4 := by decide
  have h3 : perm24153.symm 3 = 1 := by decide
  match v with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp [size24153KAC, h0]
  | ⟨2, _⟩ => simp [Fin.sum_univ_succ, size24153KAC, h0, h1]; omega
  | ⟨3, _⟩ => simp [Fin.sum_univ_succ, size24153KAC, h0, h1, h2]; omega
  | ⟨4, _⟩ => simp [Fin.sum_univ_succ, size24153KAC, h0, h1, h2, h3]; omega

private lemma size24153KAC_symm (k' a c : ℕ) (v : Fin 5) :
    size24153KAC k' a c (perm24153.symm v) =
      match v with
      | ⟨0, _⟩ => a | ⟨1, _⟩ => k' + 1 | ⟨2, _⟩ => c | ⟨3, _⟩ => 1 | ⟨4, _⟩ => k' + 1 := by
  have h0 : perm24153.symm 0 = 2 := by decide
  have h1 : perm24153.symm 1 = 0 := by decide
  have h2 : perm24153.symm 2 = 4 := by decide
  have h3 : perm24153.symm 3 = 1 := by decide
  have h4 : perm24153.symm 4 = 3 := by decide
  fin_cases v <;> simp [size24153KAC, h0, h1, h2, h3, h4]

/-- `omega24153KAC k' a c` equals the identity inflation
`perm24153[id_{k'+1}, id_1, id_a, id_{k'+1}, id_c]`. -/
public theorem omega24153KAC_eq_inflateIdPerm (k' a c : ℕ) :
    omega24153KAC k' a c =
      castPerm (sum_size24153KAC k' a c) (inflateIdPerm perm24153 (size24153KAC k' a c)) := by
  apply invSet_inj
  ext ⟨x, y⟩
  obtain ⟨⟨v₁, j₁⟩, hx⟩ := (valBlockEquiv perm24153 (size24153KAC k' a c)).surjective
    (finCongr (sum_size24153KAC k' a c).symm x)
  obtain ⟨⟨v₂, j₂⟩, hy⟩ := (valBlockEquiv perm24153 (size24153KAC k' a c)).surjective
    (finCongr (sum_size24153KAC k' a c).symm y)
  have hxval : x.val = (valBlockEquiv perm24153 (size24153KAC k' a c) ⟨v₁, j₁⟩).val := by
    simpa only [finCongr_apply, Fin.val_cast] using (congrArg Fin.val hx).symm
  have hyval : y.val = (valBlockEquiv perm24153 (size24153KAC k' a c) ⟨v₂, j₂⟩).val := by
    simpa only [finCongr_apply, Fin.val_cast] using (congrArg Fin.val hy).symm
  rw [mem_invSet_castPerm_kac, ← hx, ← hy, inflateIdPerm, mem_invSet_inflatePerm]
  have hnone : ¬ ∃ h : v₁ = v₂,
      (j₁.cast (by rw [h]), j₂) ∈ invSet (1 : Perm (Fin (size24153KAC k' a c (perm24153.symm v₂)))) := by
    rintro ⟨_, hmem⟩
    rw [mem_invSet_mk] at hmem
    change _ < j₂ ∧ j₂ < _ at hmem
    exact asymm hmem.1 hmem.2
  rw [or_iff_left hnone, mem_invSet_omega24153KAC, mem_invSet_perm24153_kac]
  have hj1 := lt_of_lt_of_eq j₁.isLt (size24153KAC_symm k' a c v₁)
  have hj2 := lt_of_lt_of_eq j₂.isLt (size24153KAC_symm k' a c v₂)
  rw [valBlockEquiv_24153KAC_val] at hxval hyval
  rw [hxval, hyval]
  fin_cases v₁ <;> fin_cases v₂ <;> dsimp at hj1 hj2 ⊢ <;> omega

private lemma kacStatePerm_weakLE (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) :
    kacStatePerm k' a c lam mu t ht ≤ᵂ omega24153KAC k' a c := by
  intro ⟨x, y⟩ hxy
  rw [mem_invSet_kacStatePerm] at hxy
  rw [mem_invSet_omega24153KAC]
  unfold kacInv at hxy
  rcases hxy with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

/-- Cardinality of a suffix interval `[lo + len - m, lo + len)` inside `Fin N`. -/
private lemma card_suffix_fin {N : ℕ} (lo len m : ℕ) (hle : lo + len ≤ N) (hm : m ≤ len) :
    ((Finset.univ : Finset (Fin N)).filter fun x ↦ lo + len - m ≤ x.val ∧ x.val < lo + len).card = m := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter
      fun x ↦ lo + len - m ≤ x.val ∧ x.val < lo + len).card = (Finset.univ : Finset (Fin m)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨lo + len - m + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt; omega
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.val - (lo + len - m), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact length of `kacStatePerm`:
`length = tupleWeight lam + tupleWeight mu + (mu k').val + t`. -/
private lemma length_kacStatePerm (k' a c : ℕ) (lam : MonoTuple a (k' + 1))
    (mu : MonoTuple c (k' + 1)) (t : ℕ)
    (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) :
    length (kacStatePerm k' a c lam mu t ht) =
      tupleWeight lam + tupleWeight mu + (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val + t := by
  classical
  let s := (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val
  let M2 := t - (c - s)
  let M4 := min c (s + t)
  have hs_le : s ≤ c := Nat.lt_succ_iff.mp (mu.1 ⟨k', Nat.lt_succ_self k'⟩).isLt
  have hr_le : (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val ≤ a :=
    Nat.lt_succ_iff.mp (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).isLt
  have hM2_le : M2 ≤ a := by omega
  have hM4_le : M4 ≤ c := min_le_left _ _
  have hM24 : M2 + M4 = s + t := by omega
  let u := kacStatePerm k' a c lam mu t ht
  let I20 := (invSet u).filter fun p ↦ p.1.val < a ∧ a ≤ p.2.val ∧ p.2.val < a + k' + 1
  let I21 := (invSet u).filter fun p ↦ p.1.val < a ∧ p.2.val = a + k' + 1 + c
  let I41 := (invSet u).filter fun p ↦ a + k' + 1 ≤ p.1.val ∧ p.1.val < a + k' + 1 + c ∧
    p.2.val = a + k' + 1 + c
  let I43 := (invSet u).filter fun p ↦ a + k' + 1 ≤ p.1.val ∧ p.1.val < a + k' + 1 + c ∧
    a + k' + 2 + c ≤ p.2.val
  have hunion : invSet u = I20 ∪ I21 ∪ I41 ∪ I43 := by
    ext ⟨x, y⟩
    simp only [I20, I21, I41, I43, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hmem
      have h' := (mem_invSet_kacStatePerm k' a c lam mu t ht).mp hmem
      unfold kacInv at h'
      rcases h' with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hmem, h1, h2, h3⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hmem, h1, h2⟩))
      · exact Or.inl (Or.inr ⟨hmem, h1, h2, h3⟩)
      · exact Or.inr ⟨hmem, h1, h2, h3⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint I20 I21 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [I20, I21, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (I20 ∪ I21) I41 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [I20, I21, I41, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd3 : Disjoint (I20 ∪ I21 ∪ I41) I43 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [I20, I21, I41, I43, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hc21 : I21.card = M2 := by
    have hbij : I21.card = ((Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
        fun x ↦ 0 + a - M2 ≤ x.val ∧ x.val < 0 + a).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I21, Finset.mem_filter, Finset.mem_univ, true_and, zero_add, u] at hp ⊢
        have h' := (mem_invSet_kacStatePerm k' a c lam mu t ht).mp hp.1
        unfold kacInv at h'
        rcases h' with ⟨_, _, _, _⟩ | ⟨h1, _, h3⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [I21, Finset.mem_filter] at hp₁ hp₂
        have hy₁ : y₁.val = a + k' + 1 + c := hp₁.2.2
        have hy₂ : y₂.val = a + k' + 1 + c := hp₂.2.2
        exact Prod.ext hEq (Fin.ext (hy₁.trans hy₂.symm))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add] at hx
        refine ⟨(x, ⟨a + k' + 1 + c, by omega⟩), ?_, rfl⟩
        simp only [I21, Finset.mem_filter, u]
        refine ⟨(mem_invSet_kacStatePerm k' a c lam mu t ht).mpr ?_, hx.2, trivial⟩
        unfold kacInv; exact Or.inr (Or.inl ⟨hx.2, rfl, hx.1⟩)
    rw [hbij, card_suffix_fin 0 a M2 (by omega) hM2_le]
  have hc41 : I41.card = M4 := by
    have hbij : I41.card = ((Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
        fun x ↦ (a + k' + 1) + c - M4 ≤ x.val ∧ x.val < (a + k' + 1) + c).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I41, Finset.mem_filter, Finset.mem_univ, true_and, u] at hp ⊢
        have h' := (mem_invSet_kacStatePerm k' a c lam mu t ht).mp hp.1
        unfold kacInv at h'
        rcases h' with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, h2, _, h4⟩ | ⟨_, _, _, _⟩ <;> omega
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [I41, Finset.mem_filter] at hp₁ hp₂
        have hy₁ : y₁.val = a + k' + 1 + c := hp₁.2.2.2
        have hy₂ : y₂.val = a + k' + 1 + c := hp₂.2.2.2
        exact Prod.ext hEq (Fin.ext (hy₁.trans hy₂.symm))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(x, ⟨a + k' + 1 + c, by omega⟩), ?_, rfl⟩
        simp only [I41, Finset.mem_filter, u]
        refine ⟨(mem_invSet_kacStatePerm k' a c lam mu t ht).mpr ?_, by omega, hx.2, trivial⟩
        unfold kacInv; exact Or.inr (Or.inr (Or.inl ⟨by omega, hx.2, rfl, hx.1⟩))
    rw [hbij, card_suffix_fin (a + k' + 1) c M4 (by omega) hM4_le]
  have hc20 : I20.card = tupleWeight lam := by
    have hpart : I20.card = ∑ j : Fin (k' + 1),
        (I20.filter fun p ↦ p.2.val = a + k' - j.val).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · intro h
          have hy := (Finset.mem_filter.mp h).2
          dsimp only at hy
          exact ⟨⟨a + k' - y.val, by omega⟩, h, by dsimp; omega⟩
        · rintro ⟨_, h, _⟩; exact h
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have h1lt := j₁.isLt; have h2lt := j₂.isLt
        exact hne (Fin.ext (by omega))
    rw [hpart, tupleWeight]
    apply Finset.sum_congr rfl
    intro j _
    have hjlt := j.isLt
    have hlam_le : (lam.1 j).val ≤ a := Nat.lt_succ_iff.mp (lam.1 j).isLt
    have hbij : (I20.filter fun p ↦ p.2.val = a + k' - j.val).card =
        ((Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
          fun x ↦ 0 + a - (lam.1 j).val ≤ x.val ∧ x.val < 0 + a).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I20, Finset.mem_filter, Finset.mem_univ, true_and, zero_add, u] at hp ⊢
        have h' := (mem_invSet_kacStatePerm k' a c lam mu t ht).mp hp.1.1
        unfold kacInv at h'
        rcases h' with ⟨h1, _, _, h4⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
        · have hj_eq : a + k' - y.val = j.val := by omega
          rw [hj_eq, tupAt_fin] at h4; exact ⟨h4, h1⟩
        · omega
        · omega
        · omega
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hy₁ : y₁.val = a + k' - j.val := hp₁.2
        have hy₂ : y₂.val = a + k' - j.val := hp₂.2
        exact Prod.ext hEq (Fin.ext (hy₁.trans hy₂.symm))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add] at hx
        refine ⟨(x, ⟨a + k' - j.val, by omega⟩), ?_, rfl⟩
        simp only [I20, Finset.mem_filter, u]
        refine ⟨⟨(mem_invSet_kacStatePerm k' a c lam mu t ht).mpr ?_, hx.2, by omega, by omega⟩, trivial⟩
        unfold kacInv; left
        have hj_eq : a + k' - (a + k' - j.val) = j.val := by omega
        exact ⟨hx.2, by dsimp; omega, by dsimp; omega, by dsimp; rw [hj_eq, tupAt_fin]; exact hx.1⟩
    rw [hbij, card_suffix_fin 0 a (lam.1 j).val (by omega) hlam_le]
  have hc43 : I43.card = tupleWeight mu := by
    have hpart : I43.card = ∑ j : Fin (k' + 1),
        (I43.filter fun p ↦ p.2.val = a + c + 2 * k' + 2 - j.val).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · intro h
          have hy := (Finset.mem_filter.mp h).2
          have hylt := y.isLt
          dsimp only at hy
          exact ⟨⟨a + c + 2 * k' + 2 - y.val, by omega⟩, h, by dsimp; omega⟩
        · rintro ⟨_, h, _⟩; exact h
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have h1lt := j₁.isLt; have h2lt := j₂.isLt
        exact hne (Fin.ext (by omega))
    rw [hpart, tupleWeight]
    apply Finset.sum_congr rfl
    intro j _
    have hjlt := j.isLt
    have hmu_le : (mu.1 j).val ≤ c := Nat.lt_succ_iff.mp (mu.1 j).isLt
    have hbij : (I43.filter fun p ↦ p.2.val = a + c + 2 * k' + 2 - j.val).card =
        ((Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
          fun x ↦ (a + k' + 1) + c - (mu.1 j).val ≤ x.val ∧ x.val < (a + k' + 1) + c).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [I43, Finset.mem_filter, Finset.mem_univ, true_and, u] at hp ⊢
        have h' := (mem_invSet_kacStatePerm k' a c lam mu t ht).mp hp.1.1
        unfold kacInv at h'
        rcases h' with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, h2, _, h4⟩
        · omega
        · omega
        · omega
        · have hj_eq : a + c + 2 * k' + 2 - y.val = j.val := by omega
          rw [hj_eq, tupAt_fin] at h4; exact ⟨h4, h2⟩
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hy₁ : y₁.val = a + c + 2 * k' + 2 - j.val := hp₁.2
        have hy₂ : y₂.val = a + c + 2 * k' + 2 - j.val := hp₂.2
        exact Prod.ext hEq (Fin.ext (hy₁.trans hy₂.symm))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(x, ⟨a + c + 2 * k' + 2 - j.val, by omega⟩), ?_, rfl⟩
        simp only [I43, Finset.mem_filter, u]
        refine ⟨⟨(mem_invSet_kacStatePerm k' a c lam mu t ht).mpr ?_, by omega, hx.2, by omega⟩, trivial⟩
        unfold kacInv; right; right; right
        have hj_eq : a + c + 2 * k' + 2 - (a + c + 2 * k' + 2 - j.val) = j.val := by omega
        exact ⟨by omega, hx.2, by dsimp; omega, by dsimp; rw [hj_eq, tupAt_fin]; exact hx.1⟩
    rw [hbij, card_suffix_fin (a + k' + 1) c (mu.1 j).val (by omega) hmu_le]
  change (invSet u).card = _
  rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hc20, hc21, hc41, hc43]
  omega

/-- Every `u ≤ᵂ omega24153KAC k' a c` equals `kacStatePerm k' a c lam mu t ht` for a unique
valid state `(lam, mu, t)`. -/
private lemma exists_kacStatePerm_of_weakLE {k' a c : ℕ} {u : Perm (Fin (a + c + 2 * k' + 3))}
    (hu : u ≤ᵂ omega24153KAC k' a c) :
    ∃ (lam : MonoTuple a (k' + 1)) (mu : MonoTuple c (k' + 1)) (t : ℕ)
      (ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val),
      u = kacStatePerm k' a c lam mu t ht := by
  classical
  have hord_not : ∀ x y : Fin (a + c + 2 * k' + 3), x < y →
      (x, y) ∉ invSet (omega24153KAC k' a c) → u.symm x < u.symm y := by
    intro x y hxy hnot
    have hnotu : (x, y) ∉ invSet u := fun hmem ↦ hnot (hu hmem)
    rcases lt_trichotomy (u.symm x) (u.symm y) with h | h | h
    · exact h
    · exact absurd (u.symm.injective h) (ne_of_lt hxy)
    · exact absurd (mem_invSet_mk.mpr ⟨hxy, h⟩) hnotu
  have hsuffix : ∀ (lo len : ℕ) (hle : lo + len ≤ a + c + 2 * k' + 3)
      (T : Finset (Fin (a + c + 2 * k' + 3))),
      (∀ x ∈ T, lo ≤ x.val ∧ x.val < lo + len) →
      (∀ x y : Fin (a + c + 2 * k' + 3), x ∈ T → x.val < y.val → y.val < lo + len → y ∈ T) →
      T.card ≤ len ∧
        ∀ x : Fin (a + c + 2 * k' + 3), x ∈ T ↔ lo + len - T.card ≤ x.val ∧ x.val < lo + len := by
    intro lo len hle T hT hup
    have hTc : T.card ≤ len := by
      have hsub : T ⊆ (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
          fun x ↦ lo + len - len ≤ x.val ∧ x.val < lo + len := by
        intro x hx; have := hT x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ = len := card_suffix_fin lo len len hle le_rfl
    have hsub : T ⊆ (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
        fun x ↦ lo + len - T.card ≤ x.val ∧ x.val < lo + len := by
      intro x hx
      have hxb := hT x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hxb.2⟩
      by_contra hlt
      have hsuf : ((Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
          fun y ↦ lo + len - (lo + len - x.val) ≤ y.val ∧ y.val < lo + len) ⊆ T := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        by_cases hxy : x.val < y.val
        · exact hup x y hx hxy hy.2
        · have : y = x := Fin.ext (by omega)
          rwa [this]
      have hcard := Finset.card_le_card hsuf
      rw [card_suffix_fin lo len (lo + len - x.val) hle (by omega)] at hcard
      omega
    have heq : T = (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
        fun x ↦ lo + len - T.card ≤ x.val ∧ x.val < lo + len :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_suffix_fin lo len T.card hle hTc])
    refine ⟨hTc, fun x ↦ ?_⟩
    conv_lhs => rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hchainB2 : ∀ x y : Fin (a + c + 2 * k' + 3), x.val < y.val → y.val < a → u.symm x < u.symm y := by
    intro x y hxy hy
    exact hord_not x y (Fin.lt_def.mpr hxy) (by
      rw [mem_invSet_omega24153KAC]
      rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega)
  have hchainB4 : ∀ x y : Fin (a + c + 2 * k' + 3), a + k' + 1 ≤ x.val → x.val < y.val →
      y.val < a + k' + 1 + c → u.symm x < u.symm y := by
    intro x y hx hxy hy
    exact hord_not x y (Fin.lt_def.mpr hxy) (by
      rw [mem_invSet_omega24153KAC]
      rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega)
  let S20 : Fin (k' + 1) → Finset (Fin (a + c + 2 * k' + 3)) := fun j ↦
    (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
      fun x ↦ x.val < a ∧ (x, ⟨a + k' - j.val, by have := j.isLt; omega⟩) ∈ invSet u
  have hS20 : ∀ j : Fin (k' + 1),
      (S20 j).card ≤ a ∧ ∀ x, x ∈ S20 j ↔ a - (S20 j).card ≤ x.val ∧ x.val < a := by
    intro j
    have h := hsuffix 0 a (by omega) (S20 j)
      (fun x hx ↦ by simp only [S20, Finset.mem_filter] at hx; omega)
      (fun x y hx hxy hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hx1, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by have := j.isLt; dsimp; omega),
          lt_trans hinv.2 (hchainB2 x y hxy (by omega))⟩)
    simpa only [zero_add] using h
  let lam : MonoTuple a (k' + 1) :=
    ⟨fun j ↦ ⟨(S20 j).card, Nat.lt_succ_of_le (hS20 j).1⟩,
     fun j₁ j₂ hj ↦ by
       show (S20 j₁).card ≤ (S20 j₂).card
       apply Finset.card_le_card
       intro x hx
       simp only [S20, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
       refine ⟨hx.1, ?_⟩
       by_cases heq : j₁ = j₂
       · subst heq; exact hx.2
       · have hlt : (⟨a + k' - j₂.val, by have := j₂.isLt; omega⟩ : Fin (a + c + 2 * k' + 3)) <
             ⟨a + k' - j₁.val, by have := j₁.isLt; omega⟩ := by
           have : j₁.val < j₂.val := lt_of_le_of_ne hj (fun h ↦ heq (Fin.ext h))
           exact Fin.lt_def.mpr (by have := j₁.isLt; have := j₂.isLt; dsimp; omega)
         have hord : u.symm ⟨a + k' - j₂.val, by have := j₂.isLt; omega⟩ <
             u.symm ⟨a + k' - j₁.val, by have := j₁.isLt; omega⟩ :=
           hord_not _ _ hlt (by
             rw [mem_invSet_omega24153KAC]
             have := j₁.isLt; have := j₂.isLt
             rintro (⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩) <;> dsimp only at * <;> omega)
         exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by have := j₂.isLt; dsimp; omega),
           lt_trans hord (mem_invSet_mk.mp hx.2).2⟩⟩
  let S43 : Fin (k' + 1) → Finset (Fin (a + c + 2 * k' + 3)) := fun j ↦
    (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
      fun x ↦ a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧
        (x, ⟨a + c + 2 * k' + 2 - j.val, by have := j.isLt; omega⟩) ∈ invSet u
  have hS43 : ∀ j : Fin (k' + 1),
      (S43 j).card ≤ c ∧
        ∀ x, x ∈ S43 j ↔ a + k' + 1 + c - (S43 j).card ≤ x.val ∧ x.val < a + k' + 1 + c := by
    intro j
    exact hsuffix (a + k' + 1) c (by omega) (S43 j)
      (fun x hx ↦ by simp only [S43, Finset.mem_filter] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)
      (fun x y hx hxy hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hx1, _, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hy, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by have := j.isLt; dsimp; omega),
          lt_trans hinv.2 (hchainB4 x y hx1 hxy hy)⟩)
  let mu : MonoTuple c (k' + 1) :=
    ⟨fun j ↦ ⟨(S43 j).card, Nat.lt_succ_of_le (hS43 j).1⟩,
     fun j₁ j₂ hj ↦ by
       show (S43 j₁).card ≤ (S43 j₂).card
       apply Finset.card_le_card
       intro x hx
       simp only [S43, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
       refine ⟨hx.1, hx.2.1, ?_⟩
       by_cases heq : j₁ = j₂
       · subst heq; exact hx.2.2
       · have hlt : (⟨a + c + 2 * k' + 2 - j₂.val, by have := j₂.isLt; omega⟩ : Fin (a + c + 2 * k' + 3)) <
             ⟨a + c + 2 * k' + 2 - j₁.val, by have := j₁.isLt; omega⟩ := by
           have : j₁.val < j₂.val := lt_of_le_of_ne hj (fun h ↦ heq (Fin.ext h))
           exact Fin.lt_def.mpr (by have := j₁.isLt; have := j₂.isLt; dsimp; omega)
         have hord : u.symm ⟨a + c + 2 * k' + 2 - j₂.val, by have := j₂.isLt; omega⟩ <
             u.symm ⟨a + c + 2 * k' + 2 - j₁.val, by have := j₁.isLt; omega⟩ :=
           hord_not _ _ hlt (by
             rw [mem_invSet_omega24153KAC]
             have := j₁.isLt; have := j₂.isLt
             rintro (⟨_, _, h3⟩ | ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩) <;> dsimp only at * <;> omega)
         exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by have := j₂.isLt; dsimp; omega),
           lt_trans hord (mem_invSet_mk.mp hx.2.2).2⟩⟩
  let vstar : Fin (a + c + 2 * k' + 3) := ⟨a + k' + 1 + c, by omega⟩
  let S21 := (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
    fun x ↦ x.val < a ∧ (x, vstar) ∈ invSet u
  let S41 := (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
    fun x ↦ a + k' + 1 ≤ x.val ∧ x.val < a + k' + 1 + c ∧ (x, vstar) ∈ invSet u
  have hS21 : S21.card ≤ a ∧ ∀ x, x ∈ S21 ↔ a - S21.card ≤ x.val ∧ x.val < a := by
    have h := hsuffix 0 a (by omega) S21
      (fun x hx ↦ by simp only [S21, Finset.mem_filter] at hx; omega)
      (fun x y hx hxy hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hx1, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by dsimp [vstar]; omega),
          lt_trans hinv.2 (hchainB2 x y hxy (by omega))⟩)
    simpa only [zero_add] using h
  have hS41 : S41.card ≤ c ∧ ∀ x, x ∈ S41 ↔ a + k' + 1 + c - S41.card ≤ x.val ∧ x.val < a + k' + 1 + c :=
    hsuffix (a + k' + 1) c (by omega) S41
      (fun x hx ↦ by simp only [S41, Finset.mem_filter] at hx; exact ⟨hx.2.1, hx.2.2.1⟩)
      (fun x y hx hxy hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hx1, _, hinv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hy, ?_⟩
        rw [mem_invSet_mk] at hinv ⊢
        exact ⟨Fin.lt_def.mpr (by dsimp [vstar]; omega),
          lt_trans hinv.2 (hchainB4 x y hx1 hxy hy)⟩)
  have hS21_le_r : S21.card ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val := by
    show S21.card ≤ (S20 ⟨0, Nat.zero_lt_succ k'⟩).card
    apply Finset.card_le_card
    intro x hx
    simp only [S21, S20, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hord : u.symm ⟨a + k' - 0, by omega⟩ < u.symm vstar :=
      hord_not _ _ (Fin.lt_def.mpr (by dsimp [vstar]; omega)) (by
        rw [mem_invSet_omega24153KAC]
        rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> dsimp only [vstar] at * <;> omega)
    exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega),
      lt_trans hord (mem_invSet_mk.mp hx.2).2⟩
  have hs_le_S41 : (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val ≤ S41.card := by
    show (S43 ⟨k', Nat.lt_succ_self k'⟩).card ≤ S41.card
    apply Finset.card_le_card
    intro x hx
    simp only [S43, S41, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩
    have hord : u.symm vstar < u.symm ⟨a + c + 2 * k' + 2 - k', by omega⟩ :=
      hord_not _ _ (Fin.lt_def.mpr (by dsimp [vstar]; omega)) (by
        rw [mem_invSet_omega24153KAC]
        rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> dsimp only [vstar] at * <;> omega)
    exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp [vstar]; omega),
      lt_trans hord (mem_invSet_mk.mp hx.2.2).2⟩
  have hS21_imp_S41 : 0 < S21.card → S41.card = c := by
    intro hpos
    rcases Finset.card_pos.mp hpos with ⟨x0, hx0⟩
    simp only [S21, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have hall : S41 = (Finset.univ : Finset (Fin (a + c + 2 * k' + 3))).filter
        fun y ↦ a + k' + 1 + c - c ≤ y.val ∧ y.val < a + k' + 1 + c := by
      ext y
      simp only [S41, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy1, hy2, _⟩; omega
      · rintro ⟨hy1, hy2⟩
        refine ⟨by omega, hy2, ?_⟩
        have hord : u.symm x0 < u.symm y :=
          hord_not x0 y (Fin.lt_def.mpr (by omega)) (by
            rw [mem_invSet_omega24153KAC]
            rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega)
        exact mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp [vstar]; omega),
          lt_trans (mem_invSet_mk.mp hx0.2).2 hord⟩
    rw [hall, card_suffix_fin (a + k' + 1) c c (by omega) le_rfl]
  let t := S21.card + S41.card - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val
  have ht : t ≤ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val := by
    have := hS41.1; omega
  have hM2_eq : t - (c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val) = S21.card := by
    have := hS41.1
    by_cases h0 : S21.card = 0
    · omega
    · have := hS21_imp_S41 (by omega); omega
  have hM4_eq : min c ((mu.1 ⟨k', Nat.lt_succ_self k'⟩).val + t) = S41.card := by
    have := hS41.1
    by_cases h0 : S21.card = 0
    · omega
    · have := hS21_imp_S41 (by omega); omega
  refine ⟨lam, mu, t, ht, invSet_inj ?_⟩
  ext ⟨x, y⟩
  have hylt := y.isLt
  rw [mem_invSet_kacStatePerm]
  unfold kacInv
  simp only [hM2_eq, hM4_eq]
  constructor
  · intro hxy
    have hω := (mem_invSet_omega24153KAC k' a c).mp (hu hxy)
    rcases hω with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      let j : Fin (k' + 1) := ⟨a + k' - y.val, by omega⟩
      have hy_eq : y = ⟨a + k' - j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hmem : x ∈ S20 j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hy_eq ▸ hxy⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [tupAt_lt lam (by omega : a + k' - y.val < k' + 1)]
      exact ((hS20 j).2 x).mp hmem |>.1
    · right; left
      have hy_eq : y = vstar := Fin.ext h2
      have hmem : x ∈ S21 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hy_eq ▸ hxy⟩
      exact ⟨h1, h2, (hS21.2 x).mp hmem |>.1⟩
    · right; right; left
      have hy_eq : y = vstar := Fin.ext h3
      have hmem : x ∈ S41 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hy_eq ▸ hxy⟩
      exact ⟨h1, h2, h3, (hS41.2 x).mp hmem |>.1⟩
    · right; right; right
      let j : Fin (k' + 1) := ⟨a + c + 2 * k' + 2 - y.val, by omega⟩
      have hy_eq : y = ⟨a + c + 2 * k' + 2 - j.val, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hmem : x ∈ S43 j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hy_eq ▸ hxy⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [tupAt_lt mu (by omega : a + c + 2 * k' + 2 - y.val < k' + 1)]
      exact ((hS43 j).2 x).mp hmem |>.1
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · let j : Fin (k' + 1) := ⟨a + k' - y.val, by omega⟩
      rw [tupAt_lt lam (by omega : a + k' - y.val < k' + 1)] at h4
      have hmem : x ∈ S20 j := ((hS20 j).2 x).mpr ⟨h4, h1⟩
      have hinv := (Finset.mem_filter.mp hmem).2.2
      have hy_eq : (⟨a + k' - j.val, by have := j.isLt; omega⟩ : Fin (a + c + 2 * k' + 3)) = y :=
        Fin.ext (by dsimp [j]; omega)
      rwa [hy_eq] at hinv
    · have hmem : x ∈ S21 := (hS21.2 x).mpr ⟨h3, h1⟩
      have hinv := (Finset.mem_filter.mp hmem).2.2
      have hy_eq : vstar = y := Fin.ext h2.symm
      rwa [hy_eq] at hinv
    · have hmem : x ∈ S41 := (hS41.2 x).mpr ⟨h4, h2⟩
      have hinv := (Finset.mem_filter.mp hmem).2.2.2
      have hy_eq : vstar = y := Fin.ext h3.symm
      rwa [hy_eq] at hinv
    · let j : Fin (k' + 1) := ⟨a + c + 2 * k' + 2 - y.val, by omega⟩
      rw [tupAt_lt mu (by omega : a + c + 2 * k' + 2 - y.val < k' + 1)] at h4
      have hmem : x ∈ S43 j := ((hS43 j).2 x).mpr ⟨h4, h2⟩
      have hinv := (Finset.mem_filter.mp hmem).2.2.2
      have hy_eq : (⟨a + c + 2 * k' + 2 - j.val, by have := j.isLt; omega⟩ : Fin (a + c + 2 * k' + 3)) = y :=
        Fin.ext (by dsimp [j]; omega)
      rwa [hy_eq] at hinv

/-- Parameter injectivity of `kacStatePerm`. -/
private lemma kacStatePerm_inj {k' a c : ℕ}
    {lam₁ lam₂ : MonoTuple a (k' + 1)} {mu₁ mu₂ : MonoTuple c (k' + 1)} {t₁ t₂ : ℕ}
    {ht₁ : t₁ ≤ (lam₁.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu₁.1 ⟨k', Nat.lt_succ_self k'⟩).val}
    {ht₂ : t₂ ≤ (lam₂.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (mu₂.1 ⟨k', Nat.lt_succ_self k'⟩).val}
    (h : kacStatePerm k' a c lam₁ mu₁ t₁ ht₁ = kacStatePerm k' a c lam₂ mu₂ t₂ ht₂) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ ∧ t₁ = t₂ := by
  have hinv : invSet (kacStatePerm k' a c lam₁ mu₁ t₁ ht₁) =
      invSet (kacStatePerm k' a c lam₂ mu₂ t₂ ht₂) := by rw [h]
  have hlam : lam₁ = lam₂ := by
    apply Subtype.ext; funext j
    have hjlt := j.isLt
    have h1lt := (lam₁.1 j).isLt; have h2lt := (lam₂.1 j).isLt
    by_contra hne
    have hval : (lam₁.1 j).val ≠ (lam₂.1 j).val := fun hv ↦ hne (Fin.ext hv)
    let y : Fin (a + c + 2 * k' + 3) := ⟨a + k' - j.val, by omega⟩
    have hj_eq : a + k' - y.val = j.val := by dsimp [y]; omega
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · let x : Fin (a + c + 2 * k' + 3) := ⟨a - (lam₂.1 j).val, by omega⟩
      have h2 : (x, y) ∈ invSet (kacStatePerm k' a c lam₂ mu₂ t₂ ht₂) := by
        rw [mem_invSet_kacStatePerm]; unfold kacInv; left
        refine ⟨by dsimp [x]; omega, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
        rw [hj_eq, tupAt_fin]
      rw [← hinv, mem_invSet_kacStatePerm] at h2
      unfold kacInv at h2
      rcases h2 with ⟨_, _, _, h4⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · rw [hj_eq, tupAt_fin] at h4; dsimp only [x] at h4; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
    · let x : Fin (a + c + 2 * k' + 3) := ⟨a - (lam₁.1 j).val, by omega⟩
      have h1 : (x, y) ∈ invSet (kacStatePerm k' a c lam₁ mu₁ t₁ ht₁) := by
        rw [mem_invSet_kacStatePerm]; unfold kacInv; left
        refine ⟨by dsimp [x]; omega, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
        rw [hj_eq, tupAt_fin]
      rw [hinv, mem_invSet_kacStatePerm] at h1
      unfold kacInv at h1
      rcases h1 with ⟨_, _, _, h4⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩
      · rw [hj_eq, tupAt_fin] at h4; dsimp only [x] at h4; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
  have hmu : mu₁ = mu₂ := by
    apply Subtype.ext; funext j
    have hjlt := j.isLt
    have h1lt := (mu₁.1 j).isLt; have h2lt := (mu₂.1 j).isLt
    by_contra hne
    have hval : (mu₁.1 j).val ≠ (mu₂.1 j).val := fun hv ↦ hne (Fin.ext hv)
    let y : Fin (a + c + 2 * k' + 3) := ⟨a + c + 2 * k' + 2 - j.val, by omega⟩
    have hj_eq : a + c + 2 * k' + 2 - y.val = j.val := by dsimp [y]; omega
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · let x : Fin (a + c + 2 * k' + 3) := ⟨a + k' + 1 + c - (mu₂.1 j).val, by omega⟩
      have h2 : (x, y) ∈ invSet (kacStatePerm k' a c lam₂ mu₂ t₂ ht₂) := by
        rw [mem_invSet_kacStatePerm]; unfold kacInv; right; right; right
        refine ⟨by dsimp [x]; omega, by dsimp [x]; omega, by dsimp [y]; omega, ?_⟩
        rw [hj_eq, tupAt_fin]
      rw [← hinv, mem_invSet_kacStatePerm] at h2
      unfold kacInv at h2
      rcases h2 with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, h4⟩
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · rw [hj_eq, tupAt_fin] at h4; dsimp only [x] at h4; omega
    · let x : Fin (a + c + 2 * k' + 3) := ⟨a + k' + 1 + c - (mu₁.1 j).val, by omega⟩
      have h1 : (x, y) ∈ invSet (kacStatePerm k' a c lam₁ mu₁ t₁ ht₁) := by
        rw [mem_invSet_kacStatePerm]; unfold kacInv; right; right; right
        refine ⟨by dsimp [x]; omega, by dsimp [x]; omega, by dsimp [y]; omega, ?_⟩
        rw [hj_eq, tupAt_fin]
      rw [hinv, mem_invSet_kacStatePerm] at h1
      unfold kacInv at h1
      rcases h1 with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, h4⟩
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · dsimp only [x, y] at *; omega
      · rw [hj_eq, tupAt_fin] at h4; dsimp only [x] at h4; omega
  have ht : t₁ = t₂ := by
    have hlen : length (kacStatePerm k' a c lam₁ mu₁ t₁ ht₁) =
        length (kacStatePerm k' a c lam₂ mu₂ t₂ ht₂) := by rw [h]
    rw [length_kacStatePerm, length_kacStatePerm, hlam, hmu] at hlen
    omega
  exact ⟨hlam, hmu, ht⟩

/-- **Three-Parameter Master Theorem for `24153` Inflations**:
$$[k' + 2]_q \cdot F(\Lambda_{\omega(k', a, c)}, q) =
  \mathrm{qBinom}(a, k' + 1) \cdot \mathrm{qBinom}(c, k' + 1) \cdot [a + c + k' + 2]_q.$$ -/
public theorem rankGenLower_omega24153KAC (k' a c : ℕ) :
    qInt (k' + 2) * rankGenLower (omega24153KAC k' a c) =
      qBinom a (k' + 1) * qBinom c (k' + 1) * qInt (a + c + k' + 2) := by
  classical
  let State := Σ p : MonoTuple a (k' + 1) × MonoTuple c (k' + 1),
    Fin ((p.1.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1)
  have hsum : rankGenLower (omega24153KAC k' a c) =
      ∑ st : State,
        (Polynomial.X : Polynomial ℤ) ^
          (tupleWeight st.1.1 + tupleWeight st.1.2 +
            (st.1.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + st.2.val) := by
    rw [rankGenLower]
    symm
    refine Finset.sum_bij
      (fun st _ ↦ kacStatePerm k' a c st.1.1 st.1.2 st.2.val (Nat.lt_succ_iff.mp st.2.isLt))
      ?_ ?_ ?_ ?_
    · intro st _
      exact mem_lowerInterval.mpr (kacStatePerm_weakLE ..)
    · intro st₁ _ st₂ _ hEq
      rcases kacStatePerm_inj hEq with ⟨h1, h2, h3⟩
      rcases st₁ with ⟨⟨l₁, m₁⟩, t₁⟩
      rcases st₂ with ⟨⟨l₂, m₂⟩, t₂⟩
      dsimp only at h1 h2 h3
      subst h1; subst h2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext h3))
    · intro u hu
      rcases exists_kacStatePerm_of_weakLE (mem_lowerInterval.mp hu) with ⟨lam, mu, t, ht, rfl⟩
      exact ⟨⟨(lam, mu), ⟨t, Nat.lt_succ_of_le ht⟩⟩, Finset.mem_univ _, rfl⟩
    · intro st _
      rw [length_kacStatePerm]
  have hcollapse :
      (∑ st : State,
        (Polynomial.X : Polynomial ℤ) ^
          (tupleWeight st.1.1 + tupleWeight st.1.2 +
            (st.1.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + st.2.val)) =
      ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (c + 1),
        Polynomial.X ^ ((k' + 1) * r) * qBinom (a - r) k' *
        (Polynomial.X ^ (2 * s) * qBinom s k') * qInt (r + c - s + 1) := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ p : MonoTuple a (k' + 1) × MonoTuple c (k' + 1),
        (∑ t : Fin ((p.1.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1),
          (Polynomial.X : Polynomial ℤ) ^
            (tupleWeight p.1 + tupleWeight p.2 + (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + t.val)) =
        (Polynomial.X : Polynomial ℤ) ^ tupleWeight p.1 *
          ((Polynomial.X : Polynomial ℤ) ^ (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val *
            (Polynomial.X : Polynomial ℤ) ^ tupleWeight p.2) *
          qInt ((p.1.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c - (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1) := by
      intro p
      rw [qInt, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range
          (fun i ↦ (Polynomial.X : Polynomial ℤ) ^
            (tupleWeight p.1 + tupleWeight p.2 + (p.2.1 ⟨k', Nat.lt_succ_self k'⟩).val + i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
    simp_rw [hinner, Fintype.sum_prod_type]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (a + 1))
      (g := fun lam : MonoTuple a (k' + 1) ↦ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val)
      (fun lam _ ↦ Finset.mem_range.mpr (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).isLt)]
    apply Finset.sum_congr rfl
    intro r hr
    have hr_le : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hswap :
        (∑ lam ∈ (Finset.univ : Finset (MonoTuple a (k' + 1))).filter
            (fun lam ↦ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val = r),
          ∑ mu : MonoTuple c (k' + 1),
            (Polynomial.X : Polynomial ℤ) ^ tupleWeight lam *
              ((Polynomial.X : Polynomial ℤ) ^ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val *
                (Polynomial.X : Polynomial ℤ) ^ tupleWeight mu) *
              qInt ((lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val + c -
                (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1)) =
        (∑ lam ∈ (Finset.univ : Finset (MonoTuple a (k' + 1))).filter
            (fun lam ↦ (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val = r),
          (Polynomial.X : Polynomial ℤ) ^ tupleWeight lam) *
        (∑ mu : MonoTuple c (k' + 1),
          ((Polynomial.X : Polynomial ℤ) ^ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val *
            (Polynomial.X : Polynomial ℤ) ^ tupleWeight mu) *
            qInt (r + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro lam hlam
      have hr_eq : (lam.1 ⟨0, Nat.zero_lt_succ k'⟩).val = r := (Finset.mem_filter.mp hlam).2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mu _
      rw [hr_eq, mul_assoc]
    rw [hswap, sum_monoTuple_min_eq k' a r hr_le]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (c + 1))
      (g := fun mu : MonoTuple c (k' + 1) ↦ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val)
      (fun mu _ ↦ Finset.mem_range.mpr (mu.1 ⟨k', Nat.lt_succ_self k'⟩).isLt)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hs_le : s ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hmu_sum :
        (∑ mu ∈ (Finset.univ : Finset (MonoTuple c (k' + 1))).filter
            (fun mu ↦ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val = s),
          ((Polynomial.X : Polynomial ℤ) ^ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val *
            (Polynomial.X : Polynomial ℤ) ^ tupleWeight mu) *
            qInt (r + c - (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val + 1)) =
        (Polynomial.X ^ s *
          ∑ mu ∈ (Finset.univ : Finset (MonoTuple c (k' + 1))).filter
            (fun mu ↦ (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val = s),
          (Polynomial.X : Polynomial ℤ) ^ tupleWeight mu) * qInt (r + c - s + 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro mu hmu
      have hs_eq : (mu.1 ⟨k', Nat.lt_succ_self k'⟩).val = s := (Finset.mem_filter.mp hmu).2
      rw [hs_eq]
    rw [hmu_sum, sum_monoTuple_max_eq k' c s hs_le]
    have hpow2s : (Polynomial.X : Polynomial ℤ) ^ s * (Polynomial.X ^ s * qBinom s k') =
        Polynomial.X ^ (2 * s) * qBinom s k' := by
      rw [← mul_assoc, ← pow_add, two_mul]
    rw [hpow2s, ← mul_assoc]
  rw [hsum, hcollapse, master_qBinom_identity]

/-- **Every `omega24153KAC k' a c` lies in 26(c) (and hence in 26(a))**! -/
public theorem isCyclotomicProduct_omega24153KAC (k' a c : ℕ) :
    IsCyclotomicProduct (rankGenLower (omega24153KAC k' a c)) := by
  have hdvd : rankGenLower (omega24153KAC k' a c) ∣
      qBinom a (k' + 1) * qBinom c (k' + 1) * qInt (a + c + k' + 2) := by
    refine ⟨qInt (k' + 2), ?_⟩
    rw [mul_comm (rankGenLower _), rankGenLower_omega24153KAC]
  have hcyc : IsCyclotomicProduct (qBinom a (k' + 1) * qBinom c (k' + 1) * qInt (a + c + k' + 2)) :=
    isCyclotomicProduct_mul
      (isCyclotomicProduct_mul (isCyclotomicProduct_qBinom a (k' + 1))
        (isCyclotomicProduct_qBinom c (k' + 1)))
      (isCyclotomicProduct_qInt (by omega))
  exact isCyclotomicProduct_of_dvd_of_monic (monic_rankGenLower _) hdvd hcyc

/-- Every `omega24153KAC k' a c` is rank-symmetric (`26(a)`). -/
public theorem isRankSymmetric_omega24153KAC (k' a c : ℕ) :
    IsRankSymmetric (omega24153KAC k' a c) :=
  isRankSymmetric_of_isCyclotomicProduct (isCyclotomicProduct_omega24153KAC k' a c)

/-! ## Section 5: Cyclotomic multiplicity & sharp separation 26(b) ⊊ 26(c) for ALL `n ≥ 7` -/

/-- Two monic irreducible cyclotomic polynomials `Φ_d` and `Φ_e` satisfy `Φ_d ∣ Φ_e ↔ d = e`. -/
public lemma cyclotomic_dvd_cyclotomic_iff {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    Polynomial.cyclotomic d ℤ ∣ Polynomial.cyclotomic e ℤ ↔ d = e := by
  constructor
  · intro hdvd
    rcases hdvd with ⟨r, hr⟩
    have hirr_d : Irreducible (Polynomial.cyclotomic d ℤ) :=
      Polynomial.cyclotomic.irreducible (by omega)
    have hirr_e : Irreducible (Polynomial.cyclotomic e ℤ) :=
      Polynomial.cyclotomic.irreducible (by omega)
    have hr_unit : IsUnit r := (hirr_e.isUnit_or_isUnit hr).resolve_left hirr_d.not_isUnit
    have hdeg : r.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hr_unit
    have hrmonic : r.Monic := by
      have hm_e := Polynomial.cyclotomic.monic e ℤ
      have hm_d := Polynomial.cyclotomic.monic d ℤ
      rw [hr, Polynomial.Monic, Polynomial.leadingCoeff_mul, hm_d.leadingCoeff, one_mul] at hm_e
      exact hm_e
    have hr1 : r = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      have hlc : r.coeff 0 = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hrmonic
      rw [hlc, map_one]
    rw [hr1, mul_one] at hr
    exact Polynomial.cyclotomic_injective hr.symm
  · rintro rfl; exact dvd_rfl

/-- For `d ≥ 2` and `j ≥ 1`, `Φ_d ∣ [j]_q ↔ d ∣ j`. -/
public lemma cyclotomic_dvd_qInt_iff {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    Polynomial.cyclotomic d ℤ ∣ qInt j ↔ d ∣ j := by
  constructor
  · intro hdvd
    rw [qInt, ← Polynomial.prod_cyclotomic_eq_geom_sum (by omega : 0 < j) ℤ] at hdvd
    have hprime : Prime (Polynomial.cyclotomic d ℤ) :=
      (Polynomial.cyclotomic.irreducible (by omega : 0 < d)).prime
    rcases (hprime.dvd_finsetProd_iff _).mp hdvd with ⟨e, he_mem, he_dvd⟩
    have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_erase.mp he_mem).2
    have hde : d = e := (cyclotomic_dvd_cyclotomic_iff (by omega) he_pos).mp he_dvd
    subst hde
    exact (Nat.mem_divisors.mp (Finset.mem_erase.mp he_mem).2).1
  · intro hdj
    rw [qInt]
    exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hdj (by omega)

/-- For `d ≥ 2` and `j ≥ 1`, `Φ_d ^ 2` NEVER divides `[j]_q` (`[j]_q` is squarefree). -/
public lemma not_cyclotomic_sq_dvd_qInt {d j : ℕ} (hd : 2 ≤ d) (hj : 1 ≤ j) :
    ¬ (Polynomial.cyclotomic d ℤ ^ 2 ∣ qInt j) := by
  intro hdvd
  have h1 : Polynomial.cyclotomic d ℤ ∣ qInt j := dvd_trans ⟨Polynomial.cyclotomic d ℤ, by ring⟩ hdvd
  have hdj : d ∣ j := (cyclotomic_dvd_qInt_iff hd hj).mp h1
  have hmem : d ∈ j.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdj, by omega⟩⟩
  rw [qInt, ← Polynomial.prod_cyclotomic_eq_geom_sum (by omega : 0 < j) ℤ,
    ← Finset.mul_prod_erase _ _ hmem, sq] at hdvd
  have hcancel : Polynomial.cyclotomic d ℤ ∣
      ∏ e ∈ (j.divisors.erase 1).erase d, Polynomial.cyclotomic e ℤ :=
    (mul_dvd_mul_iff_left (Polynomial.cyclotomic_ne_zero d ℤ)).mp hdvd
  have hprime : Prime (Polynomial.cyclotomic d ℤ) :=
    (Polynomial.cyclotomic.irreducible (by omega : 0 < d)).prime
  rcases (hprime.dvd_finsetProd_iff _).mp hcancel with ⟨e, he_mem, he_dvd⟩
  have hne : e ≠ d := (Finset.mem_erase.mp he_mem).1
  have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_erase.mp he_mem).2).2
  exact hne ((cyclotomic_dvd_cyclotomic_iff (by omega) he_pos).mp he_dvd).symm

/-- For `m ≥ 2` and `n ≤ 2 * m + 4`, `Φ_{m+1}^3 ∤ [2]_q * [n]!_q`. -/
private lemma not_cyclotomic_cube_dvd_two_mul_qFact {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 2 * m + 4) :
    ¬ (Polynomial.cyclotomic (m + 1) ℤ ^ 3 ∣ qInt 2 * qFact n) := by
  intro hdvd
  let Φ := Polynomial.cyclotomic (m + 1) ℤ
  have hd2 : 2 ≤ m + 1 := by omega
  have hprime : Prime Φ := (Polynomial.cyclotomic.irreducible (by omega : 0 < m + 1)).prime
  have hcancel_pow : ∀ k : ℕ, ∀ A B : Polynomial ℤ, ¬ (Φ ∣ A) → Φ ^ k ∣ A * B → Φ ^ k ∣ B := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k' ih =>
      intro A B hA hAB
      rw [pow_succ'] at hAB ⊢
      have h1 : Φ ∣ A * B := dvd_trans ⟨Φ ^ k', rfl⟩ hAB
      have hB : Φ ∣ B := (hprime.dvd_or_dvd h1).resolve_left hA
      rcases hB with ⟨B', rfl⟩
      have hcancel : Φ ^ k' ∣ A * B' := by
        apply (mul_dvd_mul_iff_left (Polynomial.cyclotomic_ne_zero (m + 1) ℤ)).mp
        simpa [mul_left_comm] using hAB
      exact mul_dvd_mul_left Φ (ih A B' hA hcancel)
  have hnot2 : ¬ (Φ ∣ qInt 2) := by
    rw [cyclotomic_dvd_qInt_iff hd2 (by omega)]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hdvd_fact : Φ ^ 3 ∣ qFact n := hcancel_pow 3 (qInt 2) (qFact n) hnot2 hdvd
  have hfact_prod : ∀ N : ℕ, qFact N = ∏ j ∈ Finset.Icc 1 N, qInt j := by
    intro N
    induction N with
    | zero => simp [qFact]
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : r + 1 ∉ Finset.Icc 1 r := by simp
      rw [hIcc, Finset.prod_insert hnotmem, ← ih, qFact, mul_comm]
  rw [hfact_prod n] at hdvd_fact
  let S := (Finset.Icc 1 n).filter fun j ↦ (m + 1) ∣ j
  let T := (Finset.Icc 1 n).filter fun j ↦ ¬ ((m + 1) ∣ j)
  have hprod_split : (∏ j ∈ Finset.Icc 1 n, qInt j) =
      (∏ j ∈ T, qInt j) * (∏ j ∈ S, qInt j) := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) (fun j ↦ (m + 1) ∣ j) qInt).symm
  rw [hprod_split] at hdvd_fact
  have hnotT : ¬ (Φ ∣ ∏ j ∈ T, qInt j) := by
    intro h
    rcases (hprime.dvd_finsetProd_iff _).mp h with ⟨j, hj, hj_dvd⟩
    have hj_mem := Finset.mem_filter.mp hj
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj_mem.1).1
    exact hj_mem.2 ((cyclotomic_dvd_qInt_iff hd2 hj_pos).mp hj_dvd)
  have hdvd_S : Φ ^ 3 ∣ ∏ j ∈ S, qInt j := hcancel_pow 3 _ _ hnotT hdvd_fact
  have hS_sub : S ⊆ {m + 1, 2 * m + 2} := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_icc, ⟨q, hq⟩⟩
    rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hjn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hq_cases : q = 1 ∨ q = 2 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · omega
      · have : q ≤ 2 := by nlinarith
        omega
    rcases hq_cases with rfl | rfl <;> omega
  have hdvd_pair : Φ ^ 3 ∣ qInt (m + 1) * qInt (2 * m + 2) := by
    have hne_pair : m + 1 ≠ 2 * m + 2 := by omega
    have hsub_dvd : (∏ j ∈ S, qInt j) ∣ ∏ j ∈ ({m + 1, 2 * m + 2} : Finset ℕ), qInt j :=
      Finset.prod_dvd_prod_of_subset S {m + 1, 2 * m + 2} qInt hS_sub
    rw [Finset.prod_pair hne_pair] at hsub_dvd
    exact dvd_trans hdvd_S hsub_dvd
  rcases (cyclotomic_dvd_qInt_iff hd2 (by omega : 1 ≤ m + 1)).mpr dvd_rfl with ⟨R1, hR1⟩
  rcases (cyclotomic_dvd_qInt_iff hd2 (by omega : 1 ≤ 2 * m + 2)).mpr ⟨2, by omega⟩ with ⟨R2, hR2⟩
  have hnotR1 : ¬ (Φ ∣ R1) := by
    intro h; exact not_cyclotomic_sq_dvd_qInt hd2 (by omega : 1 ≤ m + 1) (by
      rw [hR1, sq]; exact mul_dvd_mul_left Φ h)
  have hnotR2 : ¬ (Φ ∣ R2) := by
    intro h; exact not_cyclotomic_sq_dvd_qInt hd2 (by omega : 1 ≤ 2 * m + 2) (by
      rw [hR2, sq]; exact mul_dvd_mul_left Φ h)
  rw [hR1, hR2] at hdvd_pair
  have hΦ2_ne : Φ ^ 2 ≠ 0 := pow_ne_zero 2 (Polynomial.cyclotomic_ne_zero (m + 1) ℤ)
  have hdvd_R12 : Φ ∣ R1 * R2 := by
    apply (mul_dvd_mul_iff_left hΦ2_ne).mp
    have heq1 : Φ ^ 2 * Φ = Φ ^ 3 := by ring
    have heq2 : Φ ^ 2 * (R1 * R2) = Φ * R1 * (Φ * R2) := by ring
    rw [heq1, heq2]; exact hdvd_pair
  rcases hprime.dvd_or_dvd hdvd_R12 with h | h
  · exact hnotR1 h
  · exact hnotR2 h

private lemma cyclotomic_cube_dvd_two_mul_omega24153KAC_diag {m : ℕ} (hm : 2 ≤ m) :
    Polynomial.cyclotomic (m + 1) ℤ ^ 3 ∣ qInt 2 * rankGenLower (omega24153KAC 0 m m) := by
  have hfact := rankGenLower_omega24153KAC 0 m m
  rw [qBinom_one_right] at hfact
  rw [show (0 : ℕ) + 2 = 2 from rfl] at hfact
  rw [hfact]
  have h1 : Polynomial.cyclotomic (m + 1) ℤ ∣ qInt (m + 1) :=
    (cyclotomic_dvd_qInt_iff (by omega) (by omega)).mpr dvd_rfl
  have h2 : Polynomial.cyclotomic (m + 1) ℤ ∣ qInt (m + m + 0 + 2) :=
    (cyclotomic_dvd_qInt_iff (by omega) (by omega)).mpr ⟨2, by omega⟩
  have h3 : Polynomial.cyclotomic (m + 1) ℤ ^ 3 =
      Polynomial.cyclotomic (m + 1) ℤ * Polynomial.cyclotomic (m + 1) ℤ *
        Polynomial.cyclotomic (m + 1) ℤ := by ring
  rw [h3]
  exact mul_dvd_mul (mul_dvd_mul h1 h1) h2

/-- For every `m ≥ 2`, `omega24153KAC 0 m m ∈ S_{2m + 3}` has a cyclotomic rank generating
polynomial (`26(c)`) that does **NOT** divide `[2m + 3]!_q` (not in `26(b)`). -/
public theorem not_dividesQFact_omega24153KAC_diag {m : ℕ} (hm : 2 ≤ m) :
    ¬ DividesQFact (omega24153KAC 0 m m) := by
  intro hdvd
  exact not_cyclotomic_cube_dvd_two_mul_qFact hm (by omega : m + m + 2 * 0 + 3 ≤ 2 * m + 4)
    (dvd_trans (cyclotomic_cube_dvd_two_mul_omega24153KAC_diag hm) (mul_dvd_mul_left (qInt 2) hdvd))

/-- **Sharp Infinite Separation Theorem for 26(b) ⊊ 26(c)**:
for every `n ≥ 7`, there exists `π ∈ S_n` whose rank generating polynomial is a product of
cyclotomic polynomials `Φ_d` (`d ≥ 2`), yet `F(Λ_π, q) ∤ [n]!_q`. -/
public theorem exists_isCyclotomicProduct_not_dividesQFact {n : ℕ} (hn : 7 ≤ n) :
    ∃ π : Perm (Fin n), IsCyclotomicProduct (rankGenLower π) ∧ ¬ DividesQFact π := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let m := k - 2
    have hm : 2 ≤ m := by omega
    have hsz : (m + m + 2 * 0 + 3) + 1 = k + k := by omega
    let π0 := directSumPerm (omega24153KAC 0 m m) (1 : Perm (Fin 1))
    let π : Perm (Fin (k + k)) := castPerm hsz π0
    have hone : rankGenLower (1 : Perm (Fin 1)) = 1 := by
      have huniv : lowerInterval (1 : Perm (Fin 1)) = {1} := by
        ext u; simp [mem_lowerInterval, Subsingleton.elim u 1, weakLE_refl]
      simp [rankGenLower, huniv]
    have hF : rankGenLower π = rankGenLower (omega24153KAC 0 m m) := by
      rw [show π = castPerm hsz π0 from rfl, rankGenLower_castPerm,
        show π0 = directSumPerm (omega24153KAC 0 m m) 1 from rfl,
        rankGenLower_directSumPerm, hone, mul_one]
    refine ⟨π, ?_, ?_⟩
    · rw [hF]; exact isCyclotomicProduct_omega24153KAC 0 m m
    · intro hdvd
      rw [DividesQFact, hF] at hdvd
      exact not_cyclotomic_cube_dvd_two_mul_qFact hm (by omega : k + k ≤ 2 * m + 4)
        (dvd_trans (cyclotomic_cube_dvd_two_mul_omega24153KAC_diag hm)
          (mul_dvd_mul_left (qInt 2) hdvd))
  · let m := k - 1
    have hm : 2 ≤ m := by omega
    have hsz : m + m + 2 * 0 + 3 = 2 * k + 1 := by omega
    let π : Perm (Fin (2 * k + 1)) := castPerm hsz (omega24153KAC 0 m m)
    have hF : rankGenLower π = rankGenLower (omega24153KAC 0 m m) := by
      rw [show π = castPerm hsz (omega24153KAC 0 m m) from rfl, rankGenLower_castPerm]
    refine ⟨π, ?_, ?_⟩
    · rw [hF]; exact isCyclotomicProduct_omega24153KAC 0 m m
    · intro hdvd
      rw [DividesQFact, hF] at hdvd
      exact not_cyclotomic_cube_dvd_two_mul_qFact hm (by omega : 2 * k + 1 ≤ 2 * m + 4)
        (dvd_trans (cyclotomic_cube_dvd_two_mul_omega24153KAC_diag hm)
          (mul_dvd_mul_left (qInt 2) hdvd))

end WeakBruhat
