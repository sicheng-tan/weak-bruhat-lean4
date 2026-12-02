/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import WeakBruhat.Hierarchy
public import WeakBruhat.Unimodal

/-!
# Type `B_n` (hyperoctahedral group) weak Bruhat order and rank generating functions

This file lays the self-contained foundation for Problem **26(d)** (Fan Wei, *EJC* 2012) in
Coxeter Type `B_n` (signed permutations on `{±1, …, ±n}`):

* `PermB n` — signed permutations with `Group`, `Fintype`, `card_permB`, central longest element
  `w0B`, and integer entries `entry w i ∈ {±1, …, ±n}`.
* `toCSPerm : PermB n →* Perm (Fin (2 * n))` — injective centrally symmetric embedding into
  `S_{2n}` with `toCSPerm w0B = reversePerm` and `toCSPerm w (Fin.rev x) = Fin.rev (toCSPerm w x)`.
* Exact Type-`B` root inversion sets (`shortInvSetB`, `diffInvSetB`, `sumInvSetB`) and Coxeter
  length `lengthB w = |shortInvSetB w| + |diffInvSetB w| + |sumInvSetB w|`, linked to `S_{2n}`
  by the exact doubling identity
  `2 * lengthB w = length (toCSPerm w) + (shortInvSetB w).card`.
* Right weak Bruhat order `u ≤ᴮ w` (`WeakLEB`), proved equivalent both to
  `toCSPerm u ≤ᵂ toCSPerm w` and to inclusion of all three Type-`B` root inversion sets.
* Canonical anti-isomorphism `Λ_w^op ≅ Λ_{w⁻¹}` (`u ↦ w⁻¹ * u`), yielding:
  * `lengthB_inv_mul_of_weakLEB`: `ℓ_B(w⁻¹ * u) = ℓ_B(w) - ℓ_B(u)`
  * `lengthB_inv`: `ℓ_B(w⁻¹) = ℓ_B(w)`
  * `lengthB_w0B_mul`: `ℓ_B(w₀^B * w) = n² - ℓ_B(w)`
  * `rankGenLowerB_reverse`: `(F(Λ_w, q)).reverse = F(Λ_{w⁻¹}, q)`
  * `isRankSymmetricB_iff_rankGenLowerB_inv`: `IsRankSymmetricB w ↔ F(Λ_w, q) = F(Λ_{w⁻¹}, q)`
  * `rankGenUpperB_eq_reverse_w0B_mul`: `F(V_w, q) = (F(Λ_{w₀^B * w}, q)).reverse`.
* Poincaré polynomial `poincareB n = ∏_{i=1}^n [2i]_q`, the four Type-`B` hierarchy classes
  (`SplitsB`, `DividesPoincareB`, `IsCyclotomicProduct`, `IsRankSymmetricB`), the universal
  inclusion chain `SplitsB → DividesPoincareB → IsCyclotomicProduct → IsRankSymmetricB`, and the
  1st-order necessary condition (`coeff_one_rankGenLowerB` & `desB_eq_desB_inv_of_isRankSymmetricB`).
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-! ## Hyperoctahedral group `PermB n` -/

/-- An element of the hyperoctahedral group `B_n` (signed permutations on `{±1, …, ±n}`). -/
@[ext]
public structure PermB (n : ℕ) where
  /-- Permutation of absolute values: position `i` carries absolute value `(absPerm i).val + 1`. -/
  absPerm : Perm (Fin n)
  /-- Sign bit at position `i`: `true` means negative. -/
  isNeg : Fin n → Bool
deriving DecidableEq

namespace PermB

/-- Group identity in `B_n`. -/
public def one : PermB n :=
  ⟨1, fun _ ↦ false⟩

/-- Group multiplication in `B_n`: `(u * v)(i) = u(v(i))`. -/
public def mul (u v : PermB n) : PermB n :=
  ⟨u.absPerm * v.absPerm, fun i ↦ xor (u.isNeg (v.absPerm i)) (v.isNeg i)⟩

/-- Group inverse in `B_n`. -/
public def inv (w : PermB n) : PermB n :=
  ⟨w.absPerm⁻¹, fun i ↦ w.isNeg (w.absPerm⁻¹ i)⟩

public instance : One (PermB n) := ⟨PermB.one⟩
public instance : Mul (PermB n) := ⟨PermB.mul⟩
public instance : Inv (PermB n) := ⟨PermB.inv⟩

@[simp] public lemma one_absPerm : (1 : PermB n).absPerm = 1 := rfl
@[simp] public lemma one_isNeg (i : Fin n) : (1 : PermB n).isNeg i = false := rfl

@[simp] public lemma mul_absPerm (u v : PermB n) : (u * v).absPerm = u.absPerm * v.absPerm := rfl
@[simp] public lemma mul_isNeg (u v : PermB n) (i : Fin n) :
    (u * v).isNeg i = xor (u.isNeg (v.absPerm i)) (v.isNeg i) := rfl

@[simp] public lemma inv_absPerm (w : PermB n) : w⁻¹.absPerm = w.absPerm⁻¹ := rfl
@[simp] public lemma inv_isNeg (w : PermB n) (i : Fin n) :
    w⁻¹.isNeg i = w.isNeg (w.absPerm⁻¹ i) := rfl

public instance : Group (PermB n) where
  mul_assoc a b c := by
    ext i
    · simp [mul_assoc]
    · simp [Perm.mul_apply]
  one_mul a := by
    ext i
    · simp
    · simp
  mul_one a := by
    ext i
    · simp
    · simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp

/-- Equivalence `PermB n ≃ Perm (Fin n) × (Fin n → Bool)`. -/
public def equivProd (n : ℕ) : PermB n ≃ Perm (Fin n) × (Fin n → Bool) where
  toFun w := (w.absPerm, w.isNeg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance : Fintype (PermB n) :=
  Fintype.ofEquiv (Perm (Fin n) × (Fin n → Bool)) (equivProd n).symm

public lemma card_permB (n : ℕ) : Fintype.card (PermB n) = n.factorial * 2 ^ n := by
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Signed integer entry `w(i) ∈ {±1, …, ±n}` in one-line notation. -/
public def entry (w : PermB n) (i : Fin n) : ℤ :=
  if w.isNeg i then -((w.absPerm i).val + 1 : ℤ) else ((w.absPerm i).val + 1 : ℤ)

public lemma entry_ne_zero (w : PermB n) (i : Fin n) : w.entry i ≠ 0 := by
  unfold entry
  split_ifs <;> omega

public lemma entry_lt_zero_iff (w : PermB n) (i : Fin n) :
    w.entry i < 0 ↔ w.isNeg i = true := by
  unfold entry
  cases h : w.isNeg i <;> simp <;> omega

public lemma entry_pos_iff (w : PermB n) (i : Fin n) :
    0 < w.entry i ↔ w.isNeg i = false := by
  unfold entry
  cases h : w.isNeg i <;> simp

public lemma entry_natAbs (w : PermB n) (i : Fin n) :
    (w.entry i).natAbs = (w.absPerm i).val + 1 := by
  unfold entry
  split_ifs
  · rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast ((w.absPerm i).val + 1)
  · exact_mod_cast Int.natAbs_natCast ((w.absPerm i).val + 1)

public lemma entry_one (i : Fin n) : (1 : PermB n).entry i = (i.val + 1 : ℤ) := by
  simp [entry]

/-- The central longest element `w₀^B = (-1, -2, …, -n) ∈ B_n`. -/
public def w0B : PermB n :=
  ⟨1, fun _ ↦ true⟩

@[simp] public lemma w0B_absPerm : (w0B : PermB n).absPerm = 1 := rfl
@[simp] public lemma w0B_isNeg (i : Fin n) : (w0B : PermB n).isNeg i = true := rfl

@[simp] public lemma w0B_mul_w0B : (w0B : PermB n) * w0B = 1 := by
  ext i <;> simp

@[simp] public lemma w0B_inv : (w0B : PermB n)⁻¹ = w0B := by
  ext i <;> simp

public lemma w0B_mul_comm (w : PermB n) : w0B * w = w * w0B := by
  ext i
  · simp
  · simp [Bool.xor_comm]

@[simp] public lemma entry_w0B_mul (w : PermB n) (i : Fin n) :
    (w0B * w).entry i = -w.entry i := by
  unfold entry
  cases h : w.isNeg i <;> simp [h]

@[simp] public lemma entry_mul_w0B (w : PermB n) (i : Fin n) :
    (w * w0B).entry i = -w.entry i := by
  rw [← w0B_mul_comm, entry_w0B_mul]

/-- Embed `S_n` into `B_n` as positive (unsigned) signed permutations. -/
public def ofPerm (π : Perm (Fin n)) : PermB n :=
  ⟨π, fun _ ↦ false⟩

@[simp] public lemma ofPerm_one : ofPerm (1 : Perm (Fin n)) = 1 := rfl
@[simp] public lemma ofPerm_mul (σ τ : Perm (Fin n)) :
    ofPerm (σ * τ) = ofPerm σ * ofPerm τ := by
  ext i <;> simp [ofPerm]

@[simp] public lemma inv_ofPerm (σ : Perm (Fin n)) : (ofPerm σ)⁻¹ = ofPerm σ⁻¹ := by
  ext i <;> simp [ofPerm]

@[simp] public lemma entry_ofPerm (σ : Perm (Fin n)) (i : Fin n) :
    (ofPerm σ).entry i = ((σ i).val + 1 : ℤ) := by
  simp [ofPerm, entry]

end PermB

/-! ## Centrally symmetric embedding `toCSPerm : PermB n →* Perm (Fin (2 * n))` -/

/-- Positive index `+(i + 1)` in `Fin (2 * n)` (`n + i`). -/
public def idxPos (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.val, by omega⟩

/-- Negative index `-(i + 1)` in `Fin (2 * n)` (`n - 1 - i`). -/
public def idxNeg (i : Fin n) : Fin (2 * n) :=
  ⟨n - 1 - i.val, by omega⟩

@[simp] public lemma fin_rev_idxPos (i : Fin n) : Fin.rev (idxPos i) = idxNeg i := by
  ext
  simp [Fin.rev, idxPos, idxNeg]
  omega

@[simp] public lemma fin_rev_idxNeg (i : Fin n) : Fin.rev (idxNeg i) = idxPos i := by
  ext
  simp [Fin.rev, idxPos, idxNeg]
  omega

/-- Signed integer value corresponding to `x : Fin (2 * n)`:
`0, …, n - 1` map to `-n, …, -1`, and `n, …, 2n - 1` map to `+1, …, +n`. -/
public def signedVal (x : Fin (2 * n)) : ℤ :=
  if x.val < n then -((n - x.val : ℕ) : ℤ) else ((x.val - n + 1 : ℕ) : ℤ)

@[simp] public lemma signedVal_idxPos (i : Fin n) :
    signedVal (idxPos i) = ((i.val + 1 : ℕ) : ℤ) := by
  unfold signedVal idxPos
  have h : ¬ (n + i.val < n) := by omega
  simp [h]

@[simp] public lemma signedVal_idxNeg (i : Fin n) :
    signedVal (idxNeg i) = -((i.val + 1 : ℕ) : ℤ) := by
  unfold signedVal idxNeg
  have h : n - 1 - i.val < n := by omega
  have hsub : n - (n - 1 - i.val) = i.val + 1 := by omega
  simp [h, hsub]

public lemma signedVal_rev (x : Fin (2 * n)) :
    signedVal (Fin.rev x) = -signedVal x := by
  unfold signedVal
  rw [Fin.val_rev]
  have hxlt : x.val < 2 * n := x.isLt
  split_ifs with h1 h2 h3
  · omega
  · have hnat : n - (2 * n - (x.val + 1)) = x.val - n + 1 := by omega
    rw [hnat]
  · have hnat : 2 * n - (x.val + 1) - n + 1 = n - x.val := by omega
    rw [hnat, neg_neg]
  · omega

public lemma signedVal_lt_iff {x y : Fin (2 * n)} :
    signedVal x < signedVal y ↔ x < y := by
  unfold signedVal
  rw [Fin.lt_def]
  split_ifs with hx hy hy <;> omega

public lemma signedVal_injective : Function.Injective (signedVal (n := n)) := by
  intro x y h
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd (signedVal_lt_iff.mpr hlt) (by rw [h]; exact lt_irrefl _)
  · rfl
  · exact absurd (signedVal_lt_iff.mpr hgt) (by rw [h]; exact lt_irrefl _)

/-- Case split any `x : Fin (2 * n)` as `idxNeg i` or `idxPos i`. -/
public lemma fin_two_mul_cases (x : Fin (2 * n)) :
    (∃ i : Fin n, x = idxNeg i) ∨ (∃ i : Fin n, x = idxPos i) := by
  by_cases hx : x.val < n
  · left
    refine ⟨⟨n - 1 - x.val, by omega⟩, ?_⟩
    ext; simp [idxNeg]; omega
  · right
    refine ⟨⟨x.val - n, by omega⟩, ?_⟩
    ext; simp [idxPos]; omega

/-- Raw function for the centrally symmetric action of `w : PermB n` on `Fin (2 * n)`. -/
public def toCSFun (w : PermB n) (x : Fin (2 * n)) : Fin (2 * n) :=
  if hx : x.val < n then
    let i : Fin n := ⟨n - 1 - x.val, by omega⟩
    if w.isNeg i then idxPos (w.absPerm i) else idxNeg (w.absPerm i)
  else
    let i : Fin n := ⟨x.val - n, by omega⟩
    if w.isNeg i then idxNeg (w.absPerm i) else idxPos (w.absPerm i)

@[simp] public lemma toCSFun_idxPos (w : PermB n) (i : Fin n) :
    toCSFun w (idxPos i) = if w.isNeg i then idxNeg (w.absPerm i) else idxPos (w.absPerm i) := by
  unfold toCSFun idxPos
  have h : ¬ (n + i.val < n) := by omega
  simp [h]

@[simp] public lemma toCSFun_idxNeg (w : PermB n) (i : Fin n) :
    toCSFun w (idxNeg i) = if w.isNeg i then idxPos (w.absPerm i) else idxNeg (w.absPerm i) := by
  unfold toCSFun idxNeg
  have h : n - 1 - i.val < n := by omega
  have heq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
    apply Fin.ext
    dsimp only
    omega
  simp only [h, ↓reduceDIte, heq]

public lemma toCSFun_rev (w : PermB n) (x : Fin (2 * n)) :
    toCSFun w (Fin.rev x) = Fin.rev (toCSFun w x) := by
  rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [fin_rev_idxNeg, toCSFun_idxPos, toCSFun_idxNeg]
    cases w.isNeg i <;> simp
  · rw [fin_rev_idxPos, toCSFun_idxNeg, toCSFun_idxPos]
    cases w.isNeg i <;> simp

public lemma toCSFun_one (x : Fin (2 * n)) : toCSFun (1 : PermB n) x = x := by
  rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

public lemma toCSFun_mul (u v : PermB n) (x : Fin (2 * n)) :
    toCSFun (u * v) x = toCSFun u (toCSFun v x) := by
  rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [toCSFun_idxNeg, PermB.mul_absPerm, PermB.mul_isNeg, Perm.mul_apply]
    rcases Bool.eq_false_or_eq_true (v.isNeg i) with hv | hv <;>
      rcases Bool.eq_false_or_eq_true (u.isNeg (v.absPerm i)) with hu | hu <;>
      simp [hv, hu]
  · simp only [toCSFun_idxPos, PermB.mul_absPerm, PermB.mul_isNeg, Perm.mul_apply]
    rcases Bool.eq_false_or_eq_true (v.isNeg i) with hv | hv <;>
      rcases Bool.eq_false_or_eq_true (u.isNeg (v.absPerm i)) with hu | hu <;>
      simp [hv, hu]

/-- The centrally symmetric embedding `toCSPerm : PermB n →* Perm (Fin (2 * n))`. -/
public def toCSPerm : PermB n →* Perm (Fin (2 * n)) where
  toFun w :=
    { toFun := toCSFun w
      invFun := toCSFun w⁻¹
      left_inv := fun x ↦ by rw [← toCSFun_mul, inv_mul_cancel, toCSFun_one]
      right_inv := fun x ↦ by rw [← toCSFun_mul, mul_inv_cancel, toCSFun_one] }
  map_one' := by
    apply Equiv.ext
    intro x
    exact toCSFun_one x
  map_mul' u v := by
    apply Equiv.ext
    intro x
    exact toCSFun_mul u v x

@[simp] public lemma toCSPerm_apply (w : PermB n) (x : Fin (2 * n)) :
    toCSPerm w x = toCSFun w x := rfl

@[simp] public lemma toCSPerm_symm (w : PermB n) :
    (toCSPerm w).symm = toCSPerm w⁻¹ := by
  apply Equiv.ext
  intro x
  rfl

public lemma toCSPerm_rev (w : PermB n) (x : Fin (2 * n)) :
    toCSPerm w (Fin.rev x) = Fin.rev (toCSPerm w x) :=
  toCSFun_rev w x

public lemma signedVal_toCSPerm_idxPos (w : PermB n) (i : Fin n) :
    signedVal (toCSPerm w (idxPos i)) = w.entry i := by
  rw [toCSPerm_apply, toCSFun_idxPos]
  unfold PermB.entry
  cases w.isNeg i <;> simp

public lemma signedVal_toCSPerm_idxNeg (w : PermB n) (i : Fin n) :
    signedVal (toCSPerm w (idxNeg i)) = -w.entry i := by
  rw [← fin_rev_idxPos, toCSPerm_rev, signedVal_rev, signedVal_toCSPerm_idxPos]

public lemma toCSPerm_w0B : toCSPerm (PermB.w0B : PermB n) = reversePerm := by
  apply Equiv.ext
  intro x
  rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [reversePerm]
  · simp [reversePerm]

public lemma toCSPerm_injective : Function.Injective (toCSPerm (n := n)) := by
  intro u v huv
  have hentry : ∀ i : Fin n, u.entry i = v.entry i := fun i ↦ by
    rw [← signedVal_toCSPerm_idxPos, ← signedVal_toCSPerm_idxPos, huv]
  apply PermB.ext
  · apply Equiv.ext
    intro i
    have h1 := congrArg Int.natAbs (hentry i)
    rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
    exact Fin.ext (by omega)
  · funext i
    have hi := hentry i
    cases hu : u.isNeg i <;> cases hv : v.isNeg i
    · rfl
    · exfalso
      have h1 : 0 < u.entry i := (PermB.entry_pos_iff u i).mpr hu
      have h2 : v.entry i < 0 := (PermB.entry_lt_zero_iff v i).mpr hv
      omega
    · exfalso
      have h1 : u.entry i < 0 := (PermB.entry_lt_zero_iff u i).mpr hu
      have h2 : 0 < v.entry i := (PermB.entry_pos_iff v i).mpr hv
      omega
    · rfl

/-! ## Type-`B` root inversion sets and Coxeter length `ℓ_B` -/

/-- Short-root inversions of `w ∈ B_n`: `{i | w⁻¹(i) < 0}`. -/
public def shortInvSetB (w : PermB n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ w⁻¹.entry i < 0

/-- Type-`A` (difference) root inversions of `w ∈ B_n`: `{(i, j) | i < j ∧ w⁻¹(j) < w⁻¹(i)}`. -/
public def diffInvSetB (w : PermB n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w⁻¹.entry p.2 < w⁻¹.entry p.1

/-- Sum-root inversions of `w ∈ B_n`: `{(i, j) | i < j ∧ w⁻¹(i) + w⁻¹(j) < 0}`. -/
public def sumInvSetB (w : PermB n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w⁻¹.entry p.1 + w⁻¹.entry p.2 < 0

/-- Coxeter length `ℓ_B(w)` in Type `B_n`. -/
public def lengthB (w : PermB n) : ℕ :=
  (shortInvSetB w).card + (diffInvSetB w).card + (sumInvSetB w).card

@[simp] public lemma mem_shortInvSetB {w : PermB n} {i : Fin n} :
    i ∈ shortInvSetB w ↔ w⁻¹.entry i < 0 := by
  simp [shortInvSetB]

@[simp] public lemma mem_diffInvSetB {w : PermB n} {p : Fin n × Fin n} :
    p ∈ diffInvSetB w ↔ p.1 < p.2 ∧ w⁻¹.entry p.2 < w⁻¹.entry p.1 := by
  simp [diffInvSetB]

public lemma mem_diffInvSetB_mk {w : PermB n} {i j : Fin n} :
    (i, j) ∈ diffInvSetB w ↔ i < j ∧ w⁻¹.entry j < w⁻¹.entry i := by
  simp [diffInvSetB]

@[simp] public lemma mem_sumInvSetB {w : PermB n} {p : Fin n × Fin n} :
    p ∈ sumInvSetB w ↔ p.1 < p.2 ∧ w⁻¹.entry p.1 + w⁻¹.entry p.2 < 0 := by
  simp [sumInvSetB]

public lemma mem_sumInvSetB_mk {w : PermB n} {i j : Fin n} :
    (i, j) ∈ sumInvSetB w ↔ i < j ∧ w⁻¹.entry i + w⁻¹.entry j < 0 := by
  simp [sumInvSetB]

public lemma idxNeg_lt_idxPos (i j : Fin n) : idxNeg j < idxPos i := by
  rw [Fin.lt_def]; simp [idxNeg, idxPos]; omega

public lemma idxPos_lt_idxPos_iff (i j : Fin n) : idxPos i < idxPos j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def]; simp [idxPos]

public lemma idxNeg_lt_idxNeg_iff (i j : Fin n) : idxNeg j < idxNeg i ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def]; simp [idxNeg]; omega

/-- Exact correspondence between Type-`B` root inversions and `invSet (toCSPerm w)`. -/
public lemma mem_invSet_toCSPerm_idxNeg_idxPos (w : PermB n) (i j : Fin n) :
    (idxNeg j, idxPos i) ∈ invSet (toCSPerm w) ↔ w⁻¹.entry i + w⁻¹.entry j < 0 := by
  rw [mem_invSet_mk, toCSPerm_symm, ← signedVal_lt_iff, ← signedVal_lt_iff,
    signedVal_idxNeg, signedVal_idxPos, signedVal_toCSPerm_idxPos, signedVal_toCSPerm_idxNeg]
  constructor
  · intro ⟨_, h⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

public lemma mem_invSet_toCSPerm_idxNeg_idxPos_self (w : PermB n) (i : Fin n) :
    (idxNeg i, idxPos i) ∈ invSet (toCSPerm w) ↔ i ∈ shortInvSetB w := by
  rw [mem_invSet_toCSPerm_idxNeg_idxPos, mem_shortInvSetB]
  omega

public lemma mem_invSet_toCSPerm_idxPos_idxPos (w : PermB n) (i j : Fin n) :
    (idxPos i, idxPos j) ∈ invSet (toCSPerm w) ↔ (i, j) ∈ diffInvSetB w := by
  rw [mem_invSet_mk, toCSPerm_symm, idxPos_lt_idxPos_iff, ← signedVal_lt_iff,
    signedVal_toCSPerm_idxPos, signedVal_toCSPerm_idxPos, mem_diffInvSetB_mk]

public lemma mem_invSet_toCSPerm_idxNeg_idxNeg (w : PermB n) (i j : Fin n) :
    (idxNeg j, idxNeg i) ∈ invSet (toCSPerm w) ↔ (i, j) ∈ diffInvSetB w := by
  rw [mem_invSet_mk, toCSPerm_symm, idxNeg_lt_idxNeg_iff, ← signedVal_lt_iff,
    signedVal_toCSPerm_idxNeg, signedVal_toCSPerm_idxNeg, mem_diffInvSetB_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

public lemma mem_invSet_toCSPerm_rev_iff (w : PermB n) (x y : Fin (2 * n)) :
    (Fin.rev y, Fin.rev x) ∈ invSet (toCSPerm w) ↔ (x, y) ∈ invSet (toCSPerm w) := by
  rw [mem_invSet_mk, mem_invSet_mk, toCSPerm_symm, toCSPerm_rev, toCSPerm_rev,
    ← signedVal_lt_iff, ← signedVal_lt_iff, ← signedVal_lt_iff, ← signedVal_lt_iff,
    signedVal_rev, signedVal_rev, signedVal_rev, signedVal_rev]
  omega

/-- Exact doubling identity linking `ℓ_B(w)` to `ℓ(toCSPerm w)` in `S_{2n}`:
`length (toCSPerm w) + (shortInvSetB w).card = 2 * lengthB w`. -/
public theorem length_toCSPerm_add_short (w : PermB n) :
    length (toCSPerm w) + (shortInvSetB w).card = 2 * lengthB w := by
  have hpart :
      length (toCSPerm w) =
        (shortInvSetB w).card + 2 * (diffInvSetB w).card + 2 * (sumInvSetB w).card := by
    let S := invSet (toCSPerm w)
    let S_short := (shortInvSetB w).image fun i ↦ (idxNeg i, idxPos i)
    let S_dp := (diffInvSetB w).image fun p ↦ (idxPos p.1, idxPos p.2)
    let S_dn := (diffInvSetB w).image fun p ↦ (idxNeg p.2, idxNeg p.1)
    let S_s1 := (sumInvSetB w).image fun p ↦ (idxNeg p.2, idxPos p.1)
    let S_s2 := (sumInvSetB w).image fun p ↦ (idxNeg p.1, idxPos p.2)
    have hidxPos_inj : Function.Injective (idxPos (n := n)) := fun a b h ↦ by
      have := congrArg Fin.val h; simp [idxPos] at this; exact Fin.ext this
    have hidxNeg_inj : Function.Injective (idxNeg (n := n)) := fun a b h ↦ by
      have := congrArg Fin.val h; simp [idxNeg] at this; exact Fin.ext (by omega)
    have hneg_ne_pos : ∀ i j : Fin n, idxNeg i ≠ idxPos j := fun i j h ↦ by
      have := congrArg Fin.val h; simp [idxNeg, idxPos] at this; omega
    have hc_short : S_short.card = (shortInvSetB w).card :=
      Finset.card_image_of_injective _ fun a b h ↦ hidxPos_inj (Prod.mk.inj h).2
    have hc_dp : S_dp.card = (diffInvSetB w).card :=
      Finset.card_image_of_injective _ fun a b h ↦
        Prod.ext (hidxPos_inj (Prod.mk.inj h).1) (hidxPos_inj (Prod.mk.inj h).2)
    have hc_dn : S_dn.card = (diffInvSetB w).card :=
      Finset.card_image_of_injective _ fun a b h ↦
        Prod.ext (hidxNeg_inj (Prod.mk.inj h).2) (hidxNeg_inj (Prod.mk.inj h).1)
    have hc_s1 : S_s1.card = (sumInvSetB w).card :=
      Finset.card_image_of_injective _ fun a b h ↦
        Prod.ext (hidxPos_inj (Prod.mk.inj h).2) (hidxNeg_inj (Prod.mk.inj h).1)
    have hc_s2 : S_s2.card = (sumInvSetB w).card :=
      Finset.card_image_of_injective _ fun a b h ↦
        Prod.ext (hidxNeg_inj (Prod.mk.inj h).1) (hidxPos_inj (Prod.mk.inj h).2)
    have hU : S = S_short ∪ S_dp ∪ S_dn ∪ S_s1 ∪ S_s2 := by
      ext ⟨x, y⟩
      simp only [S, S_short, S_dp, S_dn, S_s1, S_s2, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hxy
        rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases fin_two_mul_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · left; left; right
          exact ⟨(j, i), (mem_invSet_toCSPerm_idxNeg_idxNeg w j i).mp hxy, rfl⟩
        · rcases lt_trichotomy j i with hlt | rfl | hgt
          · left; right
            refine ⟨(j, i), mem_sumInvSetB_mk.mpr ⟨hlt, ?_⟩, rfl⟩
            exact (mem_invSet_toCSPerm_idxNeg_idxPos w j i).mp hxy
          · left; left; left; left
            exact ⟨j, (mem_invSet_toCSPerm_idxNeg_idxPos_self w j).mp hxy, rfl⟩
          · right
            refine ⟨(i, j), mem_sumInvSetB_mk.mpr ⟨hgt, ?_⟩, rfl⟩
            have h0 := (mem_invSet_toCSPerm_idxNeg_idxPos w j i).mp hxy
            omega
        · exfalso
          have hlt := (mem_invSet_mk.mp hxy).1
          exact lt_asymm hlt (idxNeg_lt_idxPos i j)
        · left; left; left; right
          exact ⟨(i, j), (mem_invSet_toCSPerm_idxPos_idxPos w i j).mp hxy, rfl⟩
      · intro h
        rcases h with (((⟨i, hi, heq⟩ | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩) | ⟨p, hp, heq⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (mem_invSet_toCSPerm_idxNeg_idxPos_self w i).mpr hi
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (mem_invSet_toCSPerm_idxPos_idxPos w p.1 p.2).mpr hp
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact (mem_invSet_toCSPerm_idxNeg_idxNeg w p.1 p.2).mpr hp
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [mem_invSet_toCSPerm_idxNeg_idxPos]
          exact (mem_sumInvSetB.mp hp).2
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [mem_invSet_toCSPerm_idxNeg_idxPos]
          have := (mem_sumInvSetB.mp hp).2
          omega
    have hd1 : Disjoint S_short S_dp := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q, _, hq⟩
      exact hneg_ne_pos i q.1 (Prod.mk.inj hq).1.symm
    have hd2 : Disjoint (S_short ∪ S_dp) S_dn := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨q, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
        exact hneg_ne_pos q.1 i (Prod.mk.inj hi).2.symm
      · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
        exact hneg_ne_pos q.2 r.1 (Prod.mk.inj hr).1.symm
    have hd3 : Disjoint (S_short ∪ S_dp ∪ S_dn) S_s1 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
      have hqlt : q.1 < q.2 := (mem_sumInvSetB.mp hq).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
          have h1' := hidxNeg_inj (Prod.mk.inj hi).1
          have h2' := hidxPos_inj (Prod.mk.inj hi).2
          exact ne_of_lt hqlt (h2'.symm.trans h1')
        · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
          exact hneg_ne_pos q.2 r.1 (Prod.mk.inj hr).1.symm
      · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
        exact hneg_ne_pos r.1 q.1 (Prod.mk.inj hr).2
    have hd4 : Disjoint (S_short ∪ S_dp ∪ S_dn ∪ S_s1) S_s2 :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
        have hqlt : q.1 < q.2 := (mem_sumInvSetB.mp hq).1
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
              have h1' := hidxNeg_inj (Prod.mk.inj hi).1
              have h2' := hidxPos_inj (Prod.mk.inj hi).2
              exact ne_of_lt hqlt (h1'.symm.trans h2')
            · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
              exact hneg_ne_pos q.1 r.1 (Prod.mk.inj hr).1.symm
          · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
            exact hneg_ne_pos r.1 q.2 (Prod.mk.inj hr).2
        · rcases Finset.mem_image.mp h1 with ⟨r, hr, hr'⟩
          have hrlt : r.1 < r.2 := (mem_sumInvSetB.mp hr).1
          have h1' := hidxNeg_inj (Prod.mk.inj hr').1
          have h2' := hidxPos_inj (Prod.mk.inj hr').2
          rw [h1', h2'] at hrlt
          exact lt_asymm hqlt hrlt
    change S.card = _
    rw [hU, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hc_short, hc_dp, hc_dn, hc_s1, hc_s2]
    omega
  rw [hpart, lengthB]
  omega

@[simp] public lemma lengthB_one : lengthB (1 : PermB n) = 0 := by
  have h := length_toCSPerm_add_short (1 : PermB n)
  have hs : shortInvSetB (1 : PermB n) = ∅ := by
    ext i; simp [PermB.entry_one]; omega
  rw [map_one, length_one, hs, Finset.card_empty] at h
  omega

@[simp] public lemma lengthB_w0B : lengthB (PermB.w0B : PermB n) = n ^ 2 := by
  have h := length_toCSPerm_add_short (PermB.w0B : PermB n)
  have hs : shortInvSetB (PermB.w0B : PermB n) = Finset.univ := by
    ext i
    simp only [mem_shortInvSetB, PermB.w0B_inv, Finset.mem_univ,
      PermB.entry_lt_zero_iff, PermB.w0B_isNeg]
  rw [toCSPerm_w0B, length_reversePerm, hs, Finset.card_univ, Fintype.card_fin] at h
  have hchoose : 2 * Nat.choose (2 * n) 2 = 2 * n * (2 * n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * n)).two_dvd]
  have hsum : 2 * n * (2 * n - 1) + 2 * n = 4 * n ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1]; ring
  omega

public lemma shortInvSetB_ofPerm (π : Perm (Fin n)) :
    shortInvSetB (PermB.ofPerm π) = ∅ := by
  ext i
  simp only [mem_shortInvSetB, PermB.inv_ofPerm, PermB.entry_ofPerm, Finset.notMem_empty,
    iff_false]
  omega

public lemma sumInvSetB_ofPerm (π : Perm (Fin n)) :
    sumInvSetB (PermB.ofPerm π) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_sumInvSetB_mk, PermB.inv_ofPerm, PermB.entry_ofPerm, Finset.notMem_empty,
    iff_false, not_and]
  intro _
  omega

public lemma diffInvSetB_ofPerm (π : Perm (Fin n)) :
    diffInvSetB (PermB.ofPerm π) = invSet π := by
  ext ⟨i, j⟩
  rw [mem_diffInvSetB_mk, mem_invSet_mk, PermB.inv_ofPerm, PermB.entry_ofPerm, PermB.entry_ofPerm]
  have hsymm : ∀ x : Fin n, π⁻¹ x = π.symm x := fun _ ↦ rfl
  rw [hsymm, hsymm, Fin.lt_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Embedding `S_n ↪ B_n` preserves Coxeter length. -/
public lemma lengthB_ofPerm (π : Perm (Fin n)) : lengthB (PermB.ofPerm π) = length π := by
  simp [lengthB, shortInvSetB_ofPerm, sumInvSetB_ofPerm, diffInvSetB_ofPerm, length]

/-! ## Right weak Bruhat order `≤ᴮ` on `B_n` -/

/-- Right weak Bruhat order on `B_n`: `u ≤ᴮ w ↔ toCSPerm u ≤ᵂ toCSPerm w`. -/
public def WeakLEB (u w : PermB n) : Prop :=
  toCSPerm u ≤ᵂ toCSPerm w

infixl:50 " ≤ᴮ " => WeakLEB

/-- Equivalence of `u ≤ᴮ w` with simultaneous inclusion of all three Type-`B` root inversion sets. -/
public theorem weakLEB_iff_rootInvSetB {u w : PermB n} :
    u ≤ᴮ w ↔
      shortInvSetB u ⊆ shortInvSetB w ∧
      diffInvSetB u ⊆ diffInvSetB w ∧
      sumInvSetB u ⊆ sumInvSetB w := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact (mem_invSet_toCSPerm_idxNeg_idxPos_self w i).mp
        (h ((mem_invSet_toCSPerm_idxNeg_idxPos_self u i).mpr hi))
    · intro ⟨i, j⟩ hij
      exact (mem_invSet_toCSPerm_idxPos_idxPos w i j).mp
        (h ((mem_invSet_toCSPerm_idxPos_idxPos u i j).mpr hij))
    · intro ⟨i, j⟩ hij
      rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hsum⟩
      have hmem : (idxNeg j, idxPos i) ∈ invSet (toCSPerm u) :=
        (mem_invSet_toCSPerm_idxNeg_idxPos u i j).mpr hsum
      exact mem_sumInvSetB_mk.mpr ⟨hlt, (mem_invSet_toCSPerm_idxNeg_idxPos w i j).mp (h hmem)⟩
  · rintro ⟨hs, hd, hsum⟩ ⟨x, y⟩ hxy
    rcases fin_two_mul_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin_two_mul_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (mem_invSet_toCSPerm_idxNeg_idxNeg w j i).mpr
        (hd ((mem_invSet_toCSPerm_idxNeg_idxNeg u j i).mp hxy))
    · rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hm : (j, i) ∈ sumInvSetB u :=
          mem_sumInvSetB_mk.mpr ⟨hlt, (mem_invSet_toCSPerm_idxNeg_idxPos u j i).mp hxy⟩
        exact (mem_invSet_toCSPerm_idxNeg_idxPos w j i).mpr (mem_sumInvSetB_mk.mp (hsum hm)).2
      · exact (mem_invSet_toCSPerm_idxNeg_idxPos_self w j).mpr
          (hs ((mem_invSet_toCSPerm_idxNeg_idxPos_self u j).mp hxy))
      · have h0 := (mem_invSet_toCSPerm_idxNeg_idxPos u j i).mp hxy
        have hm : (i, j) ∈ sumInvSetB u := mem_sumInvSetB_mk.mpr ⟨hgt, by omega⟩
        have hw := (mem_sumInvSetB_mk.mp (hsum hm)).2
        exact (mem_invSet_toCSPerm_idxNeg_idxPos w j i).mpr (by omega)
    · exact absurd (mem_invSet_mk.mp hxy).1 (lt_asymm (idxNeg_lt_idxPos i j))
    · exact (mem_invSet_toCSPerm_idxPos_idxPos w i j).mpr
        (hd ((mem_invSet_toCSPerm_idxPos_idxPos u i j).mp hxy))

public lemma weakLEB_refl (w : PermB n) : w ≤ᴮ w := weakLE_refl _

public lemma weakLEB_trans {u v w : PermB n} (huv : u ≤ᴮ v) (hvw : v ≤ᴮ w) : u ≤ᴮ w :=
  weakLE_trans huv hvw

public lemma weakLEB_antisymm {u w : PermB n} (huw : u ≤ᴮ w) (hwu : w ≤ᴮ u) : u = w :=
  toCSPerm_injective (weakLE_antisymm huw hwu)

public lemma one_weakLEB (w : PermB n) : (1 : PermB n) ≤ᴮ w := by
  simpa [WeakLEB] using one_weakLE (toCSPerm w)

public lemma weakLEB_w0B (w : PermB n) : w ≤ᴮ PermB.w0B := by
  simpa [WeakLEB, toCSPerm_w0B] using weakLE_reversePerm (toCSPerm w)

public lemma lengthB_mono {u w : PermB n} (h : u ≤ᴮ w) : lengthB u ≤ lengthB w := by
  rcases weakLEB_iff_rootInvSetB.mp h with ⟨hs, hd, hsum⟩
  exact Nat.add_le_add (Nat.add_le_add (Finset.card_le_card hs) (Finset.card_le_card hd))
    (Finset.card_le_card hsum)

public lemma eq_of_weakLEB_of_lengthB_eq {u w : PermB n} (h : u ≤ᴮ w)
    (hlen : lengthB u = lengthB w) : u = w := by
  have h1 := length_toCSPerm_add_short u
  have h2 := length_toCSPerm_add_short w
  have hs := (weakLEB_iff_rootInvSetB.mp h).1
  have hsc : (shortInvSetB u).card ≤ (shortInvSetB w).card := Finset.card_le_card hs
  have hlc : length (toCSPerm u) ≤ length (toCSPerm w) := length_mono h
  have hcard : (invSet (toCSPerm u)).card = (invSet (toCSPerm w)).card := by
    change length (toCSPerm u) = length (toCSPerm w)
    omega
  exact toCSPerm_injective (invSet_inj (Finset.eq_of_subset_of_card_le h hcard.ge))

/-! ## Canonical anti-isomorphism `Λ_w^op ≅ Λ_{w⁻¹}` and `w₀^B`-duality -/

/-- If `u ≤ᴮ w`, then `w⁻¹ * u ≤ᴮ w⁻¹`. -/
public lemma inv_mul_weakLEB_inv {u w : PermB n} (h : u ≤ᴮ w) : w⁻¹ * u ≤ᴮ w⁻¹ := by
  change toCSPerm (w⁻¹ * u) ≤ᵂ toCSPerm w⁻¹
  rw [map_mul, map_inv]
  exact inv_mul_weakLE_inv h

/-- The map `u ↦ w⁻¹ * u` reverses weak order inside `Λ_w`. -/
public lemma inv_mul_antitoneB {u₁ u₂ w : PermB n} (h₁₂ : u₁ ≤ᴮ u₂) (h₂ : u₂ ≤ᴮ w) :
    w⁻¹ * u₂ ≤ᴮ w⁻¹ * u₁ := by
  change toCSPerm (w⁻¹ * u₂) ≤ᵂ toCSPerm (w⁻¹ * u₁)
  rw [map_mul, map_mul, map_inv]
  exact inv_mul_antitone h₁₂ h₂

/-- Exact short-root complementarity along `u ↦ w⁻¹ * u` for `u ≤ᴮ w`. -/
public lemma card_shortInvSetB_inv_mul_of_weakLEB {u w : PermB n} (h : u ≤ᴮ w) :
    (shortInvSetB (w⁻¹ * u)).card = (shortInvSetB w).card - (shortInvSetB u).card := by
  have hsub : shortInvSetB u ⊆ shortInvSetB w := (weakLEB_iff_rootInvSetB.mp h).1
  rw [← Finset.card_sdiff_of_subset hsub]
  refine Finset.card_bij (fun i _ ↦ w.absPerm i) ?_ ?_ ?_
  · intro i hi
    have hmem : (idxNeg i, idxPos i) ∈ invSet (toCSPerm (w⁻¹ * u)) :=
      (mem_invSet_toCSPerm_idxNeg_idxPos_self (w⁻¹ * u) i).mpr hi
    rw [map_mul, map_inv] at hmem
    have hdiff := (mem_invSet_inv_mul_iff h).mp hmem
    rcases Finset.mem_sdiff.mp hdiff with ⟨hw, hnotu⟩
    rw [Finset.mem_sdiff]
    cases hneg : w.isNeg i
    · have hpair : (toCSPerm w (idxPos i), toCSPerm w (idxNeg i)) =
          (idxPos (w.absPerm i), idxNeg (w.absPerm i)) := by
        simp [toCSPerm_apply, hneg]
      rw [hpair] at hw
      exact absurd (mem_invSet_mk.mp hw).1 (lt_asymm (idxNeg_lt_idxPos _ _))
    · have hpair : (toCSPerm w (idxPos i), toCSPerm w (idxNeg i)) =
          (idxNeg (w.absPerm i), idxPos (w.absPerm i)) := by
        simp [toCSPerm_apply, hneg]
      rw [hpair] at hw hnotu
      exact ⟨(mem_invSet_toCSPerm_idxNeg_idxPos_self w _).mp hw,
        fun hu ↦ hnotu ((mem_invSet_toCSPerm_idxNeg_idxPos_self u _).mpr hu)⟩
  · intro i₁ _ i₂ _ heq
    exact w.absPerm.injective heq
  · intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hwj, hnotuj⟩
    have hw_neg : w⁻¹.isNeg j = true :=
      (PermB.entry_lt_zero_iff w⁻¹ j).mp (mem_shortInvSetB.mp hwj)
    let i : Fin n := w.absPerm⁻¹ j
    have hi_abs : w.absPerm i = j := w.absPerm.apply_symm_apply j
    have hi_neg : w.isNeg i = true := by simpa [i] using hw_neg
    refine ⟨i, ?_, hi_abs⟩
    rw [← mem_invSet_toCSPerm_idxNeg_idxPos_self, map_mul, map_inv, mem_invSet_inv_mul_iff h]
    have hpair : (toCSPerm w (idxPos i), toCSPerm w (idxNeg i)) = (idxNeg j, idxPos j) := by
      simp [toCSPerm_apply, hi_neg, hi_abs]
    rw [hpair, Finset.mem_sdiff]
    exact ⟨(mem_invSet_toCSPerm_idxNeg_idxPos_self w j).mpr hwj,
      fun hu ↦ hnotuj ((mem_invSet_toCSPerm_idxNeg_idxPos_self u j).mp hu)⟩

/-- **Length complementarity along `Λ_w^op ≅ Λ_{w⁻¹}`**: `ℓ_B(w⁻¹ * u) = ℓ_B(w) - ℓ_B(u)`. -/
public theorem lengthB_inv_mul_of_weakLEB {u w : PermB n} (h : u ≤ᴮ w) :
    lengthB (w⁻¹ * u) = lengthB w - lengthB u := by
  have h1 := length_toCSPerm_add_short (w⁻¹ * u)
  have h2 := length_toCSPerm_add_short w
  have h3 := length_toCSPerm_add_short u
  have hlen : length (toCSPerm (w⁻¹ * u)) = length (toCSPerm w) - length (toCSPerm u) := by
    rw [map_mul, map_inv]
    exact length_inv_mul_of_weakLE h
  have hshort := card_shortInvSetB_inv_mul_of_weakLEB h
  have hlen_le : length (toCSPerm u) ≤ length (toCSPerm w) := length_mono h
  have hshort_le : (shortInvSetB u).card ≤ (shortInvSetB w).card :=
    Finset.card_le_card (weakLEB_iff_rootInvSetB.mp h).1
  omega

/-- Inversion preserves Type-`B` Coxeter length: `ℓ_B(w⁻¹) = ℓ_B(w)`. -/
public theorem lengthB_inv (w : PermB n) : lengthB w⁻¹ = lengthB w := by
  have h := lengthB_inv_mul_of_weakLEB (one_weakLEB w)
  simpa [lengthB_one] using h

/-- Complement length formula: `ℓ_B(w₀^B * w) = n² - ℓ_B(w)`. -/
public theorem lengthB_w0B_mul (w : PermB n) : lengthB (PermB.w0B * w) = n ^ 2 - lengthB w := by
  have h := lengthB_inv_mul_of_weakLEB (weakLEB_w0B w)
  simpa [PermB.w0B_inv, lengthB_w0B] using h

public theorem lengthB_le_sq (w : PermB n) : lengthB w ≤ n ^ 2 := by
  simpa [lengthB_w0B] using lengthB_mono (weakLEB_w0B w)

/-- Multiplication by `w₀^B` reverses weak order: `w₀^B * u ≤ᴮ w₀^B * w ↔ w ≤ᴮ u`. -/
public theorem w0B_mul_weakLEB_iff {u w : PermB n} :
    PermB.w0B * u ≤ᴮ PermB.w0B * w ↔ w ≤ᴮ u := by
  change toCSPerm (PermB.w0B * u) ≤ᵂ toCSPerm (PermB.w0B * w) ↔ toCSPerm w ≤ᵂ toCSPerm u
  rw [PermB.w0B_mul_comm u, PermB.w0B_mul_comm w, map_mul, map_mul, toCSPerm_w0B]
  exact mul_reversePerm_weakLE_iff

/-! ## Lower/upper intervals and rank generating functions in `B_n` -/

/-- Lower weak Bruhat interval `Λ_w = [1, w]_R ⊆ B_n`. -/
public noncomputable def lowerIntervalB (w : PermB n) : Finset (PermB n) := by
  classical
  exact Finset.univ.filter fun u ↦ u ≤ᴮ w

/-- Upper weak Bruhat interval `V_w = [w, w₀^B]_R ⊆ B_n`. -/
public noncomputable def upperIntervalB (w : PermB n) : Finset (PermB n) := by
  classical
  exact Finset.univ.filter fun u ↦ w ≤ᴮ u

public lemma mem_lowerIntervalB {u w : PermB n} : u ∈ lowerIntervalB w ↔ u ≤ᴮ w := by
  simp [lowerIntervalB]

public lemma mem_upperIntervalB {u w : PermB n} : u ∈ upperIntervalB w ↔ w ≤ᴮ u := by
  simp [upperIntervalB]

/-- Rank generating function `F(Λ_w, q) = ∑_{u ≤ᴮ w} q^{ℓ_B(u)}`. -/
public noncomputable def rankGenLowerB (w : PermB n) : Polynomial ℤ :=
  ∑ u ∈ lowerIntervalB w, Polynomial.X ^ lengthB u

/-- Shifted rank generating function `F(V_w, q) = ∑_{w ≤ᴮ u} q^{ℓ_B(u) - ℓ_B(w)}`. -/
public noncomputable def rankGenUpperB (w : PermB n) : Polynomial ℤ :=
  ∑ u ∈ upperIntervalB w, Polynomial.X ^ (lengthB u - lengthB w)

/-- Type-`B` Poincaré polynomial `W_{B_n}(q) = ∏_{i=1}^n [2i]_q`. -/
public noncomputable def poincareB : ℕ → Polynomial ℤ
  | 0 => 1
  | m + 1 => poincareB m * qInt (2 * (m + 1))

public lemma coeff_rankGenLowerB (w : PermB n) (k : ℕ) :
    (rankGenLowerB w).coeff k = ((lowerIntervalB w).filter fun u ↦ lengthB u = k).card := by
  classical
  rw [rankGenLowerB, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← Finset.sum_filter (p := fun u ↦ k = lengthB u)]
  have hfilter : (lowerIntervalB w).filter (fun u ↦ k = lengthB u) =
      (lowerIntervalB w).filter (fun u ↦ lengthB u = k) := by
    ext u; simp [eq_comm]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]

public lemma natDegree_rankGenLowerB (w : PermB n) :
    (rankGenLowerB w).natDegree = lengthB w := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_rankGenLowerB]
    suffices h : (lowerIntervalB w).filter (fun u ↦ lengthB u = k) = ∅ by simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro u hu hlen
    have hle := lengthB_mono (mem_lowerIntervalB.mp hu)
    omega
  · rw [coeff_rankGenLowerB]
    have hmem : w ∈ (lowerIntervalB w).filter (fun u ↦ lengthB u = lengthB w) := by
      simp [mem_lowerIntervalB, weakLEB_refl]
    have hpos : 0 < ((lowerIntervalB w).filter (fun u ↦ lengthB u = lengthB w)).card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    omega

public lemma monic_rankGenLowerB (w : PermB n) : (rankGenLowerB w).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_rankGenLowerB, coeff_rankGenLowerB]
  have hsing : (lowerIntervalB w).filter (fun u ↦ lengthB u = lengthB w) = {w} := by
    ext u
    simp only [Finset.mem_filter, mem_lowerIntervalB, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hlen⟩
      exact eq_of_weakLEB_of_lengthB_eq hle hlen
    · rintro rfl
      exact ⟨weakLEB_refl u, rfl⟩
  simp [hsing]

public lemma rankGenLowerB_ne_zero (w : PermB n) : rankGenLowerB w ≠ 0 :=
  (monic_rankGenLowerB w).ne_zero

public lemma nonnegPoly_rankGenLowerB (w : PermB n) : NonnegPoly (rankGenLowerB w) := by
  intro k
  rw [coeff_rankGenLowerB]
  exact Nat.cast_nonneg _

public lemma eval_one_rankGenLowerB (w : PermB n) :
    (rankGenLowerB w).eval 1 = ((lowerIntervalB w).card : ℤ) := by
  simp [rankGenLowerB, Polynomial.eval_finsetSum]

@[simp] public lemma rankGenLowerB_one : rankGenLowerB (1 : PermB n) = 1 := by
  have h : lowerIntervalB (1 : PermB n) = {1} := by
    ext u
    simp only [mem_lowerIntervalB, Finset.mem_singleton]
    constructor
    · intro hu; exact weakLEB_antisymm hu (one_weakLEB u)
    · rintro rfl; exact weakLEB_refl 1
  simp [rankGenLowerB, h]

private lemma eq_ofPerm_of_shortInvSetB_empty {u : PermB n} (h : shortInvSetB u = ∅) :
    u = PermB.ofPerm u.absPerm := by
  apply PermB.ext
  · rfl
  · funext i
    by_contra hne
    have htrue : u.isNeg i = true := by cases hu' : u.isNeg i <;> simp_all [PermB.ofPerm]
    have hmem : u.absPerm i ∈ shortInvSetB u :=
      mem_shortInvSetB.mpr ((PermB.entry_lt_zero_iff u⁻¹ _).mpr (by simp [htrue]))
    simp [h] at hmem

/-- Embedding `S_n ↪ B_n` preserves lower weak Bruhat intervals and rank generating functions. -/
public theorem rankGenLowerB_ofPerm (π : Perm (Fin n)) :
    rankGenLowerB (PermB.ofPerm π) = rankGenLower π := by
  unfold rankGenLowerB rankGenLower
  refine Finset.sum_bij (fun u _ ↦ u.absPerm) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_lowerIntervalB, weakLEB_iff_rootInvSetB] at hu
    have hshort : shortInvSetB u = ∅ :=
      Finset.subset_empty.mp (shortInvSetB_ofPerm π ▸ hu.1)
    have hu_eq : u = PermB.ofPerm u.absPerm := eq_ofPerm_of_shortInvSetB_empty hshort
    rw [mem_lowerInterval]
    have hdiff := hu.2.1
    rw [hu_eq, diffInvSetB_ofPerm, diffInvSetB_ofPerm] at hdiff
    exact hdiff
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_lowerIntervalB, weakLEB_iff_rootInvSetB] at hu₁ hu₂
    have h1 := eq_ofPerm_of_shortInvSetB_empty (Finset.subset_empty.mp (shortInvSetB_ofPerm π ▸ hu₁.1))
    have h2 := eq_ofPerm_of_shortInvSetB_empty (Finset.subset_empty.mp (shortInvSetB_ofPerm π ▸ hu₂.1))
    rw [h1, h2, heq]
  · intro σ hσ
    refine ⟨PermB.ofPerm σ, ?_, rfl⟩
    rw [mem_lowerIntervalB, weakLEB_iff_rootInvSetB, shortInvSetB_ofPerm, shortInvSetB_ofPerm,
      diffInvSetB_ofPerm, diffInvSetB_ofPerm, sumInvSetB_ofPerm, sumInvSetB_ofPerm]
    exact ⟨Finset.Subset.rfl, mem_lowerInterval.mp hσ, Finset.Subset.rfl⟩
  · intro u hu
    rw [mem_lowerIntervalB, weakLEB_iff_rootInvSetB] at hu
    have hu_eq := eq_ofPerm_of_shortInvSetB_empty
      (Finset.subset_empty.mp (shortInvSetB_ofPerm π ▸ hu.1))
    conv_lhs => rw [hu_eq, lengthB_ofPerm]

/-- **Canonical Type-`B` reversal identity**: `(F(Λ_w, q)).reverse = F(Λ_{w⁻¹}, q)`. -/
public theorem rankGenLowerB_reverse (w : PermB n) :
    (rankGenLowerB w).reverse = rankGenLowerB w⁻¹ := by
  ext k
  rw [coeff_reverse, natDegree_rankGenLowerB]
  by_cases hk : k ≤ lengthB w
  · rw [revAt_le hk, coeff_rankGenLowerB, coeff_rankGenLowerB]
    congr 1
    refine Finset.card_bij (fun u _ ↦ w⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, mem_lowerIntervalB] at hu ⊢
      refine ⟨inv_mul_weakLEB_inv hu.1, ?_⟩
      rw [lengthB_inv_mul_of_weakLEB hu.1, hu.2]
      omega
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      simp only [Finset.mem_filter, mem_lowerIntervalB] at hv
      have hv' : w * v ≤ᴮ w := by
        simpa using inv_mul_weakLEB_inv hv.1
      refine ⟨w * v, ?_, by simp⟩
      simp only [Finset.mem_filter, mem_lowerIntervalB]
      refine ⟨hv', ?_⟩
      have hlen : lengthB (w * v) = lengthB w⁻¹ - lengthB v := by
        simpa using lengthB_inv_mul_of_weakLEB hv.1
      rw [hlen, lengthB_inv, hv.2]
  · have hgt : lengthB w < k := Nat.lt_of_not_le hk
    rw [revAt_eq_self_of_lt hgt]
    have h1 : (rankGenLowerB w).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLowerB]; exact hgt)
    have h2 : (rankGenLowerB w⁻¹).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLowerB, lengthB_inv]; exact hgt)
    rw [h1, h2]

/-- **Upper/lower interval duality in Type `B_n`**:
`F(V_w, q) = (F(Λ_{w₀^B * w}, q)).reverse = F(Λ_{w₀^B * w⁻¹}, q)`. -/
public theorem rankGenUpperB_eq_reverse_w0B_mul (w : PermB n) :
    rankGenUpperB w = (rankGenLowerB (PermB.w0B * w)).reverse := by
  ext k
  rw [coeff_reverse, natDegree_rankGenLowerB]
  have hcoeffU : (rankGenUpperB w).coeff k =
      ((upperIntervalB w).filter fun u ↦ lengthB u - lengthB w = k).card := by
    classical
    rw [rankGenUpperB, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [← Finset.sum_filter (p := fun u ↦ k = lengthB u - lengthB w)]
    have hfilter : (upperIntervalB w).filter (fun u ↦ k = lengthB u - lengthB w) =
        (upperIntervalB w).filter (fun u ↦ lengthB u - lengthB w = k) := by
      ext u; simp [eq_comm]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcoeffU]
  by_cases hk : k ≤ lengthB (PermB.w0B * w)
  · rw [revAt_le hk, coeff_rankGenLowerB]
    congr 1
    refine Finset.card_bij (fun u _ ↦ PermB.w0B * u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, mem_upperIntervalB, mem_lowerIntervalB] at hu ⊢
      refine ⟨w0B_mul_weakLEB_iff.mpr hu.1, ?_⟩
      have h1 := lengthB_w0B_mul u
      have h2 := lengthB_w0B_mul w
      have h3 := lengthB_mono hu.1
      have h4 := lengthB_le_sq u
      omega
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      simp only [Finset.mem_filter, mem_lowerIntervalB] at hv
      refine ⟨PermB.w0B * v, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, mem_upperIntervalB]
      have hvw : w ≤ᴮ PermB.w0B * v := by
        rw [← w0B_mul_weakLEB_iff]
        simpa [← mul_assoc] using hv.1
      refine ⟨hvw, ?_⟩
      have h1 := lengthB_w0B_mul v
      have h2 := lengthB_w0B_mul w
      have h3 := lengthB_le_sq v
      have h4 := lengthB_le_sq w
      omega
  · have hgt : lengthB (PermB.w0B * w) < k := Nat.lt_of_not_le hk
    rw [revAt_eq_self_of_lt hgt]
    have hR : (rankGenLowerB (PermB.w0B * w)).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rankGenLowerB]; exact hgt)
    rw [hR]
    suffices hemp : (upperIntervalB w).filter (fun u ↦ lengthB u - lengthB w = k) = ∅ by
      simp [hemp]
    rw [Finset.filter_eq_empty_iff]
    intro u _ hsub
    have h1 := lengthB_w0B_mul w
    have h2 := lengthB_le_sq u
    omega

public theorem rankGenUpperB_eq_rankGenLowerB_w0B_mul_inv (w : PermB n) :
    rankGenUpperB w = rankGenLowerB (PermB.w0B * w⁻¹) := by
  rw [rankGenUpperB_eq_reverse_w0B_mul, rankGenLowerB_reverse, mul_inv_rev, PermB.w0B_inv,
    PermB.w0B_mul_comm]

/-! ## Type-`B` hierarchy predicates and universal inclusion chain -/

/-- `w ∈ B_n` splits `W_{B_n}(q)`: `F(Λ_w, q) * F(V_w, q) = W_{B_n}(q)`. -/
public def SplitsB (w : PermB n) : Prop :=
  rankGenLowerB w * rankGenUpperB w = poincareB n

/-- Problem `26_B(b)`: `F(Λ_w, q) ∣ W_{B_n}(q)` in `ℤ[X]`. -/
public def DividesPoincareB (w : PermB n) : Prop :=
  rankGenLowerB w ∣ poincareB n

/-- Problem `26_B(a)`: `Λ_w` is rank-symmetric (`F(Λ_w, q)` is palindromic). -/
public def IsRankSymmetricB (w : PermB n) : Prop :=
  PalindromicPoly (rankGenLowerB w)

/-- Stronger unimodality property in `B_n`: `F(Λ_w, q)` is symmetric and unimodal. -/
public def IsRankSymmetricUnimodalB (w : PermB n) : Prop :=
  SymmetricUnimodalPoly (rankGenLowerB w)

/-- Exact reformulation of Problem `26_B(a)`:
`IsRankSymmetricB w ↔ F(Λ_w, q) = F(Λ_{w⁻¹}, q)`. -/
public theorem isRankSymmetricB_iff_rankGenLowerB_inv (w : PermB n) :
    IsRankSymmetricB w ↔ rankGenLowerB w = rankGenLowerB w⁻¹ := by
  rw [IsRankSymmetricB, palindromicPoly_iff_reverse, rankGenLowerB_reverse, eq_comm]

/-- Every involution in `B_n` (`w⁻¹ = w`) is rank-symmetric. -/
public theorem isRankSymmetricB_of_inv_eq {w : PermB n} (h : w⁻¹ = w) :
    IsRankSymmetricB w := by
  rw [isRankSymmetricB_iff_rankGenLowerB_inv, h]

public lemma monic_poincareB (n : ℕ) : (poincareB n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_one
  | succ m ih => exact ih.mul (monic_qInt (by omega))

public lemma isCyclotomicProduct_poincareB (n : ℕ) : IsCyclotomicProduct (poincareB n) := by
  induction n with
  | zero => exact isCyclotomicProduct_one
  | succ m ih => exact isCyclotomicProduct_mul ih (isCyclotomicProduct_qInt (by omega))

public lemma dividesPoincareB_of_splitsB {w : PermB n} (h : SplitsB w) : DividesPoincareB w :=
  ⟨rankGenUpperB w, h.symm⟩

public theorem isCyclotomicProduct_of_dividesPoincareB {w : PermB n} (h : DividesPoincareB w) :
    IsCyclotomicProduct (rankGenLowerB w) :=
  isCyclotomicProduct_of_dvd_of_monic (monic_rankGenLowerB w) h (isCyclotomicProduct_poincareB n)

public theorem isRankSymmetricB_of_isCyclotomicProduct {w : PermB n}
    (h : IsCyclotomicProduct (rankGenLowerB w)) : IsRankSymmetricB w :=
  palindromicPoly_of_isCyclotomicProduct h

/-- **Universal Type-`B` Inclusion Chain**:
`SplitsB w → DividesPoincareB w → IsCyclotomicProduct (rankGenLowerB w) → IsRankSymmetricB w`. -/
public theorem hierarchyB_inclusions (w : PermB n) :
    (SplitsB w → DividesPoincareB w) ∧
    (DividesPoincareB w → IsCyclotomicProduct (rankGenLowerB w)) ∧
    (IsCyclotomicProduct (rankGenLowerB w) → IsRankSymmetricB w) :=
  ⟨dividesPoincareB_of_splitsB,
   isCyclotomicProduct_of_dividesPoincareB,
   isRankSymmetricB_of_isCyclotomicProduct⟩

/-! ## Type-`B` simple reflections, descents, and 1st-order necessary condition -/

/-- Simple reflection `s₀` in `B_n` (negates position `0`), defined when `0 < n`. -/
public def s0B (_hn : 0 < n) : PermB n :=
  ⟨1, fun i ↦ decide (i.val = 0)⟩

/-- Type-`A` simple reflection `s_{i+1}` in `B_n` swapping positions `i` and `i+1`. -/
public def sAdjB (i : Fin n) (hi : i.val + 1 < n) : PermB n :=
  PermB.ofPerm (adjacentTransposition i hi)

public lemma s0B_inv (hn : 0 < n) : (s0B hn)⁻¹ = s0B hn := by
  ext i <;> simp [s0B]

public lemma shortInvSetB_s0B (hn : 0 < n) : shortInvSetB (s0B hn) = {⟨0, hn⟩} := by
  ext i
  rw [mem_shortInvSetB, s0B_inv, PermB.entry_lt_zero_iff, Finset.mem_singleton]
  simp only [s0B, decide_eq_true_eq, Fin.ext_iff]

public lemma diffInvSetB_s0B (hn : 0 < n) : diffInvSetB (s0B hn) = ∅ := by
  ext ⟨i, j⟩
  rw [mem_diffInvSetB_mk, s0B_inv]
  simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hlt
  have hj : j.val ≠ 0 := by rw [Fin.lt_def] at hlt; omega
  simp only [PermB.entry, s0B, Perm.one_apply, hj, decide_false, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

public lemma sumInvSetB_s0B (hn : 0 < n) : sumInvSetB (s0B hn) = ∅ := by
  ext ⟨i, j⟩
  rw [mem_sumInvSetB_mk, s0B_inv]
  simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
  intro hlt
  have hj : j.val ≠ 0 := by rw [Fin.lt_def] at hlt; omega
  simp only [PermB.entry, s0B, Perm.one_apply, hj, decide_false, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

public lemma lengthB_s0B (hn : 0 < n) : lengthB (s0B hn) = 1 := by
  simp [lengthB, shortInvSetB_s0B, diffInvSetB_s0B, sumInvSetB_s0B]

public lemma s0B_weakLEB_iff (hn : 0 < n) (w : PermB n) :
    s0B hn ≤ᴮ w ↔ w⁻¹.entry ⟨0, hn⟩ < 0 := by
  rw [weakLEB_iff_rootInvSetB, shortInvSetB_s0B, diffInvSetB_s0B, sumInvSetB_s0B]
  simp [mem_shortInvSetB]

public lemma invSet_adjacentTransposition (i : Fin n) (hi : i.val + 1 < n) :
    invSet (adjacentTransposition i hi) = {(i, ⟨i.val + 1, hi⟩)} := by
  ext ⟨a, b⟩
  simp only [mem_invSet_mk, Finset.mem_singleton, Prod.mk.injEq, adjacentTransposition]
  have hsymm : (Equiv.swap i ⟨i.val + 1, hi⟩).symm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
    Equiv.symm_swap _ _
  rw [hsymm]
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  change (a < b ∧ Equiv.swap i i1 b < Equiv.swap i i1 a) ↔ a = i ∧ b = i1
  constructor
  · rintro ⟨hab, hswap⟩
    have habv : a.val < b.val := hab
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = i1
      · exact ⟨rfl, hb⟩
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hb] at hswap
        have hlt : b.val < i1.val := hswap
        have hne : b.val ≠ a.val + 1 := fun h ↦ hb (Fin.ext h)
        have hi1 : i1.val = a.val + 1 := rfl
        omega
    · by_cases ha2 : a = i1
      · subst ha2
        have hbi : b ≠ i := fun h ↦ by
          have : i1.val = i.val + 1 := rfl
          rw [h] at habv; omega
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi (ne_of_gt hab)] at hswap
        have hlt : b.val < i.val := hswap
        have hi1 : i1.val = i.val + 1 := rfl
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha ha2] at hswap
        by_cases hb : b = i
        · subst hb
          rw [Equiv.swap_apply_left] at hswap
          have hlt : i1.val < a.val := hswap
          have hi1 : i1.val = b.val + 1 := rfl
          omega
        · by_cases hb2 : b = i1
          · subst hb2
            rw [Equiv.swap_apply_right] at hswap
            have hlt : i.val < a.val := hswap
            have hi1 : i1.val = i.val + 1 := rfl
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hb hb2] at hswap
            exact absurd hswap (lt_asymm hab)
  · rintro ⟨rfl, rfl⟩
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨by rw [Fin.lt_def]; simp [i1], by rw [Fin.lt_def]; simp [i1]⟩

public lemma lengthB_sAdjB (i : Fin n) (hi : i.val + 1 < n) : lengthB (sAdjB i hi) = 1 := by
  rw [sAdjB, lengthB_ofPerm, length, invSet_adjacentTransposition, Finset.card_singleton]

public lemma diffInvSetB_sAdjB (i : Fin n) (hi : i.val + 1 < n) :
    diffInvSetB (sAdjB i hi) = {(i, ⟨i.val + 1, hi⟩)} := by
  rw [sAdjB, diffInvSetB_ofPerm, invSet_adjacentTransposition]

public lemma sAdjB_weakLEB_iff (i : Fin n) (hi : i.val + 1 < n) (w : PermB n) :
    sAdjB i hi ≤ᴮ w ↔ w⁻¹.entry ⟨i.val + 1, hi⟩ < w⁻¹.entry i := by
  rw [weakLEB_iff_rootInvSetB, sAdjB, shortInvSetB_ofPerm, sumInvSetB_ofPerm,
    diffInvSetB_ofPerm, invSet_adjacentTransposition]
  simp only [Finset.empty_subset, Finset.singleton_subset_iff, true_and, and_true,
    mem_diffInvSetB_mk]
  have hlt : i < ⟨i.val + 1, hi⟩ := by rw [Fin.lt_def]; simp
  simp [hlt]

/-- Type-`B` descent count of `w`: `1` if `w(0) < 0` plus `#{i | w(i+1) < w(i)}`. -/
public def desB (w : PermB n) : ℕ :=
  (if h : 0 < n then if w.entry ⟨0, h⟩ < 0 then 1 else 0 else 0) +
    ((Finset.univ : Finset (Fin n)).filter fun i ↦
      ∃ hi : i.val + 1 < n, w.entry ⟨i.val + 1, hi⟩ < w.entry i).card

/-- Every length-1 element of `B_n` is either `s₀` or `s_{i+1}`. -/
public lemma eq_s0B_or_sAdjB_of_lengthB_eq_one {u : PermB n} (hu : lengthB u = 1) :
    (∃ hn : 0 < n, u = s0B hn) ∨ (∃ i : Fin n, ∃ hi : i.val + 1 < n, u = sAdjB i hi) := by
  unfold lengthB at hu
  by_cases hshort : (shortInvSetB u).card = 1
  · have hdiff0 : (diffInvSetB u).card = 0 := by omega
    have hsum0 : (sumInvSetB u).card = 0 := by omega
    rw [Finset.card_eq_zero] at hdiff0 hsum0
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hshort
    have hk_neg : u⁻¹.entry k < 0 := mem_shortInvSetB.mp (by rw [hk]; simp)
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hk0 : k.val = 0 := by
      by_contra hne
      let z : Fin n := ⟨0, hn⟩
      have h0lt : z < k := by rw [Fin.lt_def]; dsimp only [z]; omega
      have h0_pos : 0 < u⁻¹.entry z := by
        have hnot : z ∉ shortInvSetB u := by
          rw [hk, Finset.mem_singleton]; intro h; exact hne (congrArg Fin.val h).symm
        rw [mem_shortInvSetB, not_lt] at hnot
        have hne0 := u⁻¹.entry_ne_zero z
        omega
      have hmem : (z, k) ∈ diffInvSetB u :=
        mem_diffInvSetB_mk.mpr ⟨h0lt, by omega⟩
      simp [hdiff0] at hmem
    left
    refine ⟨hn, ?_⟩
    apply weakLEB_antisymm
    · rw [weakLEB_iff_rootInvSetB, shortInvSetB_s0B, diffInvSetB_s0B, sumInvSetB_s0B, hk, hdiff0,
        hsum0]
      refine ⟨?_, Finset.Subset.rfl, Finset.Subset.rfl⟩
      have : k = ⟨0, hn⟩ := Fin.ext hk0
      simp [this]
    · rw [s0B_weakLEB_iff]
      have : k = ⟨0, hn⟩ := Fin.ext hk0
      rwa [← this]
  · have hshort0 : (shortInvSetB u).card = 0 := by omega
    rw [Finset.card_eq_zero] at hshort0
    have hneg_all : ∀ i : Fin n, 0 < u⁻¹.entry i := fun i ↦ by
      have hnot : i ∉ shortInvSetB u := by simp [hshort0]
      rw [mem_shortInvSetB, not_lt] at hnot
      have := u⁻¹.entry_ne_zero i
      omega
    have hsum0 : sumInvSetB u = ∅ := by
      ext ⟨a, b⟩
      rw [mem_sumInvSetB_mk]
      simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _; have := hneg_all a; have := hneg_all b; omega
    have hdiff1 : (diffInvSetB u).card = 1 := by rw [hsum0, Finset.card_empty] at hu; omega
    obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_eq_one.mp hdiff1
    have hij_mem : (i, j) ∈ diffInvSetB u := by rw [hij]; simp
    rcases mem_diffInvSetB_mk.mp hij_mem with ⟨hlt, hgt⟩
    have hltv : i.val < j.val := hlt
    have hj_eq : j.val = i.val + 1 := by
      by_contra hne
      have hmid_lt : i.val + 1 < n := by omega
      let m : Fin n := ⟨i.val + 1, hmid_lt⟩
      have him : i < m := by rw [Fin.lt_def]; dsimp only [m]; omega
      have hmj : m < j := by rw [Fin.lt_def]; dsimp only [m]; omega
      by_cases h1 : u⁻¹.entry m < u⁻¹.entry i
      · have hm : (i, m) ∈ diffInvSetB u := mem_diffInvSetB_mk.mpr ⟨him, h1⟩
        rw [hij, Finset.mem_singleton] at hm
        exact ne_of_lt hmj (congrArg Prod.snd hm)
      · have h2 : u⁻¹.entry j < u⁻¹.entry m := by omega
        have hm : (m, j) ∈ diffInvSetB u := mem_diffInvSetB_mk.mpr ⟨hmj, h2⟩
        rw [hij, Finset.mem_singleton] at hm
        exact ne_of_lt him (congrArg Prod.fst hm).symm
    right
    have hi : i.val + 1 < n := by omega
    refine ⟨i, hi, ?_⟩
    have hj_fin : j = ⟨i.val + 1, hi⟩ := Fin.ext hj_eq
    subst hj_fin
    apply weakLEB_antisymm
    · rw [weakLEB_iff_rootInvSetB, hshort0, hij, hsum0, diffInvSetB_sAdjB, sAdjB,
        shortInvSetB_ofPerm, sumInvSetB_ofPerm]
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
    · exact (sAdjB_weakLEB_iff i hi u).mpr hgt

/-- Exact linear-term formula in Type `B_n`: `[q^1] F(Λ_w, q) = desB(w⁻¹)`. -/
public theorem coeff_one_rankGenLowerB (w : PermB n) :
    (rankGenLowerB w).coeff 1 = (desB w⁻¹ : ℤ) := by
  classical
  rw [coeff_rankGenLowerB]
  congr 1
  let S := (lowerIntervalB w).filter fun u ↦ lengthB u = 1
  let A := (Finset.univ : Finset (Fin n)).filter fun i ↦
    ∃ hi : i.val + 1 < n, w⁻¹.entry ⟨i.val + 1, hi⟩ < w⁻¹.entry i
  let SA : Finset (PermB n) := A.attach.image fun x ↦
    sAdjB x.1 (Finset.mem_filter.mp x.2).2.choose
  have hSA_card : SA.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨i₁, h1⟩ ⟨i₂, h2⟩ heq
      dsimp only at heq
      have h1' := (Finset.mem_filter.mp h1).2.choose
      have h2' := (Finset.mem_filter.mp h2).2.choose
      have hset : ({(i₁, (⟨i₁.val + 1, h1'⟩ : Fin n))} : Finset (Fin n × Fin n)) =
          {(i₂, (⟨i₂.val + 1, h2'⟩ : Fin n))} := by
        rw [← diffInvSetB_sAdjB i₁ h1', ← diffInvSetB_sAdjB i₂ h2', heq]
      have hp := Finset.singleton_injective hset
      exact Subtype.ext (Prod.mk.inj hp).1
  have hSA_sub : SA ⊆ S := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨i, hi⟩, _, rfl⟩
    have hspec := (Finset.mem_filter.mp hi).2.choose_spec
    simp only [S, Finset.mem_filter, mem_lowerIntervalB]
    exact ⟨(sAdjB_weakLEB_iff i _ w).mpr hspec, lengthB_sAdjB i _⟩
  unfold desB
  change S.card = (if h : 0 < n then if w⁻¹.entry ⟨0, h⟩ < 0 then 1 else 0 else 0) + A.card
  by_cases hn : 0 < n
  · by_cases h0 : w⁻¹.entry ⟨0, hn⟩ < 0
    · have hs0_mem : s0B hn ∈ S := by
        simp only [S, Finset.mem_filter, mem_lowerIntervalB]
        exact ⟨(s0B_weakLEB_iff hn w).mpr h0, lengthB_s0B hn⟩
      have hs0_not : s0B hn ∉ SA := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨i, hi⟩, _, heq⟩
        dsimp only at heq
        have h1 := congrArg shortInvSetB heq
        rw [sAdjB, shortInvSetB_ofPerm, shortInvSetB_s0B] at h1
        exact Finset.singleton_ne_empty _ h1.symm
      have hSeq : S = insert (s0B hn) SA := by
        ext u
        simp only [Finset.mem_insert]
        constructor
        · intro hu
          have hlen : lengthB u = 1 := (Finset.mem_filter.mp hu).2
          have hle : u ≤ᴮ w := mem_lowerIntervalB.mp (Finset.mem_filter.mp hu).1
          rcases eq_s0B_or_sAdjB_of_lengthB_eq_one hlen with ⟨_, rfl⟩ | ⟨i, hi, rfl⟩
          · left; rfl
          · right
            have hmemA : i ∈ A := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hi, (sAdjB_weakLEB_iff i hi w).mp hle⟩
            exact Finset.mem_image.mpr ⟨⟨i, hmemA⟩, Finset.mem_attach _ _, rfl⟩
        · rintro (rfl | hu)
          · exact hs0_mem
          · exact hSA_sub hu
      rw [hSeq, Finset.card_insert_of_notMem hs0_not, hSA_card]
      simp [hn, h0]
      omega
    · have hSeq : S = SA := by
        ext u
        constructor
        · intro hu
          have hlen : lengthB u = 1 := (Finset.mem_filter.mp hu).2
          have hle : u ≤ᴮ w := mem_lowerIntervalB.mp (Finset.mem_filter.mp hu).1
          rcases eq_s0B_or_sAdjB_of_lengthB_eq_one hlen with ⟨_, rfl⟩ | ⟨i, hi, rfl⟩
          · exact absurd ((s0B_weakLEB_iff hn w).mp hle) h0
          · have hmemA : i ∈ A := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hi, (sAdjB_weakLEB_iff i hi w).mp hle⟩
            exact Finset.mem_image.mpr ⟨⟨i, hmemA⟩, Finset.mem_attach _ _, rfl⟩
        · exact fun hu ↦ hSA_sub hu
      rw [hSeq, hSA_card]
      simp [hn, h0]
  · have hSeq : S = SA := by
      ext u
      constructor
      · intro hu
        rcases eq_s0B_or_sAdjB_of_lengthB_eq_one (Finset.mem_filter.mp hu).2 with
          ⟨hn', _⟩ | ⟨i, _, _⟩
        · exact absurd hn' hn
        · exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hn
      · exact fun hu ↦ hSA_sub hu
    rw [hSeq, hSA_card]
    simp [hn]

/-- **1st-order necessary condition for Problem `26_B(a)`**:
every rank-symmetric element `w ∈ B_n` satisfies `desB w = desB w⁻¹`. -/
public theorem desB_eq_desB_inv_of_isRankSymmetricB {w : PermB n} (h : IsRankSymmetricB w) :
    desB w = desB w⁻¹ := by
  have heq := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1)
    ((isRankSymmetricB_iff_rankGenLowerB_inv w).mp h)
  rw [coeff_one_rankGenLowerB, coeff_one_rankGenLowerB, inv_inv] at heq
  exact Int.ofNat.inj heq.symm

end WeakBruhat
