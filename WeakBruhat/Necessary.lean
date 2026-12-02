/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.RankGen

/-!
# Exact low-degree coefficient formulas and necessary conditions for rank symmetry

This file establishes exact closed-form combinatorial formulas for the degree-1 and degree-2
coefficients of `F(Λ_π, q)` (and, via `rankGenLower_reverse`, for degrees `ℓ(π) - 1` and
`ℓ(π) - 2`):

* `coeff_rankGenLower_one`: `[q^1] F(Λ_π, q) = valDescentCount π = posDescentCount π⁻¹`.
* `coeff_rankGenLower_two`:
  $$[q^2] F(\Lambda_\pi, q) = \binom{\mathrm{valDescentCount}(\pi)}{2} + \mathrm{valInv2Count}(\pi).$$
* **First-order necessary condition** (`posDescentCount_eq_inv_of_isRankSymmetric`):
  `IsRankSymmetric π → posDescentCount π = posDescentCount π⁻¹`.
* **Second-order necessary condition** (`posInv2Count_eq_inv_of_isRankSymmetric`):
  `IsRankSymmetric π → posInv2Count π = posInv2Count π⁻¹`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-! ## Local descent and distance-2 inversion statistics -/

/-- Value-descent set: indices `i` with `i + 1 < n` and `(i, i + 1) ∈ invSet π`
(equivalently `π⁻¹(i + 1) < π⁻¹(i)`). -/
public noncomputable def valDescentSet (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ hi : i.val + 1 < n, (i, ⟨i.val + 1, hi⟩) ∈ invSet π

/-- Number of value descents of `π` (= position descents of `π⁻¹`). -/
public noncomputable def valDescentCount (π : Perm (Fin n)) : ℕ :=
  (valDescentSet π).card

/-- Number of position descents `|{i | π(i + 1) < π(i)}|`. -/
public noncomputable def posDescentCount (π : Perm (Fin n)) : ℕ :=
  valDescentCount π⁻¹

/-- Set of distance-2 value inversions: `i` with `i + 2 < n` and `(i, i + 2) ∈ invSet π`. -/
public noncomputable def valInv2Set (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ hi : i.val + 2 < n, (i, ⟨i.val + 2, hi⟩) ∈ invSet π

/-- Number of distance-2 value inversions `|{i | π⁻¹(i + 2) < π⁻¹(i)}|`. -/
public noncomputable def valInv2Count (π : Perm (Fin n)) : ℕ :=
  (valInv2Set π).card

/-- Number of distance-2 position inversions `|{i | π(i + 2) < π(i)}|`. -/
public noncomputable def posInv2Count (π : Perm (Fin n)) : ℕ :=
  valInv2Count π⁻¹

public lemma posDescentCount_eq (π : Perm (Fin n)) :
    posDescentCount π =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ hi : i.val + 1 < n, π ⟨i.val + 1, hi⟩ < π i).card := by
  unfold posDescentCount valDescentCount valDescentSet
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_invSet_mk, perm_inv_symm_apply]
  constructor
  · rintro ⟨hi, _, hlt⟩; exact ⟨hi, hlt⟩
  · rintro ⟨hi, hlt⟩; exact ⟨hi, Fin.lt_def.mpr (by simp), hlt⟩

public lemma posInv2Count_eq (π : Perm (Fin n)) :
    posInv2Count π =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ hi : i.val + 2 < n, π ⟨i.val + 2, hi⟩ < π i).card := by
  unfold posInv2Count valInv2Count valInv2Set
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_invSet_mk, perm_inv_symm_apply]
  constructor
  · rintro ⟨hi, _, hlt⟩; exact ⟨hi, hlt⟩
  · rintro ⟨hi, hlt⟩; exact ⟨hi, Fin.lt_def.mpr (by simp), hlt⟩

/-! ## Inversion sets of length-1 and length-2 permutations -/

/-- Any intermediate element `a < c < b` splits an inversion `(a, b)` into at least one
additional inversion `(a, c)` or `(c, b)`. -/
public lemma exists_inv_of_between {u : Perm (Fin n)} {a b c : Fin n}
    (hab : (a, b) ∈ invSet u) (hac : a < c) (hcb : c < b) :
    (a, c) ∈ invSet u ∨ (c, b) ∈ invSet u := by
  have hba : u.symm b < u.symm a := (mem_invSet_mk.mp hab).2
  rcases lt_or_gt_of_ne (u.symm.injective.ne (ne_of_lt hac)) with h1 | h1
  · right
    exact mem_invSet_mk.mpr ⟨hcb, lt_trans hba h1⟩
  · left
    exact mem_invSet_mk.mpr ⟨hac, h1⟩

public lemma invSet_swap_adj (i : Fin n) (hi : i.val + 1 < n) :
    invSet (Equiv.swap i ⟨i.val + 1, hi⟩) = {(i, ⟨i.val + 1, hi⟩)} := by
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  have hne : i1 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
  have hval (x : Fin n) : (Equiv.swap i i1).symm x =
      if x = i then i1 else if x = i1 then i else x := by
    rw [Equiv.symm_swap]
    by_cases hxi : x = i
    · simp only [hxi, ↓reduceIte, Equiv.swap_apply_left]
    · by_cases hxi1 : x = i1
      · simp only [hxi1, hne, ↓reduceIte, Equiv.swap_apply_right]
      · simp only [hxi, hxi1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxi hxi1]
  ext ⟨a, b⟩
  simp only [mem_invSet_mk, Finset.mem_singleton, Prod.mk.injEq]
  change (a.val < b.val ∧ ((Equiv.swap i i1).symm b).val < ((Equiv.swap i i1).symm a).val) ↔ _
  rw [hval a, hval b]
  constructor
  · rintro ⟨hab, hinv⟩
    by_cases ha : a = i
    · simp only [ha, ↓reduceIte] at hinv
      by_cases hb : b = i
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · by_cases hb1 : b = i1
        · exact ⟨ha, hb1⟩
        · simp only [hb, hb1, ↓reduceIte] at hinv
          have := congrArg Fin.val ha; dsimp [i1] at hinv
          have : b.val ≠ i.val + 1 := fun h ↦ hb1 (Fin.ext h)
          omega
    · by_cases ha1 : a = i1
      · simp only [ha1, hne, ↓reduceIte] at hinv
        have := congrArg Fin.val ha1; dsimp [i1] at this
        by_cases hb : b = i
        · have := congrArg Fin.val hb; omega
        · by_cases hb1 : b = i1
          · have := congrArg Fin.val hb1; dsimp [i1] at this; omega
          · simp only [hb, hb1, ↓reduceIte] at hinv; omega
      · simp only [ha, ha1, ↓reduceIte] at hinv
        by_cases hb : b = i
        · simp only [hb, ↓reduceIte] at hinv; have := congrArg Fin.val hb; dsimp [i1] at hinv; omega
        · by_cases hb1 : b = i1
          · simp only [hb1, hne, ↓reduceIte] at hinv
            have := congrArg Fin.val hb1; dsimp [i1] at this
            have : a.val ≠ i.val := fun h ↦ ha (Fin.ext h); omega
          · simp only [hb, hb1, ↓reduceIte] at hinv; omega
  · rintro ⟨ha, hb⟩
    have hb' : b = i1 := hb
    rw [ha, hb']
    simp only [↓reduceIte, hne]
    dsimp [i1]; omega

public lemma invSet_comm_swaps {i j : Fin n} (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hij : i.val + 2 ≤ j.val) :
    invSet (Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap j ⟨j.val + 1, hj⟩) =
      {(i, ⟨i.val + 1, hi⟩), (j, ⟨j.val + 1, hj⟩)} := by
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  let j1 : Fin n := ⟨j.val + 1, hj⟩
  let u := Equiv.swap i i1 * Equiv.swap j j1
  have hne_ii1 : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
  have hne_ij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have hne_ij1 : i ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hne_i1j : i1 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
  have hne_i1j1 : i1 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, j1] at this; omega
  have hne_jj1 : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hval (x : Fin n) : u.symm x =
      if x = i then i1 else if x = i1 then i else if x = j then j1 else if x = j1 then j else x := by
    change Equiv.swap j j1 (Equiv.swap i i1 x) = _
    by_cases hxi : x = i
    · simp only [↓reduceIte, hxi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_i1j hne_i1j1]
    · simp only [hxi, ↓reduceIte]
      by_cases hxi1 : x = i1
      · simp only [↓reduceIte, hxi1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ij hne_ij1]
      · simp only [hxi1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxi hxi1]
        by_cases hxj : x = j
        · simp only [↓reduceIte, hxj, Equiv.swap_apply_left]
        · simp only [hxj, ↓reduceIte]
          by_cases hxj1 : x = j1
          · simp only [↓reduceIte, hxj1, Equiv.swap_apply_right]
          · simp only [hxj1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxj hxj1]
  ext ⟨a, b⟩
  simp only [mem_invSet_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  change (a.val < b.val ∧ (u.symm b).val < (u.symm a).val) ↔ _
  rw [hval a, hval b]
  constructor
  · rintro ⟨hab, hinv⟩
    by_cases ha : a = i
    · simp only [ha, ↓reduceIte] at hinv
      by_cases hb : b = i
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · simp only [hb, ↓reduceIte] at hinv
        by_cases hb1 : b = i1
        · exact Or.inl ⟨ha, hb1⟩
        · simp only [hb1, ↓reduceIte] at hinv
          by_cases hbj : b = j
          · simp only [hbj, ↓reduceIte] at hinv; dsimp [i1, j1] at hinv; omega
          · simp only [hbj, ↓reduceIte] at hinv
            by_cases hbj1 : b = j1
            · simp only [hbj1, ↓reduceIte] at hinv; dsimp [i1] at hinv; omega
            · simp only [hbj1, ↓reduceIte] at hinv
              have := congrArg Fin.val ha; dsimp [i1] at hinv
              have : b.val ≠ i.val + 1 := fun h ↦ hb1 (Fin.ext h)
              omega
    · simp only [ha, ↓reduceIte] at hinv
      by_cases ha1 : a = i1
      · simp only [ha1, ↓reduceIte] at hinv
        have ha_val : a.val = i.val + 1 := congrArg Fin.val ha1
        by_cases hb : b = i
        · have := congrArg Fin.val hb; omega
        · simp only [hb, ↓reduceIte] at hinv
          by_cases hb1 : b = i1
          · have := congrArg Fin.val hb1; dsimp [i1] at this; omega
          · simp only [hb1, ↓reduceIte] at hinv
            by_cases hbj : b = j
            · simp only [hbj, ↓reduceIte] at hinv; dsimp [j1] at hinv; omega
            · simp only [hbj, ↓reduceIte] at hinv
              by_cases hbj1 : b = j1
              · simp only [hbj1, ↓reduceIte] at hinv; omega
              · simp only [hbj1, ↓reduceIte] at hinv; omega
      · simp only [ha1, ↓reduceIte] at hinv
        by_cases haj : a = j
        · simp only [haj, ↓reduceIte] at hinv
          have ha_val : a.val = j.val := congrArg Fin.val haj
          by_cases hb : b = i
          · have := congrArg Fin.val hb; omega
          · simp only [hb, ↓reduceIte] at hinv
            by_cases hb1 : b = i1
            · have := congrArg Fin.val hb1; dsimp [i1] at this; omega
            · simp only [hb1, ↓reduceIte] at hinv
              by_cases hbj : b = j
              · have := congrArg Fin.val hbj; omega
              · simp only [hbj, ↓reduceIte] at hinv
                by_cases hbj1 : b = j1
                · exact Or.inr ⟨haj, hbj1⟩
                · simp only [hbj1, ↓reduceIte] at hinv; dsimp [j1] at hinv
                  have : b.val ≠ j.val + 1 := fun h ↦ hbj1 (Fin.ext h)
                  omega
        · simp only [haj, ↓reduceIte] at hinv
          by_cases haj1 : a = j1
          · simp only [haj1, ↓reduceIte] at hinv
            have ha_val : a.val = j.val + 1 := congrArg Fin.val haj1
            by_cases hb : b = i
            · have := congrArg Fin.val hb; omega
            · simp only [hb, ↓reduceIte] at hinv
              by_cases hb1 : b = i1
              · have := congrArg Fin.val hb1; dsimp [i1] at this; omega
              · simp only [hb1, ↓reduceIte] at hinv
                by_cases hbj : b = j
                · have := congrArg Fin.val hbj; omega
                · simp only [hbj, ↓reduceIte] at hinv
                  by_cases hbj1 : b = j1
                  · have := congrArg Fin.val hbj1; dsimp [j1] at this; omega
                  · simp only [hbj1, ↓reduceIte] at hinv; omega
          · simp only [haj1, ↓reduceIte] at hinv
            by_cases hb : b = i
            · simp only [hb, ↓reduceIte] at hinv; have := congrArg Fin.val hb; dsimp [i1] at hinv; omega
            · simp only [hb, ↓reduceIte] at hinv
              by_cases hb1 : b = i1
              · simp only [hb1, ↓reduceIte] at hinv; have := congrArg Fin.val hb1; dsimp [i1] at this
                have : a.val ≠ i.val := fun h ↦ ha (Fin.ext h); omega
              · simp only [hb1, ↓reduceIte] at hinv
                by_cases hbj : b = j
                · simp only [hbj, ↓reduceIte] at hinv; have := congrArg Fin.val hbj; dsimp [j1] at hinv; omega
                · simp only [hbj, ↓reduceIte] at hinv
                  by_cases hbj1 : b = j1
                  · simp only [hbj1, ↓reduceIte] at hinv; have := congrArg Fin.val hbj1; dsimp [j1] at this
                    have : a.val ≠ j.val := fun h ↦ haj (Fin.ext h); omega
                  · simp only [hbj1, ↓reduceIte] at hinv; omega
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have hb' : b = i1 := hb
      rw [ha, hb']; simp only [↓reduceIte, hne_ii1.symm]; dsimp [i1]; omega
    · have hb' : b = j1 := hb
      rw [ha, hb']; simp only [↓reduceIte, hne_ij.symm, hne_i1j.symm, hne_ij1.symm, hne_i1j1.symm,
        hne_jj1.symm]; dsimp [j1]; omega

public lemma invSet_three_cycle_left {i : Fin n} (hi : i.val + 2 < n) :
    invSet (Equiv.swap i ⟨i.val + 1, by omega⟩ *
      Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩) =
      {(i, ⟨i.val + 1, by omega⟩), (i, ⟨i.val + 2, hi⟩)} := by
  let a : Fin n := i
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let c : Fin n := ⟨i.val + 2, hi⟩
  let u := Equiv.swap a b * Equiv.swap b c
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hval (x : Fin n) : u.symm x =
      if x = a then c else if x = b then a else if x = c then b else x := by
    change Equiv.swap b c (Equiv.swap a b x) = _
    by_cases hxa : x = a
    · simp only [↓reduceIte, hxa, Equiv.swap_apply_left]
    · simp only [hxa, ↓reduceIte]
      by_cases hxb : x = b
      · simp only [↓reduceIte, hxb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac]
      · simp only [hxb, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases hxc : x = c
        · simp only [↓reduceIte, hxc, Equiv.swap_apply_right]
        · simp only [hxc, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxb hxc]
  ext ⟨x, y⟩
  simp only [mem_invSet_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  change (x.val < y.val ∧ (u.symm y).val < (u.symm x).val) ↔ _
  rw [hval x, hval y]
  constructor
  · rintro ⟨hxy, hinv⟩
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte] at hinv
      by_cases hya : y = a
      · have := congrArg Fin.val hxa; have := congrArg Fin.val hya; omega
      · simp only [hya, ↓reduceIte] at hinv
        by_cases hyb : y = b
        · exact Or.inl ⟨hxa, hyb⟩
        · simp only [hyb, ↓reduceIte] at hinv
          by_cases hyc : y = c
          · exact Or.inr ⟨hxa, hyc⟩
          · simp only [hyc, ↓reduceIte] at hinv
            have := congrArg Fin.val hxa; dsimp [a, c] at this hinv
            have h1 : y.val ≠ i.val + 1 := fun h ↦ hyb (Fin.ext h)
            have h2 : y.val ≠ i.val + 2 := fun h ↦ hyc (Fin.ext h)
            omega
    · simp only [hxa, ↓reduceIte] at hinv
      by_cases hxb : x = b
      · simp only [hxb, ↓reduceIte] at hinv
        have hxv := congrArg Fin.val hxb; dsimp [b] at hxv
        by_cases hya : y = a
        · have := congrArg Fin.val hya; dsimp [a] at this; omega
        · simp only [hya, ↓reduceIte] at hinv
          by_cases hyb : y = b
          · have := congrArg Fin.val hyb; dsimp [b] at this; omega
          · simp only [hyb, ↓reduceIte] at hinv
            by_cases hyc : y = c
            · simp only [hyc, ↓reduceIte] at hinv; dsimp [a, b] at hinv; omega
            · simp only [hyc, ↓reduceIte] at hinv; dsimp [a] at hinv; omega
      · simp only [hxb, ↓reduceIte] at hinv
        by_cases hxc : x = c
        · simp only [hxc, ↓reduceIte] at hinv
          have hxv := congrArg Fin.val hxc; dsimp [c] at hxv
          by_cases hya : y = a
          · have := congrArg Fin.val hya; dsimp [a] at this; omega
          · simp only [hya, ↓reduceIte] at hinv
            by_cases hyb : y = b
            · have := congrArg Fin.val hyb; dsimp [b] at this; omega
            · simp only [hyb, ↓reduceIte] at hinv
              by_cases hyc : y = c
              · have := congrArg Fin.val hyc; dsimp [c] at this; omega
              · simp only [hyc, ↓reduceIte] at hinv; dsimp [b] at hinv; omega
        · simp only [hxc, ↓reduceIte] at hinv
          by_cases hya : y = a
          · simp only [hya, ↓reduceIte] at hinv; have := congrArg Fin.val hya; dsimp [a, c] at this hinv; omega
          · simp only [hya, ↓reduceIte] at hinv
            by_cases hyb : y = b
            · simp only [hyb, ↓reduceIte] at hinv; have := congrArg Fin.val hyb; dsimp [a, b] at this hinv
              have : x.val ≠ i.val := fun h ↦ hxa (Fin.ext h); omega
            · simp only [hyb, ↓reduceIte] at hinv
              by_cases hyc : y = c
              · simp only [hyc, ↓reduceIte] at hinv; have := congrArg Fin.val hyc; dsimp [b, c] at this hinv
                have h1 : x.val ≠ i.val := fun h ↦ hxa (Fin.ext h)
                have h2 : x.val ≠ i.val + 1 := fun h ↦ hxb (Fin.ext h)
                omega
              · simp only [hyc, ↓reduceIte] at hinv; omega
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · have hx' : x = a := hx; have hy' : y = b := hy
      rw [hx', hy']; simp only [↓reduceIte, hab.symm]; dsimp [a, b, c]; omega
    · have hx' : x = a := hx; have hy' : y = c := hy
      rw [hx', hy']; simp only [↓reduceIte, hac.symm, hbc.symm]; dsimp [a, b, c]; omega

public lemma invSet_three_cycle_right {i : Fin n} (hi : i.val + 2 < n) :
    invSet (Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ *
      Equiv.swap i ⟨i.val + 1, by omega⟩) =
      {(⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩), (i, ⟨i.val + 2, hi⟩)} := by
  let a : Fin n := i
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let c : Fin n := ⟨i.val + 2, hi⟩
  let u := Equiv.swap b c * Equiv.swap a b
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hval (x : Fin n) : u.symm x =
      if x = a then b else if x = b then c else if x = c then a else x := by
    change Equiv.swap a b (Equiv.swap b c x) = _
    by_cases hxa : x = a
    · simp only [↓reduceIte, hxa, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · simp only [hxa, ↓reduceIte]
      by_cases hxb : x = b
      · simp only [↓reduceIte, hxb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp only [hxb, ↓reduceIte]
        by_cases hxc : x = c
        · simp only [↓reduceIte, hxc, Equiv.swap_apply_right]
        · simp only [hxc, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  ext ⟨x, y⟩
  simp only [mem_invSet_mk, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  change (x.val < y.val ∧ (u.symm y).val < (u.symm x).val) ↔ _
  rw [hval x, hval y]
  constructor
  · rintro ⟨hxy, hinv⟩
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte] at hinv
      by_cases hya : y = a
      · have := congrArg Fin.val hxa; have := congrArg Fin.val hya; omega
      · simp only [hya, ↓reduceIte] at hinv
        by_cases hyb : y = b
        · simp only [hyb, ↓reduceIte] at hinv; dsimp [b, c] at hinv; omega
        · simp only [hyb, ↓reduceIte] at hinv
          by_cases hyc : y = c
          · exact Or.inr ⟨hxa, hyc⟩
          · simp only [hyc, ↓reduceIte] at hinv
            have := congrArg Fin.val hxa; dsimp [a, b] at this hinv
            have : y.val ≠ i.val + 1 := fun h ↦ hyb (Fin.ext h)
            omega
    · simp only [hxa, ↓reduceIte] at hinv
      by_cases hxb : x = b
      · simp only [hxb, ↓reduceIte] at hinv
        have hxv := congrArg Fin.val hxb; dsimp [b] at hxv
        by_cases hya : y = a
        · have := congrArg Fin.val hya; dsimp [a] at this; omega
        · simp only [hya, ↓reduceIte] at hinv
          by_cases hyb : y = b
          · have := congrArg Fin.val hyb; dsimp [b] at this; omega
          · simp only [hyb, ↓reduceIte] at hinv
            by_cases hyc : y = c
            · exact Or.inl ⟨hxb, hyc⟩
            · simp only [hyc, ↓reduceIte] at hinv; dsimp [c] at hinv
              have : y.val ≠ i.val + 2 := fun h ↦ hyc (Fin.ext h); omega
      · simp only [hxb, ↓reduceIte] at hinv
        by_cases hxc : x = c
        · simp only [hxc, ↓reduceIte] at hinv
          have hxv := congrArg Fin.val hxc; dsimp [c] at hxv
          by_cases hya : y = a
          · have := congrArg Fin.val hya; dsimp [a] at this; omega
          · simp only [hya, ↓reduceIte] at hinv
            by_cases hyb : y = b
            · have := congrArg Fin.val hyb; dsimp [b] at this; omega
            · simp only [hyb, ↓reduceIte] at hinv
              by_cases hyc : y = c
              · have := congrArg Fin.val hyc; dsimp [c] at this; omega
              · simp only [hyc, ↓reduceIte] at hinv; dsimp [a] at hinv; omega
        · simp only [hxc, ↓reduceIte] at hinv
          by_cases hya : y = a
          · simp only [hya, ↓reduceIte] at hinv; have := congrArg Fin.val hya; dsimp [a, b] at this hinv; omega
          · simp only [hya, ↓reduceIte] at hinv
            by_cases hyb : y = b
            · simp only [hyb, ↓reduceIte] at hinv; have := congrArg Fin.val hyb; dsimp [b, c] at this hinv; omega
            · simp only [hyb, ↓reduceIte] at hinv
              by_cases hyc : y = c
              · simp only [hyc, ↓reduceIte] at hinv; have := congrArg Fin.val hyc; dsimp [a, c] at this hinv
                have h1 : x.val ≠ i.val := fun h ↦ hxa (Fin.ext h)
                have h2 : x.val ≠ i.val + 1 := fun h ↦ hxb (Fin.ext h)
                omega
              · simp only [hyc, ↓reduceIte] at hinv; omega
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · have hx' : x = b := hx; have hy' : y = c := hy
      rw [hx', hy']; simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm]; dsimp [a, b, c]; omega
    · have hx' : x = a := hx; have hy' : y = c := hy
      rw [hx', hy']; simp only [↓reduceIte, hac.symm, hbc.symm]; dsimp [a, b, c]; omega

/-! ## Exact degree-1 coefficient formula `[q^1] F(Λ_π, q) = valDescentCount π` -/

public lemma exists_swap_adj_of_length_eq_one {u : Perm (Fin n)} (hu : length u = 1) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), u = Equiv.swap i ⟨i.val + 1, hi⟩ := by
  rcases Finset.card_eq_one.mp hu with ⟨⟨a, b⟩, hinv⟩
  have hab : (a, b) ∈ invSet u := by rw [hinv]; exact Finset.mem_singleton_self _
  have hlt : a.val < b.val := (mem_invSet_mk.mp hab).1
  have hdiff : b.val = a.val + 1 := by
    by_contra hne
    have hgt : a.val + 1 < b.val := by omega
    let c : Fin n := ⟨a.val + 1, lt_trans hgt b.isLt⟩
    have hac : a < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hcb : c < b := Fin.lt_def.mpr hgt
    rcases exists_inv_of_between hab hac hcb with h1 | h2
    · rw [hinv, Finset.mem_singleton, Prod.mk.injEq] at h1
      have := congrArg Fin.val h1.2; dsimp [c] at this; omega
    · rw [hinv, Finset.mem_singleton, Prod.mk.injEq] at h2
      have := congrArg Fin.val h2.1; dsimp [c] at this; omega
  have hi : a.val + 1 < n := by omega
  have hb : b = ⟨a.val + 1, hi⟩ := Fin.ext hdiff
  subst hb
  refine ⟨a, hi, invSet_inj ?_⟩
  rw [hinv, invSet_swap_adj a hi]

/-- **Exact degree-1 formula**: `[q^1] F(Λ_π, q) = valDescentCount π`. -/
public theorem coeff_rankGenLower_one (π : Perm (Fin n)) :
    (rankGenLower π).coeff 1 = valDescentCount π := by
  rw [coeff_rankGenLower]
  congr 1
  unfold valDescentCount
  symm
  refine Finset.card_bij
    (fun i hi ↦ Equiv.swap i ⟨i.val + 1, (Finset.mem_filter.mp hi).2.choose⟩) ?_ ?_ ?_
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have h1 : (i, ⟨i.val + 1, hmem.choose⟩) ∈ invSet π := hmem.choose_spec
    rw [Finset.mem_filter, mem_lowerInterval]
    refine ⟨?_, ?_⟩
    · rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]
      exact h1
    · rw [length, invSet_swap_adj, Finset.card_singleton]
  · intro i₁ hi₁ i₂ hi₂ heq
    have hinv := congrArg invSet heq
    rw [invSet_swap_adj, invSet_swap_adj, Finset.singleton_inj] at hinv
    exact congrArg Prod.fst hinv
  · intro u hu
    rw [Finset.mem_filter, mem_lowerInterval] at hu
    rcases exists_swap_adj_of_length_eq_one hu.2 with ⟨i, hi, hu_eq⟩
    have hmem : (i, ⟨i.val + 1, hi⟩) ∈ invSet π := by
      have hsub : invSet (Equiv.swap i ⟨i.val + 1, hi⟩) ⊆ invSet π := hu_eq ▸ hu.1
      rw [invSet_swap_adj] at hsub
      exact Finset.singleton_subset_iff.mp hsub
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, hmem⟩⟩, hu_eq.symm⟩

/-- **First-order necessary condition for Problem 26(a)**:
if `Λ_π` is rank-symmetric, then `posDescentCount π = posDescentCount π⁻¹`. -/
public theorem posDescentCount_eq_inv_of_isRankSymmetric {π : Perm (Fin n)}
    (h : IsRankSymmetric π) : posDescentCount π = posDescentCount π⁻¹ := by
  have heq := (isRankSymmetric_iff_rankGenLower_inv π).mp h
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq
  rw [coeff_rankGenLower_one, coeff_rankGenLower_one] at h1
  have h2 : valDescentCount π = valDescentCount π⁻¹ := Int.ofNat.inj h1
  unfold posDescentCount
  rw [inv_inv, h2]

/-! ## Exact degree-2 coefficient formula `[q^2] F(Λ_π, q) = C(d, 2) + valInv2Count π` -/

/-- Number of strictly increasing pairs in a `Finset (Fin n)` equals `S.card.choose 2`. -/
public lemma card_lt_pairs_finset (S : Finset (Fin n)) :
    ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card = S.card.choose 2 := by
  let Plt := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let Pgt := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  let Pdiag := (S ×ˢ S).filter fun p ↦ p.1 = p.2
  have hswap : Pgt.card = Plt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hdiag : Pdiag.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have hb₁ : a₁ = b₁ := (Finset.mem_filter.mp h₁).2
      have hb₂ : a₂ = b₂ := (Finset.mem_filter.mp h₂).2
      exact Prod.ext heq (hb₁.symm.trans (heq.trans hb₂))
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hpart : S ×ˢ S = Plt ∪ Pgt ∪ Pdiag := by
    ext ⟨a, b⟩
    simp only [Plt, Pgt, Pdiag, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl (Or.inr ⟨h, h1⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (Plt ∪ Pgt) Pdiag := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact ne_of_lt (Finset.mem_filter.mp h1).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp h1).2 heq
  have htotal : S.card * S.card = Plt.card + Plt.card + S.card := by
    calc S.card * S.card = (S ×ˢ S).card := (Finset.card_product S S).symm
      _ = Plt.card + Pgt.card + Pdiag.card := by
          rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      _ = Plt.card + Plt.card + S.card := by rw [hswap, hdiag]
  have hch := Nat.choose_two_right S.card
  -- `S.card * (S.card - 1) = 2 * Plt.card`
  cases hc : S.card with
  | zero =>
    rw [hc] at htotal
    change Plt.card = Nat.choose 0 2
    simp only [Nat.choose]
    omega
  | succ k =>
    rw [hc] at htotal hch
    have hmul : (k + 1) * k = 2 * Plt.card := by
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
    change Plt.card = (k + 1).choose 2
    rw [hch, Nat.add_sub_cancel, hmul, Nat.mul_div_right _ (by omega)]

/-- Classification of all permutations of Coxeter length 2 into three disjoint types:
1. Commuting non-adjacent transpositions `s_i s_j` (`i + 2 ≤ j`),
2. Left 3-cycle `s_i s_{i+1}` (inversions `{(i, i+1), (i, i+2)}`),
3. Right 3-cycle `s_{i+1} s_i` (inversions `{(i+1, i+2), (i, i+2)}`). -/
public lemma length_eq_two_classification {u : Perm (Fin n)} (hu : length u = 2) :
    (∃ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        i.val + 2 ≤ j.val ∧ u = Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap j ⟨j.val + 1, hj⟩) ∨
    (∃ (i : Fin n) (hi : i.val + 2 < n),
        u = Equiv.swap i ⟨i.val + 1, by omega⟩ * Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩) ∨
    (∃ (i : Fin n) (hi : i.val + 2 < n),
        u = Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ * Equiv.swap i ⟨i.val + 1, by omega⟩) := by
  have hdist_le : ∀ {a b : Fin n}, (a, b) ∈ invSet u → b.val ≤ a.val + 2 := by
    intro a b hab
    by_contra hgt
    have hlt : a.val + 2 < b.val := by omega
    let c₁ : Fin n := ⟨a.val + 1, by omega⟩
    let c₂ : Fin n := ⟨a.val + 2, by omega⟩
    have hp1 : (a, c₁) ∈ invSet u ∨ (c₁, b) ∈ invSet u :=
      exists_inv_of_between hab (Fin.lt_def.mpr (by dsimp [c₁]; omega))
        (Fin.lt_def.mpr (by dsimp [c₁]; omega))
    have hp2 : (a, c₂) ∈ invSet u ∨ (c₂, b) ∈ invSet u :=
      exists_inv_of_between hab (Fin.lt_def.mpr (by dsimp [c₂]; omega))
        (Fin.lt_def.mpr (by dsimp [c₂]; omega))
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · have hsub : ({(a, b), (a, c₁), (a, c₂)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hcard : ({(a, b), (a, c₁), (a, c₂)} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [c₁, c₂] at this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [c₁] at this; omega,
            fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [c₂] at this; omega⟩
      have := Finset.card_le_card hsub; rw [hcard] at this; unfold length at hu; omega
    · have hsub : ({(a, b), (a, c₁), (c₂, b)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hcard : ({(a, b), (a, c₁), (c₂, b)} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₂] at this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [c₁] at this; omega,
            fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₂] at this; omega⟩
      have := Finset.card_le_card hsub; rw [hcard] at this; unfold length at hu; omega
    · have hsub : ({(a, b), (c₁, b), (a, c₂)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hcard : ({(a, b), (c₁, b), (a, c₂)} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₁] at this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₁] at this; omega,
            fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [c₂] at this; omega⟩
      have := Finset.card_le_card hsub; rw [hcard] at this; unfold length at hu; omega
    · have hsub : ({(a, b), (c₁, b), (c₂, b)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      have hcard : ({(a, b), (c₁, b), (c₂, b)} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₁, c₂] at this; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₁] at this; omega,
            fun h ↦ by have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [c₂] at this; omega⟩
      have := Finset.card_le_card hsub; rw [hcard] at this; unfold length at hu; omega
  by_cases hd2 : ∃ (i : Fin n) (hi : i.val + 2 < n), (i, ⟨i.val + 2, hi⟩) ∈ invSet u
  · rcases hd2 with ⟨i, hi, hmem⟩
    let i1 : Fin n := ⟨i.val + 1, by omega⟩
    let i2 : Fin n := ⟨i.val + 2, hi⟩
    have hlt1 : i < i1 := Fin.lt_def.mpr (by dsimp [i1]; omega)
    have hlt2 : i1 < i2 := Fin.lt_def.mpr (by dsimp [i1, i2]; omega)
    rcases exists_inv_of_between hmem hlt1 hlt2 with h1 | h2
    · right; left
      refine ⟨i, hi, invSet_inj ?_⟩
      rw [invSet_three_cycle_left hi]
      have hne : (i, i1) ≠ (i, i2) := fun h ↦ by
        have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp [i1, i2] at this; omega
      have hsub : ({(i, i1), (i, i2)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq hu)).symm
    · right; right
      refine ⟨i, hi, invSet_inj ?_⟩
      rw [invSet_three_cycle_right hi]
      have hne : (i1, i2) ≠ (i, i2) := fun h ↦ by
        have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp [i1] at this; omega
      have hsub : ({(i1, i2), (i, i2)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq hu)).symm
  · left
    rcases Finset.card_eq_two.mp hu with ⟨p, q, hpq, hinv⟩
    have hp_mem : p ∈ invSet u := by rw [hinv]; simp
    have hq_mem : q ∈ invSet u := by rw [hinv]; simp
    have hadj : ∀ r ∈ invSet u, r.2.val = r.1.val + 1 := by
      intro ⟨a, b⟩ hab
      have h1 : a.val < b.val := (mem_invSet_mk.mp hab).1
      have h2 : b.val ≤ a.val + 2 := hdist_le hab
      by_contra hne
      dsimp only at hne
      have h2eq : b.val = a.val + 2 := by omega
      have hi : a.val + 2 < n := by omega
      have hb : b = ⟨a.val + 2, hi⟩ := Fin.ext h2eq
      subst hb
      exact hd2 ⟨a, hi, hab⟩
    have hp_adj := hadj p hp_mem
    have hq_adj := hadj q hq_mem
    have hne_fst : p.1 ≠ q.1 := fun h ↦
      hpq (Prod.ext h (Fin.ext (by rw [hp_adj, hq_adj, h])))
    have hordered : ∃ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        i < j ∧ invSet u = {(i, ⟨i.val + 1, hi⟩), (j, ⟨j.val + 1, hj⟩)} := by
      rcases lt_or_gt_of_ne hne_fst with hlt | hgt
      · have hp1 : p.1.val + 1 < n := by omega
        have hq1 : q.1.val + 1 < n := by omega
        refine ⟨p.1, q.1, hp1, hq1, hlt, ?_⟩
        rw [hinv]
        congr 1
        · exact Prod.ext rfl (Fin.ext hp_adj)
        · congr 1; exact Prod.ext rfl (Fin.ext hq_adj)
      · have hq1 : q.1.val + 1 < n := by omega
        have hp1 : p.1.val + 1 < n := by omega
        refine ⟨q.1, p.1, hq1, hp1, hgt, ?_⟩
        rw [hinv, Finset.pair_comm]
        congr 1
        · exact Prod.ext rfl (Fin.ext hq_adj)
        · congr 1; exact Prod.ext rfl (Fin.ext hp_adj)
    rcases hordered with ⟨i, j, hi, hj, hij_lt, hset⟩
    have hij : i.val + 2 ≤ j.val := by
      by_contra hnot
      have hjval : j.val = i.val + 1 := by have : i.val < j.val := hij_lt; omega
      have hjeq : j = ⟨i.val + 1, hi⟩ := Fin.ext hjval
      have hi2 : i.val + 2 < n := by omega
      have h1 : (i, ⟨i.val + 1, hi⟩) ∈ invSet u := by rw [hset]; simp
      have h2 : (⟨i.val + 1, hi⟩, ⟨i.val + 2, hi2⟩) ∈ invSet u := by
        have hmem : (j, ⟨j.val + 1, hj⟩) ∈ invSet u := by rw [hset]; simp
        convert hmem using 1
        exact Prod.ext hjeq.symm (Fin.ext (by simp [hjval]))
      have h3 : (i, ⟨i.val + 2, hi2⟩) ∈ invSet u := by
        rw [mem_invSet_mk]
        exact ⟨Fin.lt_def.mpr (by simp), lt_trans (mem_invSet_mk.mp h2).2 (mem_invSet_mk.mp h1).2⟩
      exact hd2 ⟨i, hi2, h3⟩
    refine ⟨i, j, hi, hj, hij, invSet_inj ?_⟩
    rw [hset, invSet_comm_swaps hi hj hij]

/-- **Exact degree-2 formula**:
$$[q^2] F(\Lambda_\pi, q) = \binom{\mathrm{valDescentCount}(\pi)}{2} + \mathrm{valInv2Count}(\pi).$$ -/
public theorem coeff_rankGenLower_two (π : Perm (Fin n)) :
    (rankGenLower π).coeff 2 = (valDescentCount π).choose 2 + valInv2Count π := by
  classical
  rw [coeff_rankGenLower]
  norm_cast
  let L2 := (lowerInterval π).filter fun u ↦ length u = 2
  let S_comm := ((valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.1.val + 2 ≤ p.2.val)
  let S_left := (valInv2Set π).filter fun i ↦ i ∈ valDescentSet π
  let S_right := (valInv2Set π).filter fun i ↦
    ∃ hi : i.val + 1 < n, (⟨i.val + 1, hi⟩ : Fin n) ∈ valDescentSet π
  let S_adj321 := (valDescentSet π).filter fun i ↦
    ∃ hi : i.val + 1 < n, (⟨i.val + 1, hi⟩ : Fin n) ∈ valDescentSet π
  -- 1. `S_comm.card + S_adj321.card = (valDescentCount π).choose 2`.
  have hcard_choose : S_comm.card + S_adj321.card = (valDescentCount π).choose 2 := by
    let P_lt := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.1 < p.2
    have hPlt_card : P_lt.card = (valDescentCount π).choose 2 :=
      card_lt_pairs_finset (valDescentSet π)
    let P_adj := P_lt.filter fun p ↦ p.2.val = p.1.val + 1
    have hsplit : P_lt = S_comm ∪ P_adj := by
      ext ⟨a, b⟩
      simp only [P_lt, S_comm, P_adj, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hp, hlt⟩
        by_cases h1 : b.val = a.val + 1
        · exact Or.inr ⟨⟨hp, hlt⟩, h1⟩
        · exact Or.inl ⟨hp, by show a.val + 2 ≤ b.val; have : a.val < b.val := hlt; omega⟩
      · rintro (⟨hp, h2⟩ | ⟨⟨hp, hlt⟩, _⟩)
        · exact ⟨hp, Fin.lt_def.mpr (by omega)⟩
        · exact ⟨hp, hlt⟩
    have hdisj : Disjoint S_comm P_adj := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      have h1' : a.val + 2 ≤ b.val := (Finset.mem_filter.mp h1).2
      have h2' : b.val = a.val + 1 := (Finset.mem_filter.mp h2).2
      omega
    have hadj_eq : P_adj.card = S_adj321.card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.mp hab with ⟨hplt, hba⟩
        dsimp only at hba
        rcases Finset.mem_filter.mp hplt with ⟨hprod, _⟩
        rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
        have hi : a.val + 1 < n := by omega
        have hbeq : b = ⟨a.val + 1, hi⟩ := Fin.ext hba
        exact Finset.mem_filter.mpr ⟨ha, ⟨hi, hbeq ▸ hb⟩⟩
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have haeq : a₁ = a₂ := heq
        have hb₁ : b₁.val = a₁.val + 1 := (Finset.mem_filter.mp h₁).2
        have hb₂ : b₂.val = a₂.val + 1 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext haeq (Fin.ext (by rw [hb₁, hb₂, haeq]))
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiD, ⟨hinc, hi1D⟩⟩
        refine ⟨(i, ⟨i.val + 1, hinc⟩), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiD, hi1D⟩, Fin.lt_def.mpr (by simp)⟩, rfl⟩
    rw [← hPlt_card, hsplit, Finset.card_union_of_disjoint hdisj, hadj_eq]
  -- 2. `S_left.card + S_right.card = valInv2Count π + S_adj321.card`.
  have hcard_lr : S_left.card + S_right.card = valInv2Count π + S_adj321.card := by
    have hunion : S_left ∪ S_right = valInv2Set π := by
      ext i
      simp only [S_left, S_right, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases (Finset.mem_filter.mp h).2 with ⟨hi, hinv⟩
        let i1 : Fin n := ⟨i.val + 1, by omega⟩
        have hlt1 : i < i1 := Fin.lt_def.mpr (by dsimp [i1]; omega)
        have hlt2 : i1 < ⟨i.val + 2, hi⟩ := Fin.lt_def.mpr (by dsimp [i1]; omega)
        rcases exists_inv_of_between hinv hlt1 hlt2 with h1 | h2
        · left
          exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, h1⟩⟩⟩
        · right
          refine ⟨h, ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, ?_⟩⟩⟩⟩
          exact h2
    have hinter : S_left ∩ S_right = S_adj321 := by
      ext i
      simp only [S_left, S_right, S_adj321, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, ⟨hi1, h2⟩⟩
        rcases (Finset.mem_filter.mp h1).2 with ⟨_, hinv1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨hi2, hinv2⟩
        have hinv12 : (i, ⟨i.val + 2, by simpa using hi2⟩) ∈ invSet π := by
          rw [mem_invSet_mk]
          exact ⟨Fin.lt_def.mpr (by simp), lt_trans (mem_invSet_mk.mp hinv2).2 (mem_invSet_mk.mp hinv1).2⟩
        have hmem2 : i ∈ valInv2Set π :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simpa using hi2, hinv12⟩⟩
        exact ⟨⟨hmem2, h1⟩, ⟨hmem2, ⟨hi1, h2⟩⟩⟩
    have hinc := Finset.card_union_add_card_inter S_left S_right
    rw [hunion, hinter] at hinc
    exact hinc.symm
  -- 3. Partition `L2` into three disjoint subsets of sizes `S_comm.card`, `S_left.card`, `S_right.card`.
  let L2_comm := L2.filter fun u ↦ ¬ ∃ (i : Fin n) (hi : i.val + 2 < n), (i, ⟨i.val + 2, hi⟩) ∈ invSet u
  let L2_left := L2.filter fun u ↦
    ∃ (i : Fin n) (hi : i.val + 2 < n), (i, ⟨i.val + 2, hi⟩) ∈ invSet u ∧ (i, ⟨i.val + 1, by omega⟩) ∈ invSet u
  let L2_right := L2.filter fun u ↦
    ∃ (i : Fin n) (hi : i.val + 2 < n), (i, ⟨i.val + 2, hi⟩) ∈ invSet u ∧ (⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩) ∈ invSet u
  have hL2_part : L2 = L2_comm ∪ L2_left ∪ L2_right := by
    ext u
    simp only [L2_comm, L2_left, L2_right, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hlen : length u = 2 := (Finset.mem_filter.mp hu).2
      rcases length_eq_two_classification hlen with
        ⟨i, j, hi, hj, hij, hu_eq⟩ | ⟨i, hi, hu_eq⟩ | ⟨i, hi, hu_eq⟩
      · left; left
        refine ⟨hu, ?_⟩
        rintro ⟨k, hk, hmem⟩
        rw [hu_eq, invSet_comm_swaps hi hj hij, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> have := congrArg (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) h <;>
          simp at this <;> omega
      · left; right
        refine ⟨hu, ⟨i, hi, ?_, ?_⟩⟩ <;> rw [hu_eq, invSet_three_cycle_left hi] <;> simp
      · right
        refine ⟨hu, ⟨i, hi, ?_, ?_⟩⟩ <;> rw [hu_eq, invSet_three_cycle_right hi] <;> simp
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd_cl : Disjoint L2_comm L2_left := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases (Finset.mem_filter.mp h2).2 with ⟨i, hi, hinv, _⟩
    exact (Finset.mem_filter.mp h1).2 ⟨i, hi, hinv⟩
  have hd_clr : Disjoint (L2_comm ∪ L2_left) L2_right := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases (Finset.mem_filter.mp h2).2 with ⟨j, hj, hj2, hjr⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact (Finset.mem_filter.mp h1).2 ⟨j, hj, hj2⟩
    · rcases (Finset.mem_filter.mp h1).2 with ⟨i, hi, hi2, hil⟩
      have hlen : length u = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hsub : ({(i, ⟨i.val + 1, by omega⟩), (i, ⟨i.val + 2, hi⟩)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
      have hne : ((i, (⟨i.val + 1, by omega⟩ : Fin n)) : Fin n × Fin n) ≠ (i, ⟨i.val + 2, hi⟩) := by
        intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; simp at this
      have heq : invSet u = {(i, ⟨i.val + 1, by omega⟩), (i, ⟨i.val + 2, hi⟩)} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq hlen)).symm
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hjr hj2
      have hji : j.val = i.val := by
        rcases hj2 with h | h
        · have := congrArg (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) h; simp at this; omega
        · have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; exact this
      rcases hjr with h' | h' <;>
        have := congrArg (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) h' <;>
        simp at this <;> omega
  -- 4. Bijections for each of the three pieces!
  have hc_comm : L2_comm.card = S_comm.card := by
    symm
    refine Finset.card_bij
      (fun p hp ↦
        let h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2.choose
        let h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2.choose
        Equiv.swap p.1 ⟨p.1.val + 1, h1⟩ * Equiv.swap p.2 ⟨p.2.val + 1, h2⟩) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      have hij : i.val + 2 ≤ j.val := (Finset.mem_filter.mp hp).2
      have hi_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      have hj_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
      have hne : ((i, ⟨i.val + 1, hi_mem.choose⟩) : Fin n × Fin n) ≠ (j, ⟨j.val + 1, hj_mem.choose⟩) := by
        intro h; have : i.val = j.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; omega
      dsimp only [L2_comm, L2]
      rw [Finset.mem_filter, Finset.mem_filter, mem_lowerInterval, WeakLE, length,
        invSet_comm_swaps hi_mem.choose hj_mem.choose hij]
      refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro p hp'; simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        rcases hp' with rfl | rfl
        · exact hi_mem.choose_spec
        · exact hj_mem.choose_spec
      · rintro ⟨k, hk, hmem⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> have := congrArg (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) h <;>
          simp at this <;> omega
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      have hij₁ : i₁.val + 2 ≤ j₁.val := (Finset.mem_filter.mp hp₁).2
      have hij₂ : i₂.val + 2 ≤ j₂.val := (Finset.mem_filter.mp hp₂).2
      have hi₁ : i₁.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2.choose
      have hj₁ : j₁.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).2.choose
      have hi₂ : i₂.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2.choose
      have hj₂ : j₂.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).2.choose
      have hinv := congrArg invSet heq
      rw [invSet_comm_swaps hi₁ hj₁ hij₁, invSet_comm_swaps hi₂ hj₂ hij₂] at hinv
      have hmem1 : (i₁, (⟨i₁.val + 1, hi₁⟩ : Fin n)) ∈
          ({(i₂, (⟨i₂.val + 1, hi₂⟩ : Fin n)), (j₂, (⟨j₂.val + 1, hj₂⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      have hmem2 : (j₁, (⟨j₁.val + 1, hj₁⟩ : Fin n)) ∈
          ({(i₂, (⟨i₂.val + 1, hi₂⟩ : Fin n)), (j₂, (⟨j₂.val + 1, hj₂⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
      rcases hmem1 with ⟨hi, _⟩ | ⟨hi, _⟩ <;> rcases hmem2 with ⟨hj, _⟩ | ⟨hj, _⟩
      · have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj; omega
      · exact Prod.ext hi hj
      · have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj; omega
      · have h1 := congrArg Fin.val hi; have h2 := congrArg Fin.val hj; omega
    · intro u hu
      have hlen : length u = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hle : u ≤ᵂ π := mem_lowerInterval.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      have hno2 := (Finset.mem_filter.mp hu).2
      rcases length_eq_two_classification hlen with
        ⟨i, j, hi, hj, hij, hu_eq⟩ | ⟨i, hi, hu_eq⟩ | ⟨i, hi, hu_eq⟩
      · have hi_mem : (i, ⟨i.val + 1, hi⟩) ∈ invSet π :=
          hle (by rw [hu_eq, invSet_comm_swaps hi hj hij]; simp)
        have hj_mem : (j, ⟨j.val + 1, hj⟩) ∈ invSet π :=
          hle (by rw [hu_eq, invSet_comm_swaps hi hj hij]; simp)
        refine ⟨(i, j), ?_, hu_eq.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, hi_mem⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hj, hj_mem⟩⟩⟩, hij⟩
      · exact absurd ⟨i, hi, by rw [hu_eq, invSet_three_cycle_left hi]; simp⟩ hno2
      · exact absurd ⟨i, hi, by rw [hu_eq, invSet_three_cycle_right hi]; simp⟩ hno2
  have hc_left : L2_left.card = S_left.card := by
    symm
    refine Finset.card_bij
      (fun i hi ↦
        let h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.choose
        Equiv.swap i ⟨i.val + 1, by omega⟩ * Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, h2⟩)
      ?_ ?_ ?_
    · intro i hi
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h2_lt : i.val + 2 < n := h2.choose
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      have hne : ((i, ⟨i.val + 1, by omega⟩) : Fin n × Fin n) ≠ (i, ⟨i.val + 2, h2.choose⟩) := by
        intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; simp at this
      dsimp only [L2_left, L2]
      rw [Finset.mem_filter, Finset.mem_filter, mem_lowerInterval, WeakLE, length,
        invSet_three_cycle_left h2.choose]
      refine ⟨⟨?_, Finset.card_pair hne⟩, ⟨i, h2.choose, by simp, by simp⟩⟩
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h1.choose_spec
      · exact h2.choose_spec
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.val + 2 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2.choose
      have h2 : i₂.val + 2 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2.choose
      have hinv := congrArg invSet heq
      rw [invSet_three_cycle_left h1, invSet_three_cycle_left h2] at hinv
      have hmem : (i₁, (⟨i₁.val + 2, h1⟩ : Fin n)) ∈
          ({(i₂, (⟨i₂.val + 1, by omega⟩ : Fin n)), (i₂, (⟨i₂.val + 2, h2⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    · intro u hu
      have hlen : length u = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hle : u ≤ᵂ π := mem_lowerInterval.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, h2, h1⟩
      have hne : ((i, ⟨i.val + 1, by omega⟩) : Fin n × Fin n) ≠ (i, ⟨i.val + 2, hi⟩) := by
        intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; simp at this
      have hsub : ({(i, ⟨i.val + 1, by omega⟩), (i, ⟨i.val + 2, hi⟩)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
      have hu_eq : u = Equiv.swap i ⟨i.val + 1, by omega⟩ *
          Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ :=
        invSet_inj ((Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hne]; exact le_of_eq hlen)).symm.trans
          (invSet_three_cycle_left hi).symm)
      refine ⟨i, ?_, hu_eq.symm⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, hle h2⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, hle h1⟩⟩⟩
  have hc_right : L2_right.card = S_right.card := by
    symm
    refine Finset.card_bij
      (fun i hi ↦
        let h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.choose
        Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, h2⟩ * Equiv.swap i ⟨i.val + 1, by omega⟩)
      ?_ ?_ ?_
    · intro i hi
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, h1D⟩
      have h1 := (Finset.mem_filter.mp h1D).2
      have hne : ((⟨i.val + 1, by omega⟩, ⟨i.val + 2, h2.choose⟩) : Fin n × Fin n) ≠ (i, ⟨i.val + 2, h2.choose⟩) := by
        intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; simp at this
      dsimp only [L2_right, L2]
      rw [Finset.mem_filter, Finset.mem_filter, mem_lowerInterval, WeakLE, length,
        invSet_three_cycle_right h2.choose]
      refine ⟨⟨?_, Finset.card_pair hne⟩, ⟨i, h2.choose, by simp, by simp⟩⟩
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h1.choose_spec
      · exact h2.choose_spec
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.val + 2 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2.choose
      have h2 : i₂.val + 2 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2.choose
      have hinv := congrArg invSet heq
      rw [invSet_three_cycle_right h1, invSet_three_cycle_right h2] at hinv
      have hmem : (i₁, (⟨i₁.val + 2, h1⟩ : Fin n)) ∈
          ({(⟨i₂.val + 1, by omega⟩, (⟨i₂.val + 2, h2⟩ : Fin n)), (i₂, (⟨i₂.val + 2, h2⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1', h2'⟩ | ⟨h1', _⟩
      · have hv1 := congrArg Fin.val h1'; have hv2 := congrArg Fin.val h2'; simp at hv1 hv2; omega
      · exact h1'
    · intro u hu
      have hlen : length u = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hle : u ≤ᵂ π := mem_lowerInterval.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, h2, h1⟩
      have hne : ((⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩) : Fin n × Fin n) ≠ (i, ⟨i.val + 2, hi⟩) := by
        intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; simp at this
      have hsub : ({(⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩), (i, ⟨i.val + 2, hi⟩)} : Finset (Fin n × Fin n)) ⊆ invSet u := by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
      have hu_eq : u = Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ *
          Equiv.swap i ⟨i.val + 1, by omega⟩ :=
        invSet_inj ((Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hne]; exact le_of_eq hlen)).symm.trans
          (invSet_three_cycle_right hi).symm)
      refine ⟨i, ?_, hu_eq.symm⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, hle h2⟩⟩,
         ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simpa using hi, hle h1⟩⟩⟩⟩
  show L2.card = (valDescentCount π).choose 2 + valInv2Count π
  rw [hL2_part, Finset.card_union_of_disjoint hd_clr, Finset.card_union_of_disjoint hd_cl,
    hc_comm, hc_left, hc_right]
  omega

/-- **Second-order necessary condition for Problem 26(a)**:
if `Λ_π` is rank-symmetric, then `posInv2Count π = posInv2Count π⁻¹`
(i.e. `|{i | π(i + 2) < π(i)}| = |{i | π⁻¹(i + 2) < π⁻¹(i)}|`). -/
public theorem posInv2Count_eq_inv_of_isRankSymmetric {π : Perm (Fin n)}
    (h : IsRankSymmetric π) : posInv2Count π = posInv2Count π⁻¹ := by
  have heq := (isRankSymmetric_iff_rankGenLower_inv π).mp h
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq
  have h2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) heq
  rw [coeff_rankGenLower_one, coeff_rankGenLower_one] at h1
  rw [coeff_rankGenLower_two, coeff_rankGenLower_two] at h2
  have hd : valDescentCount π = valDescentCount π⁻¹ := Int.ofNat.inj h1
  have hv : (valDescentCount π).choose 2 + valInv2Count π =
      (valDescentCount π⁻¹).choose 2 + valInv2Count π⁻¹ := Int.ofNat.inj h2
  rw [hd] at hv
  unfold posInv2Count
  rw [inv_inv]
  omega

end WeakBruhat
