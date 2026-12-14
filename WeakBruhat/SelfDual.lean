/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Necessary

/-!
# Universal Covering-Edge Formula and Poset Self-Duality Obstruction

This file establishes a universal combinatorial obstruction to poset self-duality of lower weak
Bruhat intervals `Λ_π = [id, π]_R`:

* `IsSelfDualLowerInterval π`: there exists an order-reversing bijection `Λ_π ≃ Λ_π`
  (`u ≤ᵂ v ↔ e v ≤ᵂ e u`).
* `adjValDescentCount π` (`|{i | (i, i+1) ∈ invSet π ∧ (i+1, i+2) ∈ invSet π}|`) and
  `adjPosDescentCount π := adjValDescentCount π⁻¹` (contiguous 321-descents of `π`).
* `rank12CoverCount π`: number of covering pairs `(u, v)` in `Λ_π` with `length u = 1`,
  `length v = 2`, `u ≤ᵂ v`.
* **Exact Covering-Edge Theorem (`rank12CoverCount_add_adjValDescentCount`)**:
  $$\mathrm{rank12CoverCount}(\pi) + \mathrm{adjValDescentCount}(\pi) =
    2 \binom{\mathrm{valDescentCount}(\pi)}{2} + \mathrm{valInv2Count}(\pi).$$
* **Universal Poset Self-Duality Obstruction (`adjPosDescentCount_eq_val_of_isSelfDualLowerInterval`)**:
  $$\Lambda_\pi \cong \Lambda_\pi^{\mathrm{op}} \;\Longrightarrow\;
    \mathrm{adjPosDescentCount}(\pi) = \mathrm{adjValDescentCount}(\pi).$$
* **Rank-1 Atom Up-Degree Profile Obstruction (`valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval`)**:
  $$\Lambda_\pi \cong \Lambda_\pi^{\mathrm{op}} \;\Longrightarrow\;
    \forall d,\; |\{i \in \mathrm{valDes}(\pi) \mid \deg^+_1(\pi, i) = d\}| =
      |\{i \in \mathrm{valDes}(\pi^{-1}) \mid \deg^+_1(\pi^{-1}, i) = d\}|.$$
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

variable {n : ℕ}

/-! ## Definitions: self-duality, adjacent descents, and rank 1→2 covering edges -/

/-- `Λ_π = [id, π]_R` is self-dual as a poset if there exists an order-reversing bijection
`Λ_π ≃ Λ_π`. -/
public def IsSelfDualLowerInterval (π : Perm (Fin n)) : Prop :=
  ∃ e : { u : Perm (Fin n) // u ∈ lowerInterval π } ≃
        { u : Perm (Fin n) // u ∈ lowerInterval π },
    ∀ u v, u.1 ≤ᵂ v.1 ↔ (e v).1 ≤ᵂ (e u).1

/-- Set of adjacent value-descent pairs: indices `i` with `i + 2 < n` and both
`(i, i + 1) ∈ invSet π` and `(i + 1, i + 2) ∈ invSet π`. -/
public noncomputable def adjValDescentSet (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    ∃ hi : i.val + 2 < n,
      (i, ⟨i.val + 1, by omega⟩) ∈ invSet π ∧
      (⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩) ∈ invSet π

/-- Number of adjacent value-descent pairs of `π`. -/
public noncomputable def adjValDescentCount (π : Perm (Fin n)) : ℕ :=
  (adjValDescentSet π).card

/-- Number of adjacent position-descent pairs `|{i | π(i) > π(i+1) > π(i+2)}|`. -/
public noncomputable def adjPosDescentCount (π : Perm (Fin n)) : ℕ :=
  adjValDescentCount π⁻¹

open Classical in
/-- Number of covering pairs `(u, v)` in `Λ_π` between rank 1 and rank 2. -/
public noncomputable def rank12CoverCount (π : Perm (Fin n)) : ℕ :=
  ((lowerInterval π ×ˢ lowerInterval π).filter fun p : Perm (Fin n) × Perm (Fin n) ↦
    length p.1 = 1 ∧ length p.2 = 2 ∧ p.1 ≤ᵂ p.2).card

public lemma adjPosDescentCount_eq (π : Perm (Fin n)) :
    adjPosDescentCount π =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ hi : i.val + 2 < n,
          π ⟨i.val + 1, by omega⟩ < π i ∧
          π ⟨i.val + 2, hi⟩ < π ⟨i.val + 1, by omega⟩).card := by
  unfold adjPosDescentCount adjValDescentCount adjValDescentSet
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_invSet_mk, perm_inv_symm_apply]
  constructor
  · rintro ⟨hi, ⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨hi, h1, h2⟩
  · rintro ⟨hi, h1, h2⟩
    exact ⟨hi, ⟨Fin.lt_def.mpr (by simp), h1⟩, ⟨Fin.lt_def.mpr (by simp), h2⟩⟩

/-! ## Order-theoretic characterization of ranks 0, 1, and 2 in `Λ_π` -/

private lemma exists_valDescent_of_length_pos {u : Perm (Fin n)} (hu : 0 < length u) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), (i, ⟨i.val + 1, hi⟩) ∈ invSet u := by
  have hne : (invSet u).Nonempty := Finset.card_pos.mp hu
  let gap : Fin n × Fin n → ℕ := fun p ↦ p.2.val - p.1.val
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image (invSet u) gap hne
  have hab_lt : a < b := (mem_invSet_mk.mp hab).1
  have hdiff : b.val = a.val + 1 := by
    by_contra hne1
    have hlt2 : a.val + 1 < b.val := by omega
    let c : Fin n := ⟨a.val + 1, by omega⟩
    have hc := exists_inv_of_between hab (c := c)
      (Fin.lt_def.mpr (by dsimp only [c]; omega))
      (Fin.lt_def.mpr (by dsimp only [c]; omega))
    rcases hc with h1 | h1
    · have hm := hmin (a, c) h1; change a.val + 1 - a.val ≥ b.val - a.val at hm; omega
    · have hm := hmin (c, b) h1; change b.val - (a.val + 1) ≥ b.val - a.val at hm; omega
  have hi : a.val + 1 < n := by omega
  have hb : b = ⟨a.val + 1, hi⟩ := Fin.ext hdiff
  subst hb
  exact ⟨a, hi, hab⟩

/-- If `length v ≥ 3` and `(i, i + 1) ∈ invSet v`, there is a position-descent `p` of `v`
whose swapped values `(v (p+1), v p)` are distinct from `(i, i + 1)`. -/
private lemma exists_posDescent_ne_pair {v : Perm (Fin n)} {i : Fin n} (hi : i.val + 1 < n)
    (hv : 3 ≤ length v) :
    ∃ (p : Fin n) (hp : p.val + 1 < n),
      v ⟨p.val + 1, hp⟩ < v p ∧
      (v ⟨p.val + 1, hp⟩ ≠ i ∨ v p ≠ ⟨i.val + 1, hi⟩) := by
  by_contra hall
  push Not at hall
  -- Every position-descent `p` of `v` has `v (p+1) = i` and `v p = i + 1`.
  -- Hence there is at most one position-descent `p₀` (since `v` is injective)!
  have huniq : ∀ (p q : Fin n) (hp : p.val + 1 < n) (hq : q.val + 1 < n),
      v ⟨p.val + 1, hp⟩ < v p → v ⟨q.val + 1, hq⟩ < v q → p = q := by
    intro p q hp hq hdp hdq
    have h1 := (hall p hp hdp).2
    have h2 := (hall q hq hdq).2
    exact v.injective (h1.trans h2.symm)
  -- Case 1: no position-descent at all ⇒ `v` is strictly monotone ⇒ `length v = 0`.
  by_cases hex : ∃ (p : Fin n) (hp : p.val + 1 < n), v ⟨p.val + 1, hp⟩ < v p
  · rcases hex with ⟨p₀, hp₀, hdp₀⟩
    have hv_p₀ : v p₀ = ⟨i.val + 1, hi⟩ := (hall p₀ hp₀ hdp₀).2
    have hv_p₀1 : v ⟨p₀.val + 1, hp₀⟩ = i := (hall p₀ hp₀ hdp₀).1
    -- `v` is strictly increasing on `[0..p₀]` and on `[p₀+1..n-1]`.
    have hinc_left : ∀ {x y : Fin n}, x < y → y ≤ p₀ → v x < v y := by
      intro x y hxy hyp
      obtain ⟨d, hd⟩ : ∃ d : ℕ, y.val = x.val + (d + 1) := ⟨y.val - x.val - 1, by omega⟩
      induction d generalizing x y with
      | zero =>
        have hx1 : x.val + 1 < n := by omega
        have hy_eq : y = ⟨x.val + 1, hx1⟩ := Fin.ext (by omega)
        subst hy_eq
        by_contra hge
        have hlt : v ⟨x.val + 1, hx1⟩ < v x :=
          lt_of_le_of_ne (not_lt.mp hge) (v.injective.ne (by intro h; have := congrArg Fin.val h; omega))
        have hx_eq : x = p₀ := huniq x p₀ hx1 hp₀ hlt hdp₀
        have : x.val + 1 ≤ p₀.val := hyp
        omega
      | succ d ih =>
        let z : Fin n := ⟨x.val + (d + 1), by omega⟩
        have hxz : v x < v z := ih (Fin.lt_def.mpr (by dsimp [z]; omega))
          (Fin.le_def.mpr (by dsimp [z]; have := Fin.le_def.mp hyp; omega)) rfl
        have hz1 : z.val + 1 < n := by dsimp [z]; omega
        have hy_eq : y = ⟨z.val + 1, hz1⟩ := Fin.ext (by dsimp [z]; omega)
        have hzy : v z < v y := by
          rw [hy_eq]
          by_contra hge
          have hlt : v ⟨z.val + 1, hz1⟩ < v z :=
            lt_of_le_of_ne (not_lt.mp hge)
              (v.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          have hz_eq : z = p₀ := huniq z p₀ hz1 hp₀ hlt hdp₀
          have : y.val ≤ p₀.val := hyp
          have : z.val + 1 = y.val := by dsimp [z]; omega
          have : z.val = p₀.val := congrArg Fin.val hz_eq
          omega
        exact lt_trans hxz hzy
    have hinc_right : ∀ {x y : Fin n}, x < y → p₀.val + 1 ≤ x.val → v x < v y := by
      intro x y hxy hpx
      obtain ⟨d, hd⟩ : ∃ d : ℕ, y.val = x.val + (d + 1) := ⟨y.val - x.val - 1, by omega⟩
      induction d generalizing x y with
      | zero =>
        have hx1 : x.val + 1 < n := by omega
        have hy_eq : y = ⟨x.val + 1, hx1⟩ := Fin.ext (by omega)
        subst hy_eq
        by_contra hge
        have hlt : v ⟨x.val + 1, hx1⟩ < v x :=
          lt_of_le_of_ne (not_lt.mp hge) (v.injective.ne (by intro h; have := congrArg Fin.val h; omega))
        have hx_eq : x = p₀ := huniq x p₀ hx1 hp₀ hlt hdp₀
        have : x.val = p₀.val := congrArg Fin.val hx_eq
        omega
      | succ d ih =>
        let z : Fin n := ⟨x.val + (d + 1), by omega⟩
        have hxz : v x < v z := ih (Fin.lt_def.mpr (by dsimp [z]; omega)) hpx rfl
        have hz1 : z.val + 1 < n := by dsimp [z]; omega
        have hy_eq : y = ⟨z.val + 1, hz1⟩ := Fin.ext (by dsimp [z]; omega)
        have hzy : v z < v y := by
          rw [hy_eq]
          by_contra hge
          have hlt : v ⟨z.val + 1, hz1⟩ < v z :=
            lt_of_le_of_ne (not_lt.mp hge)
              (v.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          have hz_eq : z = p₀ := huniq z p₀ hz1 hp₀ hlt hdp₀
          have : p₀.val + 1 ≤ z.val := by dsimp [z]; omega
          have : z.val = p₀.val := congrArg Fin.val hz_eq
          omega
        exact lt_trans hxz hzy
    -- Hence `invSet v ⊆ {(i, i+1)}`, so `length v ≤ 1`, contradicting `3 ≤ length v`!
    have hsub : invSet v ⊆ {(i, ⟨i.val + 1, hi⟩)} := by
      intro ⟨a, b⟩ hab
      rw [mem_invSet_mk] at hab
      rw [Finset.mem_singleton]
      let x := v.symm b
      let y := v.symm a
      have hxy : x < y := hab.2
      have hvx : v x = b := v.apply_symm_apply b
      have hvy : v y = a := v.apply_symm_apply a
      have hv_gt : v y < v x := by rw [hvx, hvy]; exact hab.1
      have hnot_left : ¬ y ≤ p₀ := fun h ↦ lt_asymm hv_gt (hinc_left hxy h)
      have hnot_right : ¬ p₀.val + 1 ≤ x.val := fun h ↦ lt_asymm hv_gt (hinc_right hxy h)
      have hxp : x ≤ p₀ := Fin.le_def.mpr (by omega)
      have hyp : p₀.val + 1 ≤ y.val := by
        have := not_le.mp hnot_left
        exact this
      have hx_eq : x = p₀ := by
        by_contra hne
        have hlt : x < p₀ := lt_of_le_of_ne hxp hne
        have h1 : v x < v p₀ := hinc_left hlt le_rfl
        rw [hv_p₀] at h1
        have h2 : v ⟨p₀.val + 1, hp₀⟩ ≤ v y := by
          by_cases hy1 : y = ⟨p₀.val + 1, hp₀⟩
          · rw [hy1]
          · exact le_of_lt (hinc_right (lt_of_le_of_ne hyp (Ne.symm hy1)) le_rfl)
        rw [hv_p₀1] at h2
        have hne_i : v x ≠ i := by
          intro h
          have : x = ⟨p₀.val + 1, hp₀⟩ := v.injective (h.trans hv_p₀1.symm)
          have := congrArg Fin.val this
          have := Fin.lt_def.mp hlt
          omega
        have : (v x).val < (v y).val := by
          have h1' : (v x).val < i.val + 1 := h1
          have h2' : i.val ≤ (v y).val := h2
          have hne' : (v x).val ≠ i.val := fun h ↦ hne_i (Fin.ext h)
          omega
        exact lt_asymm hv_gt (Fin.lt_def.mpr this)
      have hy_eq : y = ⟨p₀.val + 1, hp₀⟩ := by
        by_contra hne
        have hlt : ⟨p₀.val + 1, hp₀⟩ < y := lt_of_le_of_ne hyp (Ne.symm hne)
        have h1 : v ⟨p₀.val + 1, hp₀⟩ < v y := hinc_right hlt le_rfl
        rw [hv_p₀1] at h1
        have hne_i1 : v y ≠ ⟨i.val + 1, hi⟩ := by
          intro h
          have : y = p₀ := v.injective (h.trans hv_p₀.symm)
          have := congrArg Fin.val this
          omega
        have : (v x).val < (v y).val := by
          rw [hx_eq, hv_p₀]
          dsimp only
          have h1' : i.val < (v y).val := h1
          have hne' : (v y).val ≠ i.val + 1 := fun h ↦ hne_i1 (Fin.ext h)
          omega
        exact lt_asymm hv_gt (Fin.lt_def.mpr this)
      rw [← hvy, ← hvx, hx_eq, hy_eq, hv_p₀, hv_p₀1]
    have hcard : length v ≤ 1 := by
      calc length v = (invSet v).card := rfl
        _ ≤ ({(i, ⟨i.val + 1, hi⟩)} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    omega
  · push Not at hex
    -- `v` is monotone everywhere, so `invSet v = ∅`
    have hmono : ∀ {x y : Fin n}, x < y → v x < v y := by
      intro x y hxy
      obtain ⟨d, hd⟩ : ∃ d : ℕ, y.val = x.val + (d + 1) := ⟨y.val - x.val - 1, by omega⟩
      induction d generalizing x y with
      | zero =>
        have hx1 : x.val + 1 < n := by omega
        have hy_eq : y = ⟨x.val + 1, hx1⟩ := Fin.ext (by omega)
        subst hy_eq
        exact lt_of_le_of_ne (hex x hx1) (v.injective.ne (by intro h; have := congrArg Fin.val h; omega)).symm
      | succ d ih =>
        let z : Fin n := ⟨x.val + (d + 1), by omega⟩
        have hxz : v x < v z := ih (Fin.lt_def.mpr (by dsimp [z]; omega)) rfl
        have hz1 : z.val + 1 < n := by dsimp [z]; omega
        have hy_eq : y = ⟨z.val + 1, hz1⟩ := Fin.ext (by dsimp [z]; omega)
        have hzy : v z < v y := by
          rw [hy_eq]
          exact lt_of_le_of_ne (hex z hz1)
            (v.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)).symm
        exact lt_trans hxz hzy
    have hemp : invSet v = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.notMem_empty, iff_false, mem_invSet_mk, not_and]
      intro hab hlt
      have h1 := hmono hlt
      rw [v.apply_symm_apply, v.apply_symm_apply] at h1
      exact lt_asymm hab h1
    have hlen : length v = 0 := by rw [length, hemp, Finset.card_empty]
    omega

/-- Swapping two adjacent positions `p, p+1` with `v (p+1) < v p` removes ONLY `(v (p+1), v p)`
from `invSet v`. -/
private lemma invSet_mul_swap_adj {v : Perm (Fin n)} {p : Fin n} (hp : p.val + 1 < n)
    (hdesc : v ⟨p.val + 1, hp⟩ < v p) :
    invSet (v * Equiv.swap p ⟨p.val + 1, hp⟩) =
      (invSet v).erase (v ⟨p.val + 1, hp⟩, v p) := by
  let p1 : Fin n := ⟨p.val + 1, hp⟩
  let w : Perm (Fin n) := v * Equiv.swap p p1
  have hsymm : ∀ x : Fin n, w.symm x = Equiv.swap p p1 (v.symm x) := fun x ↦ by
    simp [w]
  ext ⟨a, b⟩
  rw [Finset.mem_erase, mem_invSet_mk, mem_invSet_mk, hsymm a, hsymm b]
  by_cases ha_p : v.symm a = p
  · have ha_eq : a = v p := by rw [← ha_p, v.apply_symm_apply]
    by_cases hb_p1 : v.symm b = p1
    · have hb_eq : b = v p1 := by rw [← hb_p1, v.apply_symm_apply]
      have hnot : ¬ a < b := by rw [ha_eq, hb_eq]; exact not_lt.mpr (le_of_lt hdesc)
      simp [hnot]
    · constructor
      · rintro ⟨hab, hlt⟩
        have hb_ne_p' : v.symm b ≠ p := fun h ↦ ne_of_lt hab (v.symm.injective (ha_p.trans h.symm))
        rw [ha_p, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb_ne_p' hb_p1] at hlt
        refine ⟨?_, hab, ?_⟩
        · intro heq; simp only [Prod.mk.injEq] at heq
          have : v.symm a = p1 := by rw [heq.1, v.symm_apply_apply]
          have := congrArg Fin.val (ha_p.symm.trans this); dsimp [p1] at this; omega
        · rw [ha_p]
          have h1 : (v.symm b).val < p1.val := hlt
          have h2 : (v.symm b).val ≠ p.val := fun h ↦ hb_ne_p' (Fin.ext h)
          exact Fin.lt_def.mpr (by dsimp only [p1] at h1; omega)
      · rintro ⟨_, hab, hlt⟩
        have hb_ne_p' : v.symm b ≠ p := fun h ↦ ne_of_lt hab (v.symm.injective (ha_p.trans h.symm))
        rw [ha_p, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb_ne_p' hb_p1]
        rw [ha_p] at hlt
        exact ⟨hab, lt_trans hlt (Fin.lt_def.mpr (by dsimp [p1]; omega))⟩
  · by_cases ha_p1 : v.symm a = p1
    · by_cases hb_p : v.symm b = p
      · have ha_eq : a = v p1 := by rw [← ha_p1, v.apply_symm_apply]
        have hb_eq : b = v p := by rw [← hb_p, v.apply_symm_apply]
        rw [ha_p1, hb_p, Equiv.swap_apply_right, Equiv.swap_apply_left]
        have hnot_lt : ¬ p1 < p := not_lt.mpr (Fin.le_def.mpr (by dsimp [p1]; omega))
        change (a < b ∧ p1 < p) ↔ (a, b) ≠ (v p1, v p) ∧ a < b ∧ p < p1
        simp [ha_eq, hb_eq, hnot_lt]
      · constructor
        · rintro ⟨hab, hlt⟩
          have hb_ne_p1 : v.symm b ≠ p1 := fun h ↦ ne_of_lt hab (v.symm.injective (ha_p1.trans h.symm))
          rw [ha_p1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_p hb_ne_p1] at hlt
          refine ⟨?_, hab, ?_⟩
          · intro heq; simp only [Prod.mk.injEq] at heq
            exact hb_p (by rw [heq.2, v.symm_apply_apply])
          · rw [ha_p1]; exact lt_trans hlt (Fin.lt_def.mpr (by dsimp [p1]; omega))
        · rintro ⟨_, hab, hlt⟩
          have hb_ne_p1 : v.symm b ≠ p1 := fun h ↦ ne_of_lt hab (v.symm.injective (ha_p1.trans h.symm))
          rw [ha_p1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_p hb_ne_p1]
          rw [ha_p1] at hlt
          have h1 : (v.symm b).val < p1.val := hlt
          have h2 : (v.symm b).val ≠ p.val := fun h ↦ hb_p (Fin.ext h)
          exact ⟨hab, Fin.lt_def.mpr (by dsimp [p1] at h1; omega)⟩
    · -- `v.symm a ∉ {p, p1}`
      rw [Equiv.swap_apply_of_ne_of_ne ha_p ha_p1]
      have hne_pair : (a, b) ≠ (v p1, v p) := by
        intro heq; simp only [Prod.mk.injEq] at heq
        exact ha_p1 (by rw [heq.1, v.symm_apply_apply])
      have hne_pair' : (a, b) ≠ (v ⟨p.val + 1, hp⟩, v p) := hne_pair
      rw [show ((a, b) ≠ (v ⟨p.val + 1, hp⟩, v p) ∧ a < b ∧ v.symm b < v.symm a) ↔
          (a < b ∧ v.symm b < v.symm a) from and_iff_right hne_pair']
      by_cases hb_p : v.symm b = p
      · rw [hb_p, Equiv.swap_apply_left]
        have hiff : p1 < v.symm a ↔ p < v.symm a := by
          have h1 : (v.symm a).val ≠ p.val := fun h ↦ ha_p (Fin.ext h)
          have h2 : (v.symm a).val ≠ p1.val := fun h ↦ ha_p1 (Fin.ext h)
          dsimp only [p1] at h2
          simp only [Fin.lt_def, p1]; omega
        rw [hiff]
      · by_cases hb_p1 : v.symm b = p1
        · rw [hb_p1, Equiv.swap_apply_right]
          have hiff : p < v.symm a ↔ p1 < v.symm a := by
            have h1 : (v.symm a).val ≠ p.val := fun h ↦ ha_p (Fin.ext h)
            have h2 : (v.symm a).val ≠ p1.val := fun h ↦ ha_p1 (Fin.ext h)
            dsimp only [p1] at h2
            simp only [Fin.lt_def, p1]; omega
          rw [hiff]
        · rw [Equiv.swap_apply_of_ne_of_ne hb_p hb_p1]

/-- Purely order-theoretic characterization of `length u = 1` inside `lowerInterval π`. -/
private lemma length_eq_one_iff_atom {π u : Perm (Fin n)} (hu : u ∈ lowerInterval π) :
    length u = 1 ↔ u ≠ 1 ∧ ∀ w ∈ lowerInterval π, w ≤ᵂ u → w = 1 ∨ w = u := by
  constructor
  · intro h1
    refine ⟨?_, ?_⟩
    · intro h; subst h; rw [length_one] at h1; omega
    · intro w _ hwu
      have hle : length w ≤ 1 := h1 ▸ length_mono hwu
      by_cases hw0 : length w = 0
      · left; exact invSet_inj (by rw [invSet_one]; exact Finset.card_eq_zero.mp hw0)
      · right
        have hw1 : length w = 1 := by omega
        exact invSet_inj (Finset.eq_of_subset_of_card_le hwu (by rw [← length, ← length, h1, hw1]))
  · rintro ⟨hne, hatom⟩
    have hpos : 0 < length u := by
      by_contra h0
      have hz : length u = 0 := by omega
      exact hne (invSet_inj (by rw [invSet_one]; exact Finset.card_eq_zero.mp hz))
    obtain ⟨i, hi, hmem⟩ := exists_valDescent_of_length_pos hpos
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    have hsu : s ≤ᵂ u := by
      rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]
      exact hmem
    have hs_mem : s ∈ lowerInterval π :=
      mem_lowerInterval.mpr (weakLE_trans hsu (mem_lowerInterval.mp hu))
    have hs_len : length s = 1 := by rw [length, invSet_swap_adj, Finset.card_singleton]
    have hs_ne1 : s ≠ 1 := by intro h; rw [h, length_one] at hs_len; omega
    rcases hatom s hs_mem hsu with hs1 | hsu_eq
    · exact absurd hs1 hs_ne1
    · rw [← hsu_eq, hs_len]

/-- Purely order-theoretic characterization of `length v = 2` inside `lowerInterval π`. -/
private lemma length_eq_two_iff_height_two {π v : Perm (Fin n)} (hv : v ∈ lowerInterval π) :
    length v = 2 ↔
      ∃ a ∈ lowerInterval π, length a = 1 ∧ a ≤ᵂ v ∧ a ≠ v ∧
        ∀ w ∈ lowerInterval π, a ≤ᵂ w → w ≤ᵂ v → w = a ∨ w = v := by
  constructor
  · intro h2
    have hpos : 0 < length v := by omega
    obtain ⟨i, hi, hmem⟩ := exists_valDescent_of_length_pos hpos
    let a := Equiv.swap i ⟨i.val + 1, hi⟩
    have hav : a ≤ᵂ v := by
      rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]; exact hmem
    have ha_mem : a ∈ lowerInterval π :=
      mem_lowerInterval.mpr (weakLE_trans hav (mem_lowerInterval.mp hv))
    have ha_len : length a = 1 := by rw [length, invSet_swap_adj, Finset.card_singleton]
    refine ⟨a, ha_mem, ha_len, hav, ?_, ?_⟩
    · intro h; rw [h, h2] at ha_len; omega
    · intro w _ haw hwv
      have h1 : 1 ≤ length w := ha_len ▸ length_mono haw
      have h3 : length w ≤ 2 := h2 ▸ length_mono hwv
      by_cases hw1 : length w = 1
      · left
        exact (invSet_inj (Finset.eq_of_subset_of_card_le haw
          (by rw [← length, ← length, ha_len, hw1]))).symm
      · right
        have hw2 : length w = 2 := by omega
        exact invSet_inj (Finset.eq_of_subset_of_card_le hwv
          (by rw [← length, ← length, h2, hw2]))
  · rintro ⟨a, _, ha_len, hav, hne, hcov⟩
    have hge2 : 2 ≤ length v := by
      have hle := length_mono hav
      by_contra hlt
      have heq : length v = 1 := by omega
      exact hne (invSet_inj (Finset.eq_of_subset_of_card_le hav
        (by rw [← length, ← length, ha_len, heq])))
    by_contra hne2
    have hge3 : 3 ≤ length v := by omega
    obtain ⟨i, hi, ha_eq⟩ := exists_swap_adj_of_length_eq_one ha_len
    obtain ⟨p, hp, hdesc, hpair_ne⟩ := exists_posDescent_ne_pair hi hge3
    let w := v * Equiv.swap p ⟨p.val + 1, hp⟩
    have hw_inv : invSet w = (invSet v).erase (v ⟨p.val + 1, hp⟩, v p) :=
      invSet_mul_swap_adj hp hdesc
    have hmem_pair : (v ⟨p.val + 1, hp⟩, v p) ∈ invSet v := by
      rw [mem_invSet_mk, v.symm_apply_apply, v.symm_apply_apply]
      exact ⟨hdesc, Fin.lt_def.mpr (by simp)⟩
    have hwv : w ≤ᵂ v := by
      rw [WeakLE, hw_inv]; exact Finset.erase_subset _ _
    have hw_mem : w ∈ lowerInterval π :=
      mem_lowerInterval.mpr (weakLE_trans hwv (mem_lowerInterval.mp hv))
    have haw : a ≤ᵂ w := by
      rw [WeakLE, ha_eq, invSet_swap_adj, hw_inv, Finset.singleton_subset_iff, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq; simp only [Prod.mk.injEq] at heq
        rcases hpair_ne with h1 | h1
        · exact h1 heq.1.symm
        · exact h1 heq.2.symm
      · have hsub : invSet a ⊆ invSet v := hav
        rw [ha_eq, invSet_swap_adj, Finset.singleton_subset_iff] at hsub
        exact hsub
    have hw_len : length w = length v - 1 := by
      rw [length, hw_inv, Finset.card_erase_of_mem hmem_pair, length]
    rcases hcov w hw_mem haw hwv with hwa | hwv_eq
    · rw [hwa, ha_len] at hw_len; omega
    · rw [hwv_eq] at hw_len; omega

/-! ## Self-duality preserves rank-1 counts, rank-2 counts, and rank 1→2 covering edges -/

private lemma exists_orderIso_inv_of_isSelfDualLowerInterval {π : Perm (Fin n)}
    (hsd : IsSelfDualLowerInterval π) :
    ∃ φ : { u : Perm (Fin n) // u ∈ lowerInterval π } ≃
          { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ },
      ∀ u₁ u₂, u₁.1 ≤ᵂ u₂.1 ↔ (φ u₁).1 ≤ᵂ (φ u₂).1 := by
  rcases hsd with ⟨e, he⟩
  -- Canonical anti-isomorphism `ψ : Λ_π ≃ Λ_{π⁻¹}` given by `u ↦ π⁻¹ * u`
  let ψ_to : { u : Perm (Fin n) // u ∈ lowerInterval π } →
             { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ } :=
    fun u ↦ ⟨π⁻¹ * u.1, mem_lowerInterval.mpr (inv_mul_weakLE_inv (mem_lowerInterval.mp u.2))⟩
  let ψ_inv : { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ } →
              { u : Perm (Fin n) // u ∈ lowerInterval π } :=
    fun v ↦ ⟨π * v.1, by
      have h := inv_mul_weakLE_inv (mem_lowerInterval.mp v.2)
      rw [inv_inv] at h
      exact mem_lowerInterval.mpr h⟩
  let ψ : { u : Perm (Fin n) // u ∈ lowerInterval π } ≃
          { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ } :=
    { toFun := ψ_to
      invFun := ψ_inv
      left_inv := fun u ↦ Subtype.ext (by simp [ψ_to, ψ_inv])
      right_inv := fun v ↦ Subtype.ext (by simp [ψ_to, ψ_inv]) }
  refine ⟨e.trans ψ, ?_⟩
  intro u₁ u₂
  rw [he u₁ u₂]
  have h1 := mem_lowerInterval.mp (e u₁).2
  have h2 := mem_lowerInterval.mp (e u₂).2
  constructor
  · intro hle
    exact inv_mul_antitone hle h1
  · intro hle
    have hback := inv_mul_antitone hle (inv_mul_weakLE_inv h2)
    dsimp only [Equiv.trans_apply, ψ, ψ_to] at hback
    simpa [inv_inv, mul_assoc] using hback

private lemma orderIso_preserves_length_one_two {π : Perm (Fin n)}
    (φ : { u : Perm (Fin n) // u ∈ lowerInterval π } ≃
         { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ })
    (hφ : ∀ u₁ u₂, u₁.1 ≤ᵂ u₂.1 ↔ (φ u₁).1 ≤ᵂ (φ u₂).1) :
    (∀ u, length (φ u).1 = 1 ↔ length u.1 = 1) ∧
    (∀ v, length (φ v).1 = 2 ↔ length v.1 = 2) := by
  have h1_mem : (1 : Perm (Fin n)) ∈ lowerInterval π := mem_lowerInterval.mpr (one_weakLE π)
  have h1_mem' : (1 : Perm (Fin n)) ∈ lowerInterval π⁻¹ := mem_lowerInterval.mpr (one_weakLE π⁻¹)
  have hφ_one : ∀ u, (φ u).1 = 1 ↔ u.1 = 1 := by
    intro u
    constructor
    · intro h
      have hle : u.1 ≤ᵂ (1 : Perm (Fin n)) := by
        have h' : (φ u).1 ≤ᵂ (φ ⟨1, h1_mem⟩).1 := by rw [h]; exact one_weakLE _
        exact (hφ u ⟨1, h1_mem⟩).mpr h'
      exact weakLE_antisymm hle (one_weakLE _)
    · intro h
      have hle : (φ u).1 ≤ᵂ (1 : Perm (Fin n)) := by
        have h' : u.1 ≤ᵂ (φ.symm ⟨1, h1_mem'⟩).1 := by rw [h]; exact one_weakLE _
        have h'' := (hφ u (φ.symm ⟨1, h1_mem'⟩)).mp h'
        simpa using h''
      exact weakLE_antisymm hle (one_weakLE _)
  have hφ_len1 : ∀ u, length (φ u).1 = 1 ↔ length u.1 = 1 := by
    intro u
    rw [length_eq_one_iff_atom (φ u).2, length_eq_one_iff_atom u.2]
    constructor
    · rintro ⟨hne, hat⟩
      refine ⟨fun h ↦ hne ((hφ_one u).mpr h), fun w hw hwu ↦ ?_⟩
      rcases hat (φ ⟨w, hw⟩).1 (φ ⟨w, hw⟩).2 ((hφ ⟨w, hw⟩ u).mp hwu) with h1 | h2
      · exact Or.inl ((hφ_one ⟨w, hw⟩).mp h1)
      · exact Or.inr (congrArg Subtype.val (φ.injective (Subtype.ext h2)))
    · rintro ⟨hne, hat⟩
      refine ⟨fun h ↦ hne ((hφ_one u).mp h), fun w hw hwu ↦ ?_⟩
      have hpre := (hφ (φ.symm ⟨w, hw⟩) u).mpr (by simpa using hwu)
      rcases hat (φ.symm ⟨w, hw⟩).1 (φ.symm ⟨w, hw⟩).2 hpre with h1 | h2
      · left
        have := (hφ_one (φ.symm ⟨w, hw⟩)).mpr h1
        simpa using this
      · right
        have : φ (φ.symm ⟨w, hw⟩) = φ u := congrArg φ (Subtype.ext h2)
        simpa using congrArg Subtype.val this
  have hφ_len2 : ∀ v, length (φ v).1 = 2 ↔ length v.1 = 2 := by
    intro v
    rw [length_eq_two_iff_height_two (φ v).2, length_eq_two_iff_height_two v.2]
    constructor
    · rintro ⟨a, ha_mem, ha1, hav, hne, hcov⟩
      let a' := φ.symm ⟨a, ha_mem⟩
      refine ⟨a'.1, a'.2, (hφ_len1 a').mp (by simpa [a'] using ha1),
        (hφ a' v).mpr (by simpa [a'] using hav),
        fun h ↦ hne (by
          have : φ a' = φ v := congrArg φ (Subtype.ext h)
          simpa [a'] using congrArg Subtype.val this), ?_⟩
      intro w hw haw hwv
      rcases hcov (φ ⟨w, hw⟩).1 (φ ⟨w, hw⟩).2
        (by simpa [a'] using (hφ a' ⟨w, hw⟩).mp haw) ((hφ ⟨w, hw⟩ v).mp hwv) with h1 | h2
      · left
        have : φ ⟨w, hw⟩ = φ a' := Subtype.ext (by simpa [a'] using h1)
        exact congrArg Subtype.val (φ.injective this)
      · right
        exact congrArg Subtype.val (φ.injective (Subtype.ext h2))
    · rintro ⟨a, ha_mem, ha1, hav, hne, hcov⟩
      refine ⟨(φ ⟨a, ha_mem⟩).1, (φ ⟨a, ha_mem⟩).2, (hφ_len1 ⟨a, ha_mem⟩).mpr ha1,
        (hφ ⟨a, ha_mem⟩ v).mp hav,
        fun h ↦ hne (congrArg Subtype.val (φ.injective (Subtype.ext h))), ?_⟩
      intro w hw haw hwv
      let w' := φ.symm ⟨w, hw⟩
      rcases hcov w'.1 w'.2 ((hφ ⟨a, ha_mem⟩ w').mpr (by simpa [w'] using haw))
        ((hφ w' v).mpr (by simpa [w'] using hwv)) with h1 | h2
      · left
        have : φ w' = φ ⟨a, ha_mem⟩ := congrArg φ (Subtype.ext h1)
        simpa [w'] using congrArg Subtype.val this
      · right
        have : φ w' = φ v := congrArg φ (Subtype.ext h2)
        simpa [w'] using congrArg Subtype.val this
  exact ⟨hφ_len1, hφ_len2⟩

private lemma orderIso_preserves_stats {π : Perm (Fin n)}
    (φ : { u : Perm (Fin n) // u ∈ lowerInterval π } ≃
         { v : Perm (Fin n) // v ∈ lowerInterval π⁻¹ })
    (hφ : ∀ u₁ u₂, u₁.1 ≤ᵂ u₂.1 ↔ (φ u₁).1 ≤ᵂ (φ u₂).1) :
    valDescentCount π = valDescentCount π⁻¹ ∧
    valInv2Count π = valInv2Count π⁻¹ ∧
    rank12CoverCount π = rank12CoverCount π⁻¹ := by
  obtain ⟨hφ_len1, hφ_len2⟩ := orderIso_preserves_length_one_two φ hφ
  -- Now compare cardinalities of rank-1, rank-2, and rank-(1,2) covering pairs!
  have hc1 : ((lowerInterval π).filter fun u ↦ length u = 1).card =
      ((lowerInterval π⁻¹).filter fun v ↦ length v = 1).card := by
    refine Finset.card_bij (fun u hu ↦ (φ ⟨u, (Finset.mem_filter.mp hu).1⟩).1) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hm, hl⟩
      exact Finset.mem_filter.mpr ⟨(φ ⟨u, hm⟩).2, (hφ_len1 ⟨u, hm⟩).mpr hl⟩
    · intro u₁ h₁ u₂ h₂ heq
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hm, hl⟩
      let u := φ.symm ⟨v, hm⟩
      exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, (hφ_len1 u).mp (by simpa [u] using hl)⟩,
        by simp [u]⟩
  have hc2 : ((lowerInterval π).filter fun u ↦ length u = 2).card =
      ((lowerInterval π⁻¹).filter fun v ↦ length v = 2).card := by
    refine Finset.card_bij (fun u hu ↦ (φ ⟨u, (Finset.mem_filter.mp hu).1⟩).1) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hm, hl⟩
      exact Finset.mem_filter.mpr ⟨(φ ⟨u, hm⟩).2, (hφ_len2 ⟨u, hm⟩).mpr hl⟩
    · intro u₁ h₁ u₂ h₂ heq
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hm, hl⟩
      let u := φ.symm ⟨v, hm⟩
      exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, (hφ_len2 u).mp (by simpa [u] using hl)⟩,
        by simp [u]⟩
  have hd : valDescentCount π = valDescentCount π⁻¹ := by
    have h1 := coeff_rankGenLower_one π
    have h2 := coeff_rankGenLower_one π⁻¹
    rw [coeff_rankGenLower] at h1 h2
    have h1' : ((lowerInterval π).filter fun u ↦ length u = 1).card = valDescentCount π :=
      Int.ofNat.inj h1
    have h2' : ((lowerInterval π⁻¹).filter fun u ↦ length u = 1).card = valDescentCount π⁻¹ :=
      Int.ofNat.inj h2
    omega
  have hi2 : valInv2Count π = valInv2Count π⁻¹ := by
    have h1 := coeff_rankGenLower_two π
    have h2 := coeff_rankGenLower_two π⁻¹
    rw [coeff_rankGenLower] at h1 h2
    have h1' : ((lowerInterval π).filter fun u ↦ length u = 2).card =
        (valDescentCount π).choose 2 + valInv2Count π := by exact_mod_cast h1
    have h2' : ((lowerInterval π⁻¹).filter fun u ↦ length u = 2).card =
        (valDescentCount π⁻¹).choose 2 + valInv2Count π⁻¹ := by exact_mod_cast h2
    rw [hd] at h1'
    omega
  have hc12 : rank12CoverCount π = rank12CoverCount π⁻¹ := by
    classical
    unfold rank12CoverCount
    refine Finset.card_bij
      (fun (p : Perm (Fin n) × Perm (Fin n)) hp ↦
        ((φ ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩).1,
         (φ ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩).1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, h1, h2, hle⟩
      rcases Finset.mem_product.mp hprod with ⟨hm1, hm2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(φ ⟨p.1, hm1⟩).2, (φ ⟨p.2, hm2⟩).2⟩,
         (hφ_len1 ⟨p.1, hm1⟩).mpr h1, (hφ_len2 ⟨p.2, hm2⟩).mpr h2, (hφ ⟨p.1, hm1⟩ ⟨p.2, hm2⟩).mp hle⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext
        (congrArg Subtype.val (φ.injective (Subtype.ext heq.1)))
        (congrArg Subtype.val (φ.injective (Subtype.ext heq.2)))
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hprod, h1, h2, hle⟩
      rcases Finset.mem_product.mp hprod with ⟨hm1, hm2⟩
      let u₁ := φ.symm ⟨q.1, hm1⟩
      let u₂ := φ.symm ⟨q.2, hm2⟩
      refine ⟨(u₁.1, u₂.1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨u₁.2, u₂.2⟩,
         (hφ_len1 u₁).mp (by simpa [u₁] using h1),
         (hφ_len2 u₂).mp (by simpa [u₂] using h2),
         (hφ u₁ u₂).mpr (by simpa [u₁, u₂] using hle)⟩,
        by simp [u₁, u₂]⟩
  exact ⟨hd, hi2, hc12⟩

/-! ## Exact Covering-Edge Formula -/

/-- **Exact Covering-Edge Theorem**:
`rank12CoverCount π + adjValDescentCount π = 2 * (valDescentCount π).choose 2 + valInv2Count π`. -/
public theorem rank12CoverCount_add_adjValDescentCount (π : Perm (Fin n)) :
    rank12CoverCount π + adjValDescentCount π =
      2 * (valDescentCount π).choose 2 + valInv2Count π := by
  classical
  -- Partition the covering pairs `(u, v)` into:
  -- * `E_comm`: `v` is a commuting product `s_i * s_j` (`i + 2 ≤ j`),
  -- * `E_left`: `v` is a left 3-cycle `s_i * s_{i+1}` (so `u = s_i`),
  -- * `E_right`: `v` is a right 3-cycle `s_{i+1} * s_i` (so `u = s_{i+1}`).
  let S_cov := (lowerInterval π ×ˢ lowerInterval π).filter fun p ↦
    length p.1 = 1 ∧ length p.2 = 2 ∧ p.1 ≤ᵂ p.2
  -- Biject `S_cov` onto the disjoint union of three explicit index sets:
  -- 1. `I_comm := {(i, j) ∈ valDescentSet π × valDescentSet π | i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val}`
  --    (maps `(i, j) ↦ (s_i, s_i * s_j)` — each unordered commuting pair gives 2 ordered pairs!)
  -- 2. `I_left := {i : Fin n | ∃ hi : i.val + 2 < n, (i, i+1) ∈ invSet π ∧ (i, i+2) ∈ invSet π}`
  -- 3. `I_right := {i : Fin n | ∃ hi : i.val + 2 < n, (i+1, i+2) ∈ invSet π ∧ (i, i+2) ∈ invSet π}`
  let I_comm := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦
    p.1.val + 2 ≤ p.2.val ∨ p.2.val + 2 ≤ p.1.val
  let I_left := (Finset.univ : Finset (Fin n)).filter fun i ↦
    ∃ hi : i.val + 2 < n, (i, ⟨i.val + 1, by omega⟩) ∈ invSet π ∧ (i, ⟨i.val + 2, hi⟩) ∈ invSet π
  let I_right := (Finset.univ : Finset (Fin n)).filter fun i ↦
    ∃ hi : i.val + 2 < n,
      (⟨i.val + 1, by omega⟩, ⟨i.val + 2, hi⟩) ∈ invSet π ∧ (i, ⟨i.val + 2, hi⟩) ∈ invSet π
  -- Step 1: `I_comm.card + 2 * adjValDescentCount π = 2 * (valDescentCount π).choose 2`
  have hI_comm : I_comm.card + 2 * adjValDescentCount π = 2 * (valDescentCount π).choose 2 := by
    let Plt := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.1 < p.2
    let Plt_far := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.1.val + 2 ≤ p.2.val
    let Plt_adj := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.2.val = p.1.val + 1
    let Pgt_far := (valDescentSet π ×ˢ valDescentSet π).filter fun p ↦ p.2.val + 2 ≤ p.1.val
    have hdisj1 : Disjoint Plt_far Plt_adj := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion1 : Plt = Plt_far ∪ Plt_adj := by
      ext p; simp only [Plt, Plt_far, Plt_adj, Finset.mem_union, Finset.mem_filter, Fin.lt_def]
      constructor
      · rintro ⟨hm, hlt⟩
        by_cases h : p.2.val = p.1.val + 1
        · exact Or.inr ⟨hm, h⟩
        · exact Or.inl ⟨hm, by omega⟩
      · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
    have hdisj2 : Disjoint Plt_far Pgt_far := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion2 : I_comm = Plt_far ∪ Pgt_far := by
      ext p; simp only [I_comm, Plt_far, Pgt_far, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsym : Pgt_far.card = Plt_far.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, h⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, h⟩
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, h⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, h⟩, rfl⟩
    have hadj : Plt_adj.card = adjValDescentCount π := by
      unfold adjValDescentCount adjValDescentSet
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hseq⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        rcases (Finset.mem_filter.mp h1).2 with ⟨hi1, hm1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨hi2, hm2⟩
        have hp2 : p.2 = ⟨p.1.val + 1, hi1⟩ := Fin.ext hseq
        have hi : p.1.val + 2 < n := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hm1, ?_⟩
        convert hm2 using 1
        exact Prod.ext hp2.symm (Fin.ext (by dsimp; omega))
      · intro p₁ h₁ p₂ h₂ heq
        have hs1 := (Finset.mem_filter.mp h₁).2
        have hs2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (Fin.ext (by rw [hs1, hs2, heq]))
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hi2, hm1, hm2⟩
        have hi1 : i.val + 1 < n := by omega
        refine ⟨(i, ⟨i.val + 1, hi1⟩), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi1, hm1⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi2, hm2⟩⟩⟩, rfl⟩, rfl⟩
    have hPlt : Plt.card = (valDescentCount π).choose 2 := card_lt_pairs_finset (valDescentSet π)
    have hc1 : Plt.card = Plt_far.card + Plt_adj.card := by
      rw [hunion1, Finset.card_union_of_disjoint hdisj1]
    have hc2 : I_comm.card = Plt_far.card + Pgt_far.card := by
      rw [hunion2, Finset.card_union_of_disjoint hdisj2]
    omega
  -- Step 2: `I_left.card + I_right.card = valInv2Count π + adjValDescentCount π`
  have hI_lr : I_left.card + I_right.card = valInv2Count π + adjValDescentCount π := by
    have hunion : I_left ∪ I_right = valInv2Set π := by
      ext i
      simp only [I_left, I_right, valInv2Set, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hi, _, h2⟩ | ⟨hi, _, h2⟩) <;> exact ⟨hi, h2⟩
      · rintro ⟨hi, h2⟩
        have hbet := exists_inv_of_between h2 (c := ⟨i.val + 1, by omega⟩)
          (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
        rcases hbet with h | h
        · exact Or.inl ⟨hi, h, h2⟩
        · exact Or.inr ⟨hi, h, h2⟩
    have hinter : I_left ∩ I_right = adjValDescentSet π := by
      ext i
      simp only [I_left, I_right, adjValDescentSet, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hi, h1, _⟩, ⟨_, h2, _⟩⟩; exact ⟨hi, h1, h2⟩
      · rintro ⟨hi, h1, h2⟩
        have h12 : (i, ⟨i.val + 2, hi⟩) ∈ invSet π := by
          rw [mem_invSet_mk] at h1 h2 ⊢
          exact ⟨Fin.lt_def.mpr (by simp), lt_trans h2.2 h1.2⟩
        exact ⟨⟨hi, h1, h12⟩, ⟨hi, h2, h12⟩⟩
    have hcard := Finset.card_union_add_card_inter I_left I_right
    rw [hunion, hinter] at hcard
    exact hcard.symm
  -- Step 3: `S_cov.card = I_comm.card + I_left.card + I_right.card`
  have hS_cov : S_cov.card = I_comm.card + I_left.card + I_right.card := by
    -- Build explicit Finset images inside `S_cov` for the three disjoint pieces!
    let E_comm : Finset (Perm (Fin n) × Perm (Fin n)) := I_comm.image fun p ↦
      if hp : p.1.val + 1 < n ∧ p.2.val + 1 < n then
        (Equiv.swap p.1 ⟨p.1.val + 1, hp.1⟩,
         Equiv.swap p.1 ⟨p.1.val + 1, hp.1⟩ * Equiv.swap p.2 ⟨p.2.val + 1, hp.2⟩)
      else ((1 : Perm (Fin n)), (1 : Perm (Fin n)))
    let E_left : Finset (Perm (Fin n) × Perm (Fin n)) := I_left.image fun i ↦
      if hi : i.val + 2 < n then
        (Equiv.swap i ⟨i.val + 1, by omega⟩,
         Equiv.swap i ⟨i.val + 1, by omega⟩ * Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩)
      else ((1 : Perm (Fin n)), (1 : Perm (Fin n)))
    let E_right : Finset (Perm (Fin n) × Perm (Fin n)) := I_right.image fun i ↦
      if hi : i.val + 2 < n then
        (Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩,
         Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ * Equiv.swap i ⟨i.val + 1, by omega⟩)
      else ((1 : Perm (Fin n)), (1 : Perm (Fin n)))
    -- Helper: commuting disjoint adjacent swaps
    have hcomm_adj : ∀ (a b : Fin n) (ha : a.val + 1 < n) (hb : b.val + 1 < n),
        b.val + 2 ≤ a.val →
        Equiv.swap a ⟨a.val + 1, ha⟩ * Equiv.swap b ⟨b.val + 1, hb⟩ =
          Equiv.swap b ⟨b.val + 1, hb⟩ * Equiv.swap a ⟨a.val + 1, ha⟩ := by
      intro a b ha hb h
      let a1 : Fin n := ⟨a.val + 1, ha⟩
      let b1 : Fin n := ⟨b.val + 1, hb⟩
      have hd1 : a ≠ b := fun heq ↦ by have := congrArg Fin.val heq; omega
      have hd2 : a ≠ b1 := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [b1] at this; omega
      have hd3 : a1 ≠ b := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [a1] at this; omega
      have hd4 : a1 ≠ b1 := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [a1, b1] at this; omega
      apply Equiv.Perm.ext; intro x
      change Equiv.swap a a1 (Equiv.swap b b1 x) = Equiv.swap b b1 (Equiv.swap a a1 x)
      by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd2.symm hd4.symm,
          Equiv.swap_apply_of_ne_of_ne hd1.symm hd3.symm, Equiv.swap_apply_left]
      · by_cases hxb1 : x = b1
        · subst hxb1; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd1.symm hd3.symm,
            Equiv.swap_apply_of_ne_of_ne hd2.symm hd4.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hxb hxb1]
          by_cases hxa : x = a
          · subst hxa; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd3 hd4]
          · by_cases hxa1 : x = a1
            · subst hxa1; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd1 hd2]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxa1, Equiv.swap_apply_of_ne_of_ne hxb hxb1]
    -- Helper: invSet of `s_i * s_j` for `|i - j| ≥ 2`
    have hinv_comm : ∀ (a b : Fin n) (ha : a.val + 1 < n) (hb : b.val + 1 < n),
        a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val →
        invSet (Equiv.swap a ⟨a.val + 1, ha⟩ * Equiv.swap b ⟨b.val + 1, hb⟩) =
          {(a, ⟨a.val + 1, ha⟩), (b, ⟨b.val + 1, hb⟩)} := by
      intro a b ha hb hsep
      rcases hsep with h | h
      · exact invSet_comm_swaps ha hb h
      · rw [hcomm_adj a b ha hb h, invSet_comm_swaps hb ha h, Finset.pair_comm]
    -- Card of `E_comm`
    have hcard_comm : E_comm.card = I_comm.card := by
      rw [Finset.card_image_of_injOn]
      intro p₁ h₁ p₂ h₂ heq
      have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp h₁).1
      have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp h₂).1
      have hsep1 := (Finset.mem_filter.mp h₁).2
      have hsep2 := (Finset.mem_filter.mp h₂).2
      have hp1 : p₁.1.val + 1 < n ∧ p₁.2.val + 1 < n :=
        ⟨(Finset.mem_filter.mp hm1.1).2.choose, (Finset.mem_filter.mp hm1.2).2.choose⟩
      have hp2 : p₂.1.val + 1 < n ∧ p₂.2.val + 1 < n :=
        ⟨(Finset.mem_filter.mp hm2.1).2.choose, (Finset.mem_filter.mp hm2.2).2.choose⟩
      dsimp only at heq
      simp only [hp1, hp2, and_self, ↓reduceDIte, Prod.mk.injEq] at heq
      have hfst : p₁.1 = p₂.1 := by
        have hi := congrArg invSet heq.1
        rw [invSet_swap_adj, invSet_swap_adj, Finset.singleton_inj] at hi
        exact (Prod.mk.inj hi).1
      have hsnd : p₁.2 = p₂.2 := by
        have hi := congrArg invSet heq.2
        rw [hinv_comm p₁.1 p₁.2 hp1.1 hp1.2 hsep1, hinv_comm p₂.1 p₂.2 hp2.1 hp2.2 hsep2] at hi
        have hmem : (p₁.2, (⟨p₁.2.val + 1, hp1.2⟩ : Fin n)) ∈
            ({(p₂.1, (⟨p₂.1.val + 1, hp2.1⟩ : Fin n)),
              (p₂.2, (⟨p₂.2.val + 1, hp2.2⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
          rw [← hi]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; rw [← hfst] at h; rw [h] at hsep1; omega
        · exact h
      exact Prod.ext hfst hsnd
    -- Card of `E_left`
    have hcard_left : E_left.card = I_left.card := by
      rw [Finset.card_image_of_injOn]
      intro i₁ h₁ i₂ h₂ heq
      have hi1 : i₁.val + 2 < n := (Finset.mem_filter.mp h₁).2.choose
      have hi2 : i₂.val + 2 < n := (Finset.mem_filter.mp h₂).2.choose
      simp only [hi1, hi2, ↓reduceDIte, Prod.mk.injEq] at heq
      have hi := congrArg invSet heq.1
      rw [invSet_swap_adj, invSet_swap_adj, Finset.singleton_inj] at hi
      exact congrArg Prod.fst hi
    -- Card of `E_right`
    have hcard_right : E_right.card = I_right.card := by
      rw [Finset.card_image_of_injOn]
      intro i₁ h₁ i₂ h₂ heq
      have hi1 : i₁.val + 2 < n := (Finset.mem_filter.mp h₁).2.choose
      have hi2 : i₂.val + 2 < n := (Finset.mem_filter.mp h₂).2.choose
      simp only [hi1, hi2, ↓reduceDIte, Prod.mk.injEq] at heq
      have hi := congrArg invSet heq.1
      rw [invSet_swap_adj, invSet_swap_adj, Finset.singleton_inj] at hi
      have hval := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hi
      exact Fin.ext (by dsimp at hval; omega)
    -- Disjointness of `E_comm`, `E_left`, `E_right` (their `invSet` of `p.2` have distinct gap patterns!)
    have hdisj_cl : Disjoint E_comm E_left := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i, hi, heq⟩
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hsep := (Finset.mem_filter.mp hp).2
      have hp' : p.1.val + 1 < n ∧ p.2.val + 1 < n :=
        ⟨(Finset.mem_filter.mp hm.1).2.choose, (Finset.mem_filter.mp hm.2).2.choose⟩
      have hi' : i.val + 2 < n := (Finset.mem_filter.mp hi).2.choose
      simp only [hp', hi', and_self, ↓reduceDIte, Prod.mk.injEq] at heq
      have hinv := congrArg invSet heq.2
      rw [invSet_three_cycle_left hi', hinv_comm p.1 p.2 hp'.1 hp'.2 hsep] at hinv
      have hmem : (i, (⟨i.val + 2, hi'⟩ : Fin n)) ∈
          ({(p.1, ⟨p.1.val + 1, hp'.1⟩), (p.2, ⟨p.2.val + 1, hp'.2⟩)} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
    have hdisj_cr : Disjoint E_comm E_right := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i, hi, heq⟩
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hsep := (Finset.mem_filter.mp hp).2
      have hp' : p.1.val + 1 < n ∧ p.2.val + 1 < n :=
        ⟨(Finset.mem_filter.mp hm.1).2.choose, (Finset.mem_filter.mp hm.2).2.choose⟩
      have hi' : i.val + 2 < n := (Finset.mem_filter.mp hi).2.choose
      simp only [hp', hi', and_self, ↓reduceDIte, Prod.mk.injEq] at heq
      have hinv := congrArg invSet heq.2
      rw [invSet_three_cycle_right hi', hinv_comm p.1 p.2 hp'.1 hp'.2 hsep] at hinv
      have hmem : (i, (⟨i.val + 2, hi'⟩ : Fin n)) ∈
          ({(p.1, ⟨p.1.val + 1, hp'.1⟩), (p.2, ⟨p.2.val + 1, hp'.2⟩)} : Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
    have hdisj_lr : Disjoint E_left E_right := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
      have hi' : i.val + 2 < n := (Finset.mem_filter.mp hi).2.choose
      have hj' : j.val + 2 < n := (Finset.mem_filter.mp hj).2.choose
      simp only [hi', hj', ↓reduceDIte, Prod.mk.injEq] at heq
      have hinv := congrArg invSet heq.2
      rw [invSet_three_cycle_right hj', invSet_three_cycle_left hi'] at hinv
      have hmem : (i, (⟨i.val + 1, by omega⟩ : Fin n)) ∈
          ({((⟨j.val + 1, by omega⟩ : Fin n), (⟨j.val + 2, hj'⟩ : Fin n)),
            (j, (⟨j.val + 2, hj'⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [hinv]; simp
      have hmem2 : (i, (⟨i.val + 2, hi'⟩ : Fin n)) ∈
          ({((⟨j.val + 1, by omega⟩ : Fin n), (⟨j.val + 2, hj'⟩ : Fin n)),
            (j, (⟨j.val + 2, hj'⟩ : Fin n))} : Finset (Fin n × Fin n)) := by
        rw [hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem hmem2
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (have := congrArg Fin.val h1; have := congrArg Fin.val h2;
         have := congrArg Fin.val h3; have := congrArg Fin.val h4; dsimp at *; omega)
    -- Union equality `S_cov = E_comm ∪ E_left ∪ E_right`
    have hunion : S_cov = E_comm ∪ E_left ∪ E_right := by
      ext ⟨u, v⟩
      constructor
      · intro h
        rcases Finset.mem_filter.mp h with ⟨hprod, hu1, hv2, huv⟩
        rcases Finset.mem_product.mp hprod with ⟨hum, hvm⟩
        dsimp only at hu1 hv2 huv hum hvm
        obtain ⟨a, ha, rfl⟩ := exists_swap_adj_of_length_eq_one hu1
        rw [Finset.mem_union, Finset.mem_union]
        rcases length_eq_two_classification hv2 with
          ⟨i, j, hi, hj, hij, hv_eq⟩ | ⟨i, hi, hv_eq⟩ | ⟨i, hi, hv_eq⟩
        · -- Commuting case: `u = s_i` or `u = s_j`
          rw [hv_eq] at huv hvm ⊢
          have hsub : invSet (Equiv.swap a ⟨a.val + 1, ha⟩) ⊆
              invSet (Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap j ⟨j.val + 1, hj⟩) := huv
          rw [invSet_swap_adj, invSet_comm_swaps hi hj hij, Finset.singleton_subset_iff] at hsub
          have hvsub : invSet (Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap j ⟨j.val + 1, hj⟩) ⊆ invSet π :=
            mem_lowerInterval.mp hvm
          rw [invSet_comm_swaps hi hj hij] at hvsub
          have hi_in : i ∈ valDescentSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hvsub (by simp)⟩
          have hj_in : j ∈ valDescentSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hvsub (by simp)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hsub
          rcases hsub with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · left; left
            refine Finset.mem_image.mpr ⟨(a, j), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hi_in, hj_in⟩, Or.inl hij⟩, ?_⟩
            simp [ha, hj]
          · left; left
            refine Finset.mem_image.mpr ⟨(a, i), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hj_in, hi_in⟩, Or.inr hij⟩, ?_⟩
            simp [ha, hi, hcomm_adj a i ha hi hij]
        · -- Left 3-cycle: `u = s_i`
          rw [hv_eq] at huv hvm ⊢
          have hsub : invSet (Equiv.swap a ⟨a.val + 1, ha⟩) ⊆
              invSet (Equiv.swap i ⟨i.val + 1, by omega⟩ * Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩) := huv
          rw [invSet_swap_adj, invSet_three_cycle_left hi, Finset.singleton_subset_iff] at hsub
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hsub
          have hai : a = i := by
            rcases hsub with ⟨h, _⟩ | ⟨h1, h2⟩
            · exact h
            · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
          subst hai
          have hvsub : invSet (Equiv.swap a ⟨a.val + 1, by omega⟩ * Equiv.swap ⟨a.val + 1, by omega⟩ ⟨a.val + 2, hi⟩) ⊆ invSet π :=
            mem_lowerInterval.mp hvm
          rw [invSet_three_cycle_left hi] at hvsub
          left; right
          refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi, hvsub (by simp), hvsub (by simp)⟩, ?_⟩
          simp [hi]
        · -- Right 3-cycle: `u = s_{i+1}`
          rw [hv_eq] at huv hvm ⊢
          have hsub : invSet (Equiv.swap a ⟨a.val + 1, ha⟩) ⊆
              invSet (Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ * Equiv.swap i ⟨i.val + 1, by omega⟩) := huv
          rw [invSet_swap_adj, invSet_three_cycle_right hi, Finset.singleton_subset_iff] at hsub
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hsub
          have hai : a = ⟨i.val + 1, by omega⟩ := by
            rcases hsub with ⟨h, _⟩ | ⟨h1, h2⟩
            · exact h
            · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega
          have hsw : Equiv.swap a ⟨a.val + 1, ha⟩ = Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ := by
            congr 1
            exact Fin.ext (by simp [hai])
          have hvsub : invSet (Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi⟩ * Equiv.swap i ⟨i.val + 1, by omega⟩) ⊆ invSet π :=
            mem_lowerInterval.mp hvm
          rw [invSet_three_cycle_right hi] at hvsub
          right
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi, hvsub (by simp), hvsub (by simp)⟩, ?_⟩
          simp [hi, hsw]
      · intro h
        simp only [Finset.mem_union] at h
        rcases h with (h | h) | h
        · rcases Finset.mem_image.mp h with ⟨p, hp, heq⟩
          have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hsep := (Finset.mem_filter.mp hp).2
          have h1 := (Finset.mem_filter.mp hm.1).2
          have h2 := (Finset.mem_filter.mp hm.2).2
          have hp' : p.1.val + 1 < n ∧ p.2.val + 1 < n := ⟨h1.choose, h2.choose⟩
          simp only [hp', and_self, ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hne_pair : (p.1, (⟨p.1.val + 1, hp'.1⟩ : Fin n)) ≠ (p.2, (⟨p.2.val + 1, hp'.2⟩ : Fin n)) := by
            intro h'; have hv := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h'; dsimp only at hv; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr ?_, mem_lowerInterval.mpr ?_⟩, ?_, ?_, ?_⟩
          · rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]; exact h1.choose_spec
          · rw [WeakLE, hinv_comm p.1 p.2 hp'.1 hp'.2 hsep]
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact h1.choose_spec
            · exact h2.choose_spec
          · rw [length, invSet_swap_adj, Finset.card_singleton]
          · rw [length, hinv_comm p.1 p.2 hp'.1 hp'.2 hsep, Finset.card_pair hne_pair]
          · rw [WeakLE, invSet_swap_adj, hinv_comm p.1 p.2 hp'.1 hp'.2 hsep]
            simp
        · rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨hi', hm1, hm2⟩
          simp only [hi', ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hne_pair : (i, (⟨i.val + 1, by omega⟩ : Fin n)) ≠ (i, (⟨i.val + 2, hi'⟩ : Fin n)) := by
            intro h'; have hv := congrArg (fun q : Fin n × Fin n ↦ q.2.val) h'; dsimp only at hv; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr ?_, mem_lowerInterval.mpr ?_⟩, ?_, ?_, ?_⟩
          · rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]; exact hm1
          · rw [WeakLE, invSet_three_cycle_left hi']
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          · rw [length, invSet_swap_adj, Finset.card_singleton]
          · rw [length, invSet_three_cycle_left hi', Finset.card_pair hne_pair]
          · rw [WeakLE, invSet_swap_adj, invSet_three_cycle_left hi']
            simp
        · rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨hi', hm1, hm2⟩
          simp only [hi', ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hne_pair : ((⟨i.val + 1, by omega⟩ : Fin n), (⟨i.val + 2, hi'⟩ : Fin n)) ≠ (i, (⟨i.val + 2, hi'⟩ : Fin n)) := by
            intro h'; have hv := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h'; dsimp only at hv; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_lowerInterval.mpr ?_, mem_lowerInterval.mpr ?_⟩, ?_, ?_, ?_⟩
          · rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]; exact hm1
          · rw [WeakLE, invSet_three_cycle_right hi']
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          · rw [length, invSet_swap_adj, Finset.card_singleton]
          · rw [length, invSet_three_cycle_right hi', Finset.card_pair hne_pair]
          · rw [WeakLE, invSet_swap_adj, invSet_three_cycle_right hi']
            simp
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_cr, hdisj_lr⟩),
      Finset.card_union_of_disjoint hdisj_cl, hcard_comm, hcard_left, hcard_right]
  change S_cov.card + adjValDescentCount π = 2 * (valDescentCount π).choose 2 + valInv2Count π
  omega

/-! ## Universal Poset Self-Duality Obstruction -/

/-- **Universal Poset Self-Duality Obstruction**:
if `Λ_π = [id, π]_R` is self-dual as a poset (`Λ_π ≅ Λ_π^{op}`), then the number of
contiguous 321-descents of `π` equals that of `π⁻¹`:
$$\mathrm{adjPosDescentCount}(\pi) = \mathrm{adjValDescentCount}(\pi).$$ -/
public theorem adjPosDescentCount_eq_val_of_isSelfDualLowerInterval {π : Perm (Fin n)}
    (hsd : IsSelfDualLowerInterval π) :
    adjPosDescentCount π = adjValDescentCount π := by
  obtain ⟨φ, hφ⟩ := exists_orderIso_inv_of_isSelfDualLowerInterval hsd
  have ⟨hd, hi2, hc12⟩ := orderIso_preserves_stats φ hφ
  have h1 := rank12CoverCount_add_adjValDescentCount π
  have h2 := rank12CoverCount_add_adjValDescentCount π⁻¹
  rw [hd, hi2, hc12] at h1
  unfold adjPosDescentCount
  omega

/-! ## Local Rank-1 Atom Up-Degree Profile Obstruction -/

private lemma comm_swap_adj {a b : Fin n} (ha : a.val + 1 < n) (hb : b.val + 1 < n)
    (h : b.val + 2 ≤ a.val) :
    Equiv.swap a ⟨a.val + 1, ha⟩ * Equiv.swap b ⟨b.val + 1, hb⟩ =
      Equiv.swap b ⟨b.val + 1, hb⟩ * Equiv.swap a ⟨a.val + 1, ha⟩ := by
  let a1 : Fin n := ⟨a.val + 1, ha⟩
  let b1 : Fin n := ⟨b.val + 1, hb⟩
  have hd1 : a ≠ b := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hd2 : a ≠ b1 := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [b1] at this; omega
  have hd3 : a1 ≠ b := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [a1] at this; omega
  have hd4 : a1 ≠ b1 := fun heq ↦ by have := congrArg Fin.val heq; dsimp only [a1, b1] at this; omega
  apply Equiv.Perm.ext; intro x
  change Equiv.swap a a1 (Equiv.swap b b1 x) = Equiv.swap b b1 (Equiv.swap a a1 x)
  by_cases hxb : x = b
  · subst hxb; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd2.symm hd4.symm,
      Equiv.swap_apply_of_ne_of_ne hd1.symm hd3.symm, Equiv.swap_apply_left]
  · by_cases hxb1 : x = b1
    · subst hxb1; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd1.symm hd3.symm,
        Equiv.swap_apply_of_ne_of_ne hd2.symm hd4.symm, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxb hxb1]
      by_cases hxa : x = a
      · subst hxa; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd3 hd4]
      · by_cases hxa1 : x = a1
        · subst hxa1; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd1 hd2]
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxa1, Equiv.swap_apply_of_ne_of_ne hxb hxb1]

private lemma invSet_comm_swaps_sym {a b : Fin n} (ha : a.val + 1 < n) (hb : b.val + 1 < n)
    (hsep : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val) :
    invSet (Equiv.swap a ⟨a.val + 1, ha⟩ * Equiv.swap b ⟨b.val + 1, hb⟩) =
      {(a, ⟨a.val + 1, ha⟩), (b, ⟨b.val + 1, hb⟩)} := by
  rcases hsep with h | h
  · exact invSet_comm_swaps ha hb h
  · rw [comm_swap_adj ha hb h, invSet_comm_swaps hb ha h, Finset.pair_comm]

open Classical in
/-- Number of rank-2 elements `v ∈ lowerInterval π` covering the rank-1 element `u`. -/
public noncomputable def rank1UpDegree (π u : Perm (Fin n)) : ℕ :=
  ((lowerInterval π).filter fun v ↦ length v = 2 ∧ u ≤ᵂ v).card

open Classical in
/-- Number of rank-1 elements in `lowerInterval π` with rank-1 up-degree `d`. -/
public noncomputable def rank1UpDegreeCount (π : Perm (Fin n)) (d : ℕ) : ℕ :=
  ((lowerInterval π).filter fun u ↦ length u = 1 ∧ rank1UpDegree π u = d).card

open Classical in
/-- Combinatorial up-degree of a value-descent index `i ∈ valDescentSet π`:
non-adjacent value descents `k` (`|k - i| ≥ 2`) plus 1 if `(i, i+2) ∈ invSet π`
plus 1 if `0 < i` and `(i-1, i+1) ∈ invSet π`. -/
public noncomputable def valDescentUpDeg (π : Perm (Fin n)) (i : Fin n) : ℕ :=
  ((valDescentSet π).filter fun k ↦ i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val).card +
  (if ∃ hi : i.val + 2 < n, (i, ⟨i.val + 2, hi⟩) ∈ invSet π then 1 else 0) +
  (if ∃ hi : 0 < i.val ∧ i.val + 1 < n,
      (⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi.2⟩) ∈ invSet π then 1 else 0)

open Classical in
/-- Number of value descents `i ∈ valDescentSet π` with combinatorial up-degree `d`. -/
public noncomputable def valDescentUpDegCount (π : Perm (Fin n)) (d : ℕ) : ℕ :=
  ((valDescentSet π).filter fun i ↦ valDescentUpDeg π i = d).card

/-- Poset self-duality of `Λ_π` preserves the multiset of rank-1 atom up-degrees
against `Λ_{π⁻¹}`. -/
public theorem rank1UpDegreeCount_eq_inv_of_isSelfDualLowerInterval {π : Perm (Fin n)}
    (hsd : IsSelfDualLowerInterval π) (d : ℕ) :
    rank1UpDegreeCount π d = rank1UpDegreeCount π⁻¹ d := by
  classical
  obtain ⟨φ, hφ⟩ := exists_orderIso_inv_of_isSelfDualLowerInterval hsd
  obtain ⟨hφ_len1, hφ_len2⟩ := orderIso_preserves_length_one_two φ hφ
  have hup_eq : ∀ u : { w : Perm (Fin n) // w ∈ lowerInterval π },
      rank1UpDegree π u.1 = rank1UpDegree π⁻¹ (φ u).1 := by
    intro u
    unfold rank1UpDegree
    refine Finset.card_bij (fun v hv ↦ (φ ⟨v, (Finset.mem_filter.mp hv).1⟩).1) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvm, hv2, huv⟩
      exact Finset.mem_filter.mpr
        ⟨(φ ⟨v, hvm⟩).2, (hφ_len2 ⟨v, hvm⟩).mpr hv2, (hφ u ⟨v, hvm⟩).mp huv⟩
    · intro v₁ _ v₂ _ heq
      exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwm, hw2, huw⟩
      let v := φ.symm ⟨w, hwm⟩
      refine ⟨v.1, Finset.mem_filter.mpr ⟨v.2, (hφ_len2 v).mp (by simpa [v] using hw2),
        (hφ u v).mpr (by simpa [v] using huw)⟩, by simp [v]⟩
  unfold rank1UpDegreeCount
  refine Finset.card_bij (fun u hu ↦ (φ ⟨u, (Finset.mem_filter.mp hu).1⟩).1) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hum, hu1, hud⟩
    exact Finset.mem_filter.mpr
      ⟨(φ ⟨u, hum⟩).2, (hφ_len1 ⟨u, hum⟩).mpr hu1, by rw [← hup_eq ⟨u, hum⟩]; exact hud⟩
  · intro u₁ _ u₂ _ heq
    exact congrArg Subtype.val (φ.injective (Subtype.ext heq))
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwm, hw1, hwd⟩
    let u := φ.symm ⟨w, hwm⟩
    refine ⟨u.1, Finset.mem_filter.mpr ⟨u.2, (hφ_len1 u).mp (by simpa [u] using hw1), ?_⟩,
      by simp [u]⟩
    rw [hup_eq u]
    simpa [u] using hwd

private lemma invSet_three_cycle_left_hi {i : Fin n} (hi : i.val + 1 < n) (hi2 : i.val + 2 < n) :
    invSet (Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hi2⟩) =
      {(i, ⟨i.val + 1, hi⟩), (i, ⟨i.val + 2, hi2⟩)} := by
  have h3 := invSet_three_cycle_left (i := i) hi2
  have heq_sw : Equiv.swap i ⟨i.val + 1, by omega⟩ *
      Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, hi2⟩ =
      Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hi2⟩ := rfl
  rw [heq_sw] at h3
  exact h3

private lemma invSet_three_cycle_right_hi {i : Fin n} (hi0 : 0 < i.val) (hi : i.val + 1 < n) :
    invSet (Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val - 1, by omega⟩ i) =
      {(i, ⟨i.val + 1, hi⟩), (⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi⟩)} := by
  let iPrev : Fin n := ⟨i.val - 1, by omega⟩
  have hiPrev2 : iPrev.val + 2 < n := by dsimp [iPrev]; omega
  have h3 := invSet_three_cycle_right (i := iPrev) hiPrev2
  have heq_sw : Equiv.swap ⟨iPrev.val + 1, by omega⟩ ⟨iPrev.val + 2, hiPrev2⟩ *
      Equiv.swap iPrev ⟨iPrev.val + 1, by omega⟩ =
      Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val - 1, by omega⟩ i := by
    have ha : (⟨iPrev.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [iPrev]; omega)
    have hb : (⟨iPrev.val + 2, hiPrev2⟩ : Fin n) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (by dsimp [iPrev]; omega)
    have hc : iPrev = ⟨i.val - 1, by omega⟩ := rfl
    rw [ha, hb, hc]
  rw [heq_sw] at h3
  rw [h3]
  congr 1
  · exact Prod.ext (Fin.ext (by dsimp [iPrev]; omega)) (Fin.ext (by dsimp [iPrev]; omega))
  · congr 1
    exact Prod.ext rfl (Fin.ext (by dsimp [iPrev]; omega))

/-- Exact combinatorial formula for the rank-1 atom up-degree in `Λ_π`:
for `i ∈ valDescentSet π`, `rank1UpDegree π s_i = valDescentUpDeg π i`. -/
public theorem rank1UpDegree_swap_adj {π : Perm (Fin n)} {i : Fin n} (hi : i.val + 1 < n)
    (hmem : (i, ⟨i.val + 1, hi⟩) ∈ invSet π) :
    rank1UpDegree π (Equiv.swap i ⟨i.val + 1, hi⟩) = valDescentUpDeg π i := by
  classical
  let s := Equiv.swap i ⟨i.val + 1, hi⟩
  let S := (lowerInterval π).filter fun v ↦ length v = 2 ∧ s ≤ᵂ v
  let K_comm := (valDescentSet π).filter fun k ↦ i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val
  let S_comm : Finset (Perm (Fin n)) := K_comm.image fun k ↦
    if hk : k.val + 1 < n then s * Equiv.swap k ⟨k.val + 1, hk⟩ else 1
  let P_left : Prop := ∃ hi2 : i.val + 2 < n, (i, ⟨i.val + 2, hi2⟩) ∈ invSet π
  let P_right : Prop := ∃ hi' : 0 < i.val ∧ i.val + 1 < n,
    (⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi'.2⟩) ∈ invSet π
  let S_left : Finset (Perm (Fin n)) :=
    if hL : P_left then
      {s * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hL.choose⟩}
    else ∅
  let S_right : Finset (Perm (Fin n)) :=
    if hR : P_right then
      {s * Equiv.swap ⟨i.val - 1, by omega⟩ i}
    else ∅
  have hS_comm_card : S_comm.card = K_comm.card := by
    rw [Finset.card_image_of_injOn]
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1_mem := Finset.mem_filter.mp hk₁
    have hk2_mem := Finset.mem_filter.mp hk₂
    have hk1_lt : k₁.val + 1 < n := (Finset.mem_filter.mp hk1_mem.1).2.choose
    have hk2_lt : k₂.val + 1 < n := (Finset.mem_filter.mp hk2_mem.1).2.choose
    simp only [hk1_lt, hk2_lt, ↓reduceDIte] at heq
    have hinv := congrArg invSet heq
    rw [invSet_comm_swaps_sym hi hk1_lt hk1_mem.2, invSet_comm_swaps_sym hi hk2_lt hk2_mem.2] at hinv
    have hk1_in : (k₁, (⟨k₁.val + 1, hk1_lt⟩ : Fin n)) ∈
        ({(i, (⟨i.val + 1, hi⟩ : Fin n)), (k₂, (⟨k₂.val + 1, hk2_lt⟩ : Fin n))} :
          Finset (Fin n × Fin n)) := by
      rw [← hinv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk1_in
    rcases hk1_in with ⟨h1, _⟩ | ⟨h1, _⟩
    · exfalso; rw [h1] at hk1_mem; omega
    · exact h1
  have hS_left_card : S_left.card = if P_left then 1 else 0 := by
    by_cases hL : P_left <;> simp [S_left, hL]
  have hS_right_card : S_right.card = if P_right then 1 else 0 := by
    by_cases hR : P_right <;> simp [S_right, hR]
  have hdisj_cl : Disjoint S_comm S_left := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨k, hk, rfl⟩
    have hk_mem := Finset.mem_filter.mp hk
    have hk_lt : k.val + 1 < n := (Finset.mem_filter.mp hk_mem.1).2.choose
    by_cases hL : P_left
    · simp only [S_left, hL, ↓reduceDIte, Finset.mem_singleton] at hv2
      simp only [hk_lt, ↓reduceDIte] at hv2
      have hinv := congrArg invSet hv2
      rw [invSet_comm_swaps_sym hi hk_lt hk_mem.2,
        show s * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hL.choose⟩ =
          Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hL.choose⟩ from rfl,
        invSet_three_cycle_left_hi hi hL.choose] at hinv
      have hpair : (i, (⟨i.val + 2, hL.choose⟩ : Fin n)) ∈
          ({(i, (⟨i.val + 1, hi⟩ : Fin n)), (k, (⟨k.val + 1, hk_lt⟩ : Fin n))} :
            Finset (Fin n × Fin n)) := by
        rw [hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have h2v := congrArg Fin.val h2; dsimp at h2v; omega
      · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v; omega
    · simp [S_left, hL] at hv2
  have hdisj_cr : Disjoint S_comm S_right := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨k, hk, rfl⟩
    have hk_mem := Finset.mem_filter.mp hk
    have hk_lt : k.val + 1 < n := (Finset.mem_filter.mp hk_mem.1).2.choose
    by_cases hR : P_right
    · have hi0 : 0 < i.val := hR.choose.1
      simp only [S_right, hR, ↓reduceDIte, Finset.mem_singleton] at hv2
      simp only [hk_lt, ↓reduceDIte] at hv2
      have hinv := congrArg invSet hv2
      rw [invSet_comm_swaps_sym hi hk_lt hk_mem.2,
        show s * Equiv.swap ⟨i.val - 1, by omega⟩ i =
          Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val - 1, by omega⟩ i from rfl,
        invSet_three_cycle_right_hi hR.choose.1 hi] at hinv
      have hpair : ((⟨i.val - 1, by omega⟩ : Fin n), (⟨i.val + 1, hi⟩ : Fin n)) ∈
          ({(i, (⟨i.val + 1, hi⟩ : Fin n)), (k, (⟨k.val + 1, hk_lt⟩ : Fin n))} :
            Finset (Fin n × Fin n)) := by
        rw [hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h1v := congrArg Fin.val h1; dsimp at h1v; omega
      · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v; omega
    · simp [S_right, hR] at hv2
  have hdisj_lr : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    by_cases hL : P_left <;> by_cases hR : P_right
    · simp only [S_left, S_right, hL, hR, ↓reduceDIte, Finset.mem_singleton] at hv1 hv2
      rw [hv1] at hv2
      have hinv := congrArg invSet hv2
      rw [show s * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hL.choose⟩ =
          Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val + 1, hi⟩ ⟨i.val + 2, hL.choose⟩ from rfl,
        show s * Equiv.swap ⟨i.val - 1, by omega⟩ i =
          Equiv.swap i ⟨i.val + 1, hi⟩ * Equiv.swap ⟨i.val - 1, by omega⟩ i from rfl,
        invSet_three_cycle_left_hi hi hL.choose, invSet_three_cycle_right_hi hR.choose.1 hi] at hinv
      have hpair : (i, (⟨i.val + 2, hL.choose⟩ : Fin n)) ∈
          ({(i, (⟨i.val + 1, hi⟩ : Fin n)),
            ((⟨i.val - 1, by omega⟩ : Fin n), (⟨i.val + 1, hi⟩ : Fin n))} :
            Finset (Fin n × Fin n)) := by
        rw [← hinv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        (have := congrArg Fin.val h2; dsimp at this; omega)
    · simp [S_right, hR] at hv2
    · simp [S_left, hL] at hv1
    · simp [S_left, hL] at hv1
  have hunion : S = S_comm ∪ S_left ∪ S_right := by
    ext v
    rw [Finset.mem_union, Finset.mem_union]
    constructor
    · intro hv
      rcases Finset.mem_filter.mp hv with ⟨hvm, hv2, hsv⟩
      have hv_sub : invSet v ⊆ invSet π := mem_lowerInterval.mp hvm
      have hs_mem : (i, ⟨i.val + 1, hi⟩) ∈ invSet v := by
        have hsub : invSet s ⊆ invSet v := hsv
        rw [invSet_swap_adj, Finset.singleton_subset_iff] at hsub
        exact hsub
      rcases length_eq_two_classification hv2 with
        ⟨a, b, ha, hb, hab, hveq⟩ | ⟨a, ha, hveq⟩ | ⟨a, ha, hveq⟩
      · left; left
        rw [hveq] at hs_mem hv_sub ⊢
        rw [invSet_comm_swaps ha hb hab] at hs_mem hv_sub
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs_mem
        rcases hs_mem with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hb_in : b ∈ valDescentSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hv_sub (by simp)⟩
          refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_in, Or.inl hab⟩, ?_⟩
          simp [hb, s]
        · have ha_in : a ∈ valDescentSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hv_sub (by simp)⟩
          refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_in, Or.inr hab⟩, ?_⟩
          simp only [ha, ↓reduceDIte]
          exact comm_swap_adj hi ha hab
      · left; right
        rw [hveq] at hs_mem hv_sub ⊢
        rw [invSet_three_cycle_left ha] at hs_mem hv_sub
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs_mem
        have hai : a = i := by
          rcases hs_mem with ⟨h, _⟩ | ⟨h1, h2⟩
          · exact h.symm
          · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        subst hai
        have hL : P_left := ⟨ha, hv_sub (by simp)⟩
        simp only [S_left, hL, ↓reduceDIte, Finset.mem_singleton]
        rfl
      · right
        rw [hveq] at hs_mem hv_sub ⊢
        rw [invSet_three_cycle_right ha] at hs_mem hv_sub
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs_mem
        have ha_val : a.val + 1 = i.val := by
          rcases hs_mem with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact (congrArg Fin.val h1).symm
          · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
        have hR : P_right := ⟨⟨by omega, hi⟩, by
          have hm := hv_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          convert hm using 1
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
        simp only [S_right, hR, ↓reduceDIte, Finset.mem_singleton]
        congr 2 <;> apply Fin.ext <;> (dsimp; omega)
    · intro hv
      rcases hv with (hv | hv) | hv
      · rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
        have hk_mem := Finset.mem_filter.mp hk
        have hk_lt : k.val + 1 < n := (Finset.mem_filter.mp hk_mem.1).2.choose
        have hk_inv : (k, ⟨k.val + 1, hk_lt⟩) ∈ invSet π :=
          (Finset.mem_filter.mp hk_mem.1).2.choose_spec
        simp only [hk_lt, ↓reduceDIte]
        have hinv := invSet_comm_swaps_sym hi hk_lt hk_mem.2
        have hne : (i, (⟨i.val + 1, hi⟩ : Fin n)) ≠ (k, ⟨k.val + 1, hk_lt⟩) := by
          intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp at this; omega
        refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_, ?_⟩
        · rw [WeakLE, hinv]
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> assumption
        · rw [length, hinv, Finset.card_pair hne]
        · rw [WeakLE, invSet_swap_adj, hinv]; simp
      · by_cases hL : P_left
        · simp only [S_left, hL, ↓reduceDIte, Finset.mem_singleton] at hv
          subst hv
          have h3L := invSet_three_cycle_left_hi hi hL.choose
          have hne : (i, (⟨i.val + 1, hi⟩ : Fin n)) ≠ (i, ⟨i.val + 2, hL.choose⟩) := by
            intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp at this; omega
          refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_, ?_⟩
          · rw [WeakLE, h3L]
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hmem
            · exact hL.choose_spec
          · rw [length, h3L, Finset.card_pair hne]
          · rw [WeakLE, invSet_swap_adj, h3L]; simp
        · simp [S_left, hL] at hv
      · by_cases hR : P_right
        · have hi0 : 0 < i.val := hR.choose.1
          simp only [S_right, hR, ↓reduceDIte, Finset.mem_singleton] at hv
          subst hv
          have h3R := invSet_three_cycle_right_hi hR.choose.1 hi
          have hne : (i, (⟨i.val + 1, hi⟩ : Fin n)) ≠ (⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi⟩) := by
            intro h; have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp at this; omega
          refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_, ?_⟩
          · rw [WeakLE, h3R]
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hmem
            · exact hR.choose_spec
          · rw [length, h3R, Finset.card_pair hne]
          · rw [WeakLE, invSet_swap_adj, h3R]; simp
        · simp [S_right, hR] at hv
  change S.card = valDescentUpDeg π i
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_cr, hdisj_lr⟩),
    Finset.card_union_of_disjoint hdisj_cl, hS_comm_card, hS_left_card, hS_right_card]
  rfl

/-- Exact combinatorial identity: `rank1UpDegreeCount π d = valDescentUpDegCount π d`. -/
public theorem rank1UpDegreeCount_eq_valDescentUpDegCount (π : Perm (Fin n)) (d : ℕ) :
    rank1UpDegreeCount π d = valDescentUpDegCount π d := by
  classical
  unfold rank1UpDegreeCount valDescentUpDegCount
  symm
  refine Finset.card_bij
    (fun i hi ↦ Equiv.swap i ⟨i.val + 1, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.choose⟩)
    ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_des, hdeg⟩
    have hmem := (Finset.mem_filter.mp hi_des).2
    have hilt := hmem.choose
    have hinv := hmem.choose_spec
    refine Finset.mem_filter.mpr ⟨mem_lowerInterval.mpr ?_, ?_, ?_⟩
    · rw [WeakLE, invSet_swap_adj, Finset.singleton_subset_iff]; exact hinv
    · rw [length, invSet_swap_adj, Finset.card_singleton]
    · rw [rank1UpDegree_swap_adj hilt hinv]; exact hdeg
  · intro i₁ hi₁ i₂ hi₂ heq
    have hinv := congrArg invSet heq
    rw [invSet_swap_adj, invSet_swap_adj, Finset.singleton_inj] at hinv
    exact congrArg Prod.fst hinv
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hum, hu1, hdeg⟩
    rcases exists_swap_adj_of_length_eq_one hu1 with ⟨i, hi, rfl⟩
    have hinv : (i, ⟨i.val + 1, hi⟩) ∈ invSet π := by
      have hsub : invSet (Equiv.swap i ⟨i.val + 1, hi⟩) ⊆ invSet π := mem_lowerInterval.mp hum
      rw [invSet_swap_adj, Finset.singleton_subset_iff] at hsub
      exact hsub
    have hi_des : i ∈ valDescentSet π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hinv⟩
    have hdeg' : valDescentUpDeg π i = d := by
      rw [← rank1UpDegree_swap_adj hi hinv]; exact hdeg
    exact ⟨i, Finset.mem_filter.mpr ⟨hi_des, hdeg'⟩, rfl⟩

/-- **Refined Rank-1 Atom Up-Degree Profile Obstruction for Poset Self-Duality**:
if `Λ_π = [id, π]_R` is self-dual as a poset (`Λ_π ≅ Λ_π^{op}`), then for every `d : ℕ`,
`valDescentUpDegCount π d = valDescentUpDegCount π⁻¹ d`.
This strictly refines `adjPosDescentCount_eq_val_of_isSelfDualLowerInterval` and resolves
cases where `adjPosDescentCount π = adjValDescentCount π` (such as `muPerm 1` and `alphaPerm 2`). -/
public theorem valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval {π : Perm (Fin n)}
    (hsd : IsSelfDualLowerInterval π) (d : ℕ) :
    valDescentUpDegCount π d = valDescentUpDegCount π⁻¹ d := by
  rw [← rank1UpDegreeCount_eq_valDescentUpDegCount,
    ← rank1UpDegreeCount_eq_valDescentUpDegCount]
  exact rank1UpDegreeCount_eq_inv_of_isSelfDualLowerInterval hsd d

/-- Computable Boolean predicate deciding whether `i ∈ valDescentSet π`. -/
public def valDescentB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) : Bool :=
  if hi : i.val + 1 < n then decide (π.symm ⟨i.val + 1, hi⟩ < π.symm i) else false

private lemma mem_valDescentSet_iff_valDescentB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    i ∈ valDescentSet π ↔ valDescentB π i = true := by
  unfold valDescentSet valDescentB
  rw [Finset.mem_filter]
  by_cases hi : i.val + 1 < n
  · constructor
    · rintro ⟨_, _, hmem⟩
      rw [mem_invSet_mk] at hmem
      simp only [hi, ↓reduceDIte, decide_eq_true_eq]
      exact hmem.2
    · intro h
      simp only [hi, ↓reduceDIte, decide_eq_true_eq] at h
      refine ⟨Finset.mem_univ _, hi, ?_⟩
      rw [mem_invSet_mk]
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), h⟩
  · simp [hi]

/-- Computable Boolean predicate deciding whether `i ∈ adjValDescentSet π`. -/
public def adjValDescentB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) : Bool :=
  if hi : i.val + 2 < n then
    decide (π.symm ⟨i.val + 1, by omega⟩ < π.symm i ∧
      π.symm ⟨i.val + 2, hi⟩ < π.symm ⟨i.val + 1, by omega⟩)
  else false

private lemma mem_adjValDescentSet_iff_adjValDescentB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    i ∈ adjValDescentSet π ↔ adjValDescentB π i = true := by
  unfold adjValDescentSet adjValDescentB
  rw [Finset.mem_filter]
  by_cases hi : i.val + 2 < n
  · constructor
    · rintro ⟨_, _, h1, h2⟩
      rw [mem_invSet_mk] at h1 h2
      simp only [hi, ↓reduceDIte, decide_eq_true_eq]
      exact ⟨h1.2, h2.2⟩
    · intro h
      simp only [hi, ↓reduceDIte, decide_eq_true_eq] at h
      refine ⟨Finset.mem_univ _, hi, ?_, ?_⟩
      · rw [mem_invSet_mk]; exact ⟨Fin.lt_def.mpr (by dsimp; omega), h.1⟩
      · rw [mem_invSet_mk]; exact ⟨Fin.lt_def.mpr (by dsimp; omega), h.2⟩
  · simp [hi]

/-- Computable number of adjacent value-descent pairs of `π` (`= adjValDescentCount π`). -/
public def adjValDescentCountB {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i ↦ adjValDescentB π i).card

public lemma adjValDescentCount_eq_adjValDescentCountB {n : ℕ} (π : Perm (Fin n)) :
    adjValDescentCount π = adjValDescentCountB π := by
  classical
  unfold adjValDescentCount adjValDescentCountB
  congr 1
  ext i
  simp [mem_adjValDescentSet_iff_adjValDescentB]

private lemma ite_exists_eq_dite_ite {R P : Prop} {Q : P → Prop}
    [Decidable R] [Decidable P] [∀ h, Decidable (Q h)]
    (hiff : R ↔ ∃ h : P, Q h) :
    (if R then (1 : ℕ) else 0) = (if h : P then if Q h then 1 else 0 else 0) := by
  by_cases hp : P
  · by_cases hq : Q hp
    · have hr : R := hiff.mpr ⟨hp, hq⟩
      simp [hp, hq, hr]
    · have hnr : ¬ R := fun hr ↦ hq (hiff.mp hr).2
      simp [hp, hq, hnr]
  · have hnr : ¬ R := fun hr ↦ hp (hiff.mp hr).1
    simp [hp, hnr]

/-- Computable `valDescentUpDeg π i` avoiding `O(n^4)` `invSet` construction. -/
public def valDescentUpDegB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun k ↦
      valDescentB π k && decide (i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val)).card +
  (if hi : i.val + 2 < n then
      if π.symm ⟨i.val + 2, hi⟩ < π.symm i then 1 else 0 else 0) +
  (if hi : 0 < i.val ∧ i.val + 1 < n then
      if π.symm ⟨i.val + 1, hi.2⟩ < π.symm ⟨i.val - 1, by omega⟩ then 1 else 0 else 0)

private lemma valDescentUpDeg_eq_valDescentUpDegB {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    valDescentUpDeg π i = valDescentUpDegB π i := by
  classical
  unfold valDescentUpDeg valDescentUpDegB
  have h1 : ((valDescentSet π).filter fun k ↦ i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) =
      (Finset.univ : Finset (Fin n)).filter fun k ↦
        valDescentB π k && decide (i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) := by
    ext k
    simp [mem_valDescentSet_iff_valDescentB]
  have h2 : (if ∃ hi : i.val + 2 < n, (i, ⟨i.val + 2, hi⟩) ∈ invSet π then 1 else 0) =
      (if hi : i.val + 2 < n then
        if π.symm ⟨i.val + 2, hi⟩ < π.symm i then 1 else 0 else 0) :=
    ite_exists_eq_dite_ite ⟨fun ⟨hi, hmem⟩ ↦ ⟨hi, (mem_invSet_mk.mp hmem).2⟩,
      fun ⟨hi, hlt⟩ ↦ ⟨hi, mem_invSet_mk.mpr ⟨Fin.lt_def.mpr (by dsimp; omega), hlt⟩⟩⟩
  have h3 : (if ∃ hi : 0 < i.val ∧ i.val + 1 < n,
        (⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi.2⟩) ∈ invSet π then 1 else 0) =
      (if hi : 0 < i.val ∧ i.val + 1 < n then
        if π.symm ⟨i.val + 1, hi.2⟩ < π.symm ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) :=
    ite_exists_eq_dite_ite ⟨fun ⟨hi, hmem⟩ ↦ ⟨hi, (mem_invSet_mk.mp hmem).2⟩,
      fun ⟨hi, hlt⟩ ↦ ⟨hi, mem_invSet_mk.mpr
        ⟨Fin.lt_def.mpr (by dsimp; have := hi.1; omega), hlt⟩⟩⟩
  rw [h1, h2, h3]

/-- Computable `valDescentUpDegCount π d`. -/
public def valDescentUpDegCountB {n : ℕ} (π : Perm (Fin n)) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i ↦
      valDescentB π i && decide (valDescentUpDegB π i = d)).card

public lemma valDescentUpDegCount_eq_valDescentUpDegCountB {n : ℕ} (π : Perm (Fin n)) (d : ℕ) :
    valDescentUpDegCount π d = valDescentUpDegCountB π d := by
  classical
  unfold valDescentUpDegCount valDescentUpDegCountB
  congr 1
  ext i
  simp [mem_valDescentSet_iff_valDescentB, valDescentUpDeg_eq_valDescentUpDegB]

/-- Decidable certificate for non-self-duality via `adjValDescentCountB` mismatch (`π` vs `π⁻¹`). -/
public theorem not_isSelfDualLowerInterval_of_adjValDescentCountB_ne {n : ℕ} {π : Perm (Fin n)}
    (h : adjValDescentCountB π⁻¹ ≠ adjValDescentCountB π) :
    ¬ IsSelfDualLowerInterval π := by
  intro hsd
  have heq := adjPosDescentCount_eq_val_of_isSelfDualLowerInterval hsd
  unfold adjPosDescentCount at heq
  rw [adjValDescentCount_eq_adjValDescentCountB, adjValDescentCount_eq_adjValDescentCountB] at heq
  exact h heq

/-- Decidable certificate for non-self-duality via rank-1 up-degree profile mismatch (`π` vs `π⁻¹`). -/
public theorem not_isSelfDualLowerInterval_of_valDescentUpDegCountB_ne {n : ℕ} {π : Perm (Fin n)}
    (d : ℕ) (h : valDescentUpDegCountB π d ≠ valDescentUpDegCountB π⁻¹ d) :
    ¬ IsSelfDualLowerInterval π := by
  intro hsd
  have heq := valDescentUpDegCount_eq_inv_of_isSelfDualLowerInterval hsd d
  rw [valDescentUpDegCount_eq_valDescentUpDegCountB,
    valDescentUpDegCount_eq_valDescentUpDegCountB] at heq
  exact h heq

end WeakBruhat
