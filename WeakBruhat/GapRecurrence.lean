/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.InversionCode
public import WeakBruhat.MinimumBatches

/-!
# Deletion directly on mixed radix indices

At each step k is the index of the prefix still to scan, h is the
smallest digit already seen, and r and p describe the suffix after
deletion. A prefix of index l joined to that suffix has index l*p+r.
The equations below prove this invariant for all eligible deletions.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion.Code

open SignedInsertion BitFields

def term (n j x : ℕ) :=
  (cap (j+1) x <<< (bits * (n-1-j))) + (skip j x <<< (bits * (n-j)))

def scan (n : ℕ) (t : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | j+1, k, r, p, h =>
    let d := k % (j+1)
    let l := k / (j+1)
    let w := if h ≤ d then 0 else term n j (t (l*p+r))
    if d == 0 then w else w + scan n t j l ((d-1)*p+r) (p*j) (min h d)

def group (n : ℕ) (t : ℕ → ℕ) (k : ℕ) :=
  let r := scan n t n k 0 1 n
  r + (slot lane r 0 <<< (lane*n))

variable {n m p r h : ℕ} {a : Fin (n+1) → ℕ} {t : ℕ → ℕ}

def part (t : ℕ → ℕ) (a : Fin (n+1) → ℕ) (i : ℕ) :=
  if hi : i < n+1 then
    let j : Fin (n+1) := ⟨i, hi⟩
    if Record a j then term (n+1) i (t (key (a ∘ j.succAbove))) else 0
  else 0

def total (t : ℕ → ℕ) (a : Fin (n+1) → ℕ) (m : ℕ) :=
  ((List.range m).map (part t a)).sum

lemma part_fin (t : ℕ → ℕ) (a : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    part t a i.val = if Record a i then term (n+1) i.val (t (key (a ∘ i.succAbove)))
      else 0 := by
  simp only [part, i.isLt, ↓reduceDIte]

def Suffix (a : Fin (n+1) → ℕ) (m r p : ℕ) : Prop :=
  ∀ j, m = j+1 → ∀ c : ℕ → ℕ, (∀ i, j ≤ i → i < n → c i = digits a (i+1)-1) →
    pref c n = pref c j * p + r

def Least (a : Fin (n+1) → ℕ) (m h : ℕ) : Prop :=
  ∀ i < m, digits a i < h ↔ ∀ j, m ≤ j → j < n+1 → digits a i < digits a j

lemma Suffix.step (hr : Suffix a (m+1) r p) (hm : m < n+1) :
    Suffix a m ((digits a m-1)*p+r) (p*m) := by
  intro j hj c hc
  subst m
  rw [hr _ rfl c (fun i hi hlt ↦ hc i (by omega) hlt), pref,
    hc j le_rfl (by omega)]
  ring

lemma Least.step (hh : Least a (m+1) h) (hm : m < n+1) :
    Least a m (min h (digits a m)) := by
  intro i hi
  rw [lt_min_iff, hh i (by omega)]
  constructor
  · rintro ⟨hp, hd⟩ j hj hjn
    rcases hj.eq_or_lt with rfl | hj
    · exact hd
    · exact hp j hj hjn
  · intro hp
    exact ⟨fun j hj hjn ↦ hp j (by omega) hjn, hp m le_rfl hm⟩

lemma Suffix.deletion (hr : Suffix a (m+1) r p) (hm : m < n+1)
    (hi : Record a ⟨m, hm⟩) :
    key (a ∘ (⟨m, hm⟩ : Fin (n+1)).succAbove) = pref (digits a) m * p + r := by
  rw [key, hr m rfl _ (fun _ hle hlt ↦ erase_right hi hle hlt),
    pref_congr (fun _ hlt ↦ erase_left hi hlt)]

lemma from_minimum (ha : Function.Injective a) (hr : Suffix a (m+1) r p)
    (hh : Least a (m+1) h) (hm : m < n+1) :
    (if h ≤ digits a m then 0 else term (n+1) m (t (pref (digits a) m*p+r))) =
    part t a m := by
  let i : Fin (n+1) := ⟨m, hm⟩
  have hi : Record a i ↔ digits a m < h := (record_nat ha i).trans (hh m (by omega)).symm
  rw [part_fin t a i]
  by_cases hd : h ≤ digits a m
  · rw [ite_eq_left hd, ite_eq_right (mt hi.mp (not_lt.mpr hd))]
  · have hy := hi.mpr (not_le.mp hd)
    rw [ite_eq_right hd, ite_eq_left hy, hr.deletion hm hy]

lemma total_of_zero (t : ℕ → ℕ) (ha : Function.Injective a)
    (hm : m < n+1) (hd : digits a m = 0) : total t a m = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have him := List.mem_range.mp hi
  let j : Fin (n+1) := ⟨i, by omega⟩
  rw [part_fin t a j, ite_eq_right]
  intro hr
  have h := (record_nat ha j).mp hr m him hm
  omega

lemma scan_eq (t : ℕ → ℕ) (ha : Function.Injective a) (hm : m ≤ n+1)
    (hr : Suffix a m r p) (hh : Least a m h) :
    scan (n+1) t m (pref (digits a) m) r p h = total t a m := by
  induction m generalizing r p h with
  | zero => simp [scan, total]
  | succ m ih =>
    have hs : total t a (m+1) = part t a m + total t a m := by
      rw [total, List.range_succ, List.map_append, List.sum_append, add_comm]
      simp [total]
    rw [scan, quotient, remainder]
    rw [from_minimum ha hr hh hm, hs]
    by_cases hd : digits a m = 0
    · rw [total_of_zero t ha hm hd, add_zero, ite_eq_left (beq_iff_eq.mpr hd)]
    · rw [ite_eq_right (mt beq_iff_eq.mp hd),
        ih (by omega) (hr.step hm) (hh.step hm)]

theorem scan_full (t : ℕ → ℕ) (ha : Function.Injective a) :
    scan (n+1) t (n+1) (key a) 0 1 (n+1) = total t a (n+1) := by
  refine scan_eq t ha le_rfl ?_ ?_
  · intro j hj c _
    rw [show j = n by omega, mul_one, add_zero]
  · intro i hi
    exact ⟨fun _ j hj hlt ↦ False.elim (by omega),
      fun _ ↦ lt_of_le_of_lt (digits_le _ _) hi⟩

end WeakBruhat.MinimumInsertion.Code
