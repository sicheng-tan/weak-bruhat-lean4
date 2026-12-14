/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumInsertion

/-!
# An inversion code for right-to-left maximum deletion

Digit i counts earlier letters larger than the letter at i. A deletable
position is exactly a strict right-to-left minimum of these digits.
After deletion all digits to its right decrease by one and all earlier
digits are unchanged. The mixed radix code lies in [0, n!).
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion.Code

variable {n : ℕ} {a : Fin n → ℕ}

def larger (a : Fin n → ℕ) (i : Fin n) :=
  Finset.univ.filter (fun j ↦ j < i ∧ a i < a j)

def digits (a : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then (larger a ⟨i, h⟩).card else 0

lemma digits_fin (a : Fin n → ℕ) (i : Fin n) : digits a i.val = (larger a i).card :=
  by simp only [digits, i.isLt, ↓reduceDIte]

@[simp] lemma mem_larger {i j : Fin n} : j ∈ larger a i ↔ j < i ∧ a i < a j := by
  simp [larger]

lemma digits_le (a : Fin n → ℕ) (i : ℕ) : digits a i ≤ i := by
  unfold digits
  split
  · have hs : larger a ⟨i, ‹i < n›⟩ ⊆ Finset.Iio ⟨i, ‹i < n›⟩ :=
      fun _ h ↦ Finset.mem_Iio.mpr (mem_larger.mp h).1
    simpa only [Fin.card_Iio] using Finset.card_le_card hs
  · exact Nat.zero_le _

lemma record_iff (ha : Function.Injective a) (i : Fin n) :
    Record a i ↔ ∀ j : Fin n, i < j → digits a i.val < digits a j.val := by
  constructor
  · intro h j hij
    rw [digits_fin, digits_fin]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hki, hik⟩ := mem_larger.mp hk
      exact mem_larger.mpr ⟨hki.trans hij, (h j hij).trans hik⟩
    · intro he
      exact (lt_irrefl i) (mem_larger.mp (he (mem_larger.mpr ⟨hij, h j hij⟩))).1
  · intro h j hij
    by_contra! hle
    have hij' := hle.lt_of_ne (fun he ↦ hij.ne (ha he))
    let s := Finset.univ.filter (fun k ↦ i < k ∧ a i < a k)
    have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hij'⟩⟩
    let l := s.min' hs
    obtain ⟨hil, hil'⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hh := h l hil
    rw [digits_fin, digits_fin] at hh
    apply not_lt_of_ge _ hh
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hkl, hlk⟩ := mem_larger.mp hk
    have hik := hil'.trans hlk
    refine mem_larger.mpr ⟨?_, hik⟩
    by_contra! hle'
    have hlt : i < k := hle'.lt_of_ne (fun he ↦ hik.ne (congrArg a he))
    have hlk' : l ≤ k := s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hik⟩)
    exact hkl.not_ge hlk'

theorem record_nat (ha : Function.Injective a) (i : Fin n) :
    Record a i ↔ ∀ j : ℕ, i.val < j → j < n → digits a i.val < digits a j := by
  rw [record_iff ha]
  exact ⟨fun h j hj hn ↦ h ⟨j, hn⟩ hj, fun h j hj ↦ h _ hj j.isLt⟩

lemma digits_erase (a : Fin (n+1) → ℕ) (i : Fin (n+1)) (hi : Record a i) (j : Fin n) :
    digits a (i.succAbove j).val = (if i < i.succAbove j then 1 else 0) +
      digits (a ∘ i.succAbove) j.val := by
  rw [digits_fin, digits_fin, larger, larger, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succAbove _ i]
  congr 1
  · by_cases h : i < i.succAbove j
    · simp only [h, hi _ h, and_self, ↓reduceIte]
    · simp [h]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Fin.succAbove_lt_succAbove_iff, Function.comp_apply]

lemma erase_left {a : Fin (n+1) → ℕ} {i : Fin (n+1)} (hi : Record a i)
    {j : ℕ} (hj : j < i.val) :
    digits (a ∘ i.succAbove) j = digits a j := by
  let k : Fin n := ⟨j, by omega⟩
  have h := digits_erase a i hi k
  have hk : k.castSucc < i := hj
  rw [Fin.succAbove_of_castSucc_lt _ _ hk, ite_eq_right (not_lt.mpr hk.le),
    zero_add, Fin.val_castSucc] at h
  exact h.symm

lemma erase_right {a : Fin (n+1) → ℕ} {i : Fin (n+1)} (hi : Record a i)
    {j : ℕ} (hij : i.val ≤ j) (hj : j < n) :
    digits (a ∘ i.succAbove) j = digits a (j+1)-1 := by
  let k : Fin n := ⟨j, hj⟩
  have h := digits_erase a i hi k
  have hk : i ≤ k.castSucc := hij
  have hh : i < k.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le hij)
  rw [Fin.succAbove_of_le_castSucc _ _ hk, ite_eq_left hh, Fin.val_succ] at h
  change digits a (j+1) = 1 + digits (a ∘ i.succAbove) j at h
  omega

def pref (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => pref d m * (m+1) + d m

def key (a : Fin n → ℕ) := pref (digits a) n

lemma pref_lt (a : Fin n → ℕ) (m : ℕ) : pref (digits a) m < m.factorial := by
  induction m with
  | zero => simp [pref]
  | succ m ih =>
    rw [pref, Nat.factorial_succ, Nat.mul_comm (m+1)]
    calc
      _ < (pref (digits a) m+1)*(m+1) := by rw [Nat.add_mul, one_mul]; have := digits_le a m; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem key_lt (a : Fin n → ℕ) : key a < n.factorial := pref_lt a n

lemma pref_congr {d e : ℕ → ℕ} {m : ℕ} (he : ∀ j < m, d j = e j) :
    pref d m = pref e m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pref, pref, ih (fun j hj ↦ he j (by omega)), he m (by omega)]

lemma quotient (a : Fin n → ℕ) (m : ℕ) :
    pref (digits a) (m+1) / (m+1) = pref (digits a) m := by
  rw [pref, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le (digits_le a m)), zero_add]

lemma remainder (a : Fin n → ℕ) (m : ℕ) :
    pref (digits a) (m+1) % (m+1) = digits a m := by
  rw [pref, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (digits_le a m))]

end WeakBruhat.MinimumInsertion.Code
