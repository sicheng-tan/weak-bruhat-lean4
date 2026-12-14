/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedDifferences

/-!
# Verifying all signs of an absolute permutation

The absence of a descent followed by an ascent certifies unconditional
unimodality for all signs at once. At rank seven, if this test fails we
check the symmetry implication on each individual sign choice.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open BitFields RankColumns Equiv Polynomial FlagMajor

variable {n s x : ℕ}

def passes (n x : ℕ) : Bool :=
  noDips n x || (List.range (2^n)).all fun s ↦ good (slot lane x s)

lemma digit_slot (x k : ℕ) : digit x k = slot bits x k := by
  rw [digit_eq, slot_eq, radix]

lemma slot_coeff (hn : n ≤ 7) {w : PermB n}
    (he : (slot lane x s : ℤ) = (rankGenLowerB w).eval (2^bits)) {k : ℕ} (hk : k < 128) :
    (rankGenLowerB w).coeff k = (slot bits x (128*s+k) : ℤ) := by
  rw [coeff_digit (nonnegPoly_rankGenLowerB w) (bound_B (below_radix hn) w) he,
    digit_slot, lane, slot_slot hk]

lemma narrow_of_rows (hn : n ≤ 7)
    (h : ∀ s < 2^n, ∃ w : PermB n, (slot lane x s : ℤ) = (rankGenLowerB w).eval (2^bits)) :
    Narrow n x := by
  intro i hi
  have hs : i / 128 < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 128)]
    rwa [pow_add] at hi
  obtain ⟨w, he⟩ := h _ hs
  have h' := Finset.card_le_univ ((lowerIntervalB w).filter (fun u ↦ lengthB u = i%128))
  rw [PermB.card_permB] at h'
  have hb' : (rankGenLowerB w).coeff (i%128) < ((2^22 : ℕ) : ℤ) := by
    rw [coeff_rankGenLowerB]
    exact_mod_cast h'.trans_lt (size_bound hn)
  rw [slot_coeff hn he (Nat.mod_lt _ (by decide : 0 < 128)), Nat.div_add_mod] at hb'
  exact_mod_cast hb'

/-- A peak can be taken at the first descent, or the last position
if there are no descents. -/
theorem unimodal_of_no_valley {P : Polynomial ℤ}
    (h : ∀ i j : ℕ, i ≤ j → j < P.natDegree →
      P.coeff (i+1) < P.coeff i → P.coeff j < P.coeff (j+1) → False) :
    UnimodalPoly P := by
  classical
  let d := P.natDegree
  have ex : ∃ i : ℕ, i = d ∨ (i < d ∧ P.coeff (i+1) < P.coeff i) :=
    ⟨d, Or.inl rfl⟩
  let m := Nat.find ex
  have hm := Nat.find_spec ex
  change m = d ∨ (m < d ∧ _) at hm
  have hmd : m ≤ d := hm.elim (fun e ↦ le_of_eq e) (fun e ↦ e.1.le)
  refine ⟨m, hmd, ?_, ?_⟩
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      refine le_trans (ih (by omega)) ?_
      by_contra! hdown
      exact Nat.find_min ex hj (Or.inr ⟨lt_of_lt_of_le hj hmd, hdown⟩)
  · intro i j hi hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine le_trans ?_ (ih (by omega))
      by_contra! hup
      have ht : m ≤ j := hi.trans hij
      exact h m j ht hj (hm.resolve_left (by unfold d at *; omega)).2 hup

/-- All ranks fit within the 64 positions compared by the mask. -/
theorem unimodal_of_noDips {p : Polynomial ℤ} (hx : Narrow n x)
    (h : noDips n x = true) (hs : s < 2^n) (hd : p.natDegree ≤ 63)
    (he : ∀ k < 128, p.coeff k = (slot bits x (128*s+k) : ℤ)) :
    UnimodalPoly p := by
  apply unimodal_of_no_valley
  have ht : 128 * s + 128 ≤ 2^(n+7) := by rw [pow_add]; omega
  intro i j hij hj hdown hup
  rw [he _ (by omega),he _ (by omega)] at hdown
  rw [he _ (by omega),he _ (by omega)] at hup
  refine noDips_spec hx h (i := 128*s+i) (j := 128*s+j)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [add_assoc]
    exact_mod_cast hdown
  · rw [add_assoc]
    exact_mod_cast hup

theorem signed_noDips (hn : n ≤ 7) (hx : Narrow n x) (h : noDips n x = true)
    (hs : s < 2^n) {w : PermB n}
    (he : (slot lane x s : ℤ) = (rankGenLowerB w).eval (2^bits)) :
    UnimodalPoly (rankGenLowerB w) := by
  refine unimodal_of_noDips hx h hs ?_ (fun _ hk ↦ slot_coeff hn he hk)
  rw [natDegree_rankGenLowerB]
  exact (lengthB_le_sq w).trans ((Nat.pow_le_pow_left hn 2).trans (by decide))

theorem covers {tab : ℕ → ℕ} (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    {test : ℕ → Bool} (h : (words (n+1)).all (fun a ↦ test (batch (n+1) tab a)) = true)
    (w : PermB (n+1)) :
    ∃ x s, s < 2^(n+1) ∧ Narrow (n+1) x ∧
      (slot lane x s : ℤ) = (rankGenLowerB w).eval (2^bits) ∧ test x = true := by
  let a := fun i ↦ (w⁻¹.absPerm i).val
  have ha : Function.Injective a := fun _ _ e ↦ w⁻¹.absPerm.injective (Fin.ext e)
  let x := batch (n+1) tab (List.ofFn a)
  obtain ⟨s, hs, he⟩ := exists_upper w⁻¹
  have hr : (slot lane x s : ℤ) = (rankGenLowerB w).eval (2^bits) := by
    unfold x
    rw [slot_batch ht hn ha hs, ht.step_eq (distinct_upper ha _), ← he, bounded_rankGenLowerB]

  refine ⟨x, s, hs, narrow_of_rows hn ?_, hr,
    List.all_eq_true.mp h _ (word_mem w⁻¹.absPerm)⟩
  intro t hpos
  unfold x
  rw [slot_batch ht hn ha hpos]
  exact ht.step_witness (distinct_upper ha t)

theorem verify_all_sound {tab : ℕ → ℕ} (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    (h : (words (n+1)).all (fun a ↦ noDips (n+1) (batch (n+1) tab a)) = true) :
    AllLowerIntervalUnimodalConjectureB (n+1) := by
  intro w
  obtain ⟨x,s,hs,hx,hr,hg⟩ := covers ht hn (test := noDips (n+1)) h w
  exact signed_noDips hn hx hg hs hr

def verify (n : ℕ) (tab : ℕ → ℕ) (xs : List ℕ) : Bool :=
  passes n (batch n tab xs)

theorem verify_sound {tab : ℕ → ℕ} (ht : Represents n (read n tab)) (hn : n+1 ≤ 7)
    (h : (words (n+1)).all (verify (n+1) tab) = true) :
    RankSymmetricUnimodalConjectureB (n+1) := by
  intro w hp

  obtain ⟨x,s,hs,hx,hr,hg⟩ := covers ht hn (test := passes (n+1)) h w
  simp only [passes, Bool.or_eq_true] at hg
  rcases hg with hquick | hslow
  · exact ⟨hp, signed_noDips hn hx hquick hs hr⟩
  · exact good_sound (rankGenLowerB_ne_zero w)
      (coeff_digit (nonnegPoly_rankGenLowerB w) (bound_B (below_radix hn) w) hr)
      (List.all_eq_true.mp hslow s (List.mem_range.mpr hs)) hp

end WeakBruhat.SignedInsertion
