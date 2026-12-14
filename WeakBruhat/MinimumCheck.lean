/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumBatches

/-!
# Checking all gaps at once

The high-bit test excludes any descent followed by a later ascent in
the same row, whether or not the row is palindromic. By construction
there are at least 64 unused coefficients between consecutive rows.
-/

@[expose] public section

namespace WeakBruhat.MinimumInsertion

open Equiv Polynomial FlagMajor SignedInsertion BitFields RankColumns

variable {n s x : ℕ}

lemma row_coeff (hs : Small n) {p : Perm (Fin n)}
    (he : (slot lane x s : ℤ) = (rankGenLower p).eval (2^bits)) {k : ℕ} (hk : k < 128) :
    (rankGenLower p).coeff k = (slot bits x (128*s+k) : ℤ) := by
  rw [coeff_digit (nonnegPoly_rankGenLower p) (hs.bound p) he,
    digit_slot, lane, slot_slot hk]

lemma narrow_cap (hs : Small n)
    (h : ∀ s < n, ∃ p : Perm (Fin n), (slot lane x s : ℤ) = (rankGenLower p).eval (2^bits)) :
    Narrow 4 (cap n x) := by
  intro i _
  by_cases hi : i / 128 < n
  · obtain ⟨p, he⟩ := h _ hi
    have hh : (slot lane (cap n x) (i/128) : ℤ) = (rankGenLower p).eval (2^bits) := by
      rw [slot_cap, ite_eq_left hi, he]
    have hb := (hs p).2 (i%128)
    rw [row_coeff hs hh (Nat.mod_lt _ (by decide : 0 < 128)), Nat.div_add_mod] at hb
    exact_mod_cast hb
  · have he : slot lane (cap n x) (i/128) = 0 := by rw [slot_cap, ite_eq_right hi]
    have ht := congrArg (fun v ↦ slot bits v (i%128)) he
    rw [lane, slot_slot (Nat.mod_lt _ (by decide : 0 < 128)), Nat.div_add_mod] at ht
    rw [ht]
    simp [slot_eq]

theorem noDips_unimodal (hs : Small n) (hx : Narrow 4 x) (h : noDips 4 x = true)
    (hsz : s < 16) {p : Perm (Fin n)}
    (he : (slot lane x s : ℤ) = (rankGenLower p).eval (2^bits)) :
    UnimodalPoly (rankGenLower p) := by

  exact unimodal_of_noDips hx h hsz (hs p).1 (fun _ hk ↦ row_coeff hs he hk)

end WeakBruhat.MinimumInsertion
