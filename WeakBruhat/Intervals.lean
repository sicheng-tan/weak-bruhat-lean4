/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.Separable
public import WeakBruhat.TypeB.UnimodalRefutation

/-!
# Translating signed weak intervals to principal ideals

Translation by the inverse of the lower endpoint identifies a nonempty
interval with a principal interval. The proof uses the canonical
order-reversing maps twice. For signed permutations the translation
respects length differences and hence preserves rank polynomials.
-/

@[expose] public section

namespace WeakBruhat

open Equiv Polynomial FlagMajor

/-- The rank symmetry implication for signed permutations of rank n. -/
def RankSymmetricUnimodalConjectureB (n : ℕ) : Prop :=
  ∀ w : PermB n, IsRankSymmetricB w → IsRankSymmetricUnimodalB w

theorem rankGenLower_one_eq (n : ℕ) :
    rankGenLower (1 : Perm (Fin n)) = 1 := by
  have h1 : PermB.ofPerm (1 : Perm (Fin n)) = 1 := by ext i <;> rfl
  rw [← rankGenLowerB_ofPerm, h1, rankGenLowerB_one]

/-- Appending fixed points changes neither the interval nor its rank polynomial. -/
public theorem AllLowerIntervalUnimodalConjectureB.of_le {n m : ℕ}
    (h : AllLowerIntervalUnimodalConjectureB m) (hn : n ≤ m) :
    AllLowerIntervalUnimodalConjectureB n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro w
  have hu := h (directSumB w (1 : Perm (Fin r)))
  rwa [rankGenLowerB_directSumB, rankGenLower_one_eq, mul_one] at hu

private lemma translate_interval {G : Type} [Group G] (r : G → G → Prop)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (into : ∀ {a b}, r a b → r (b⁻¹ * a) b⁻¹)
    (anti : ∀ {a b c}, r a b → r b c → r (c⁻¹ * b) (c⁻¹ * a))
    {u v : G} (h : r u v) (x : G) :
    r u x ∧ r x v ↔ r (u⁻¹ * x) (u⁻¹ * v) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    simpa [mul_assoc] using into (anti h₁ h₂)
  · intro hx
    have h₁ : r (v⁻¹ * x) (v⁻¹ * u) := by simpa [mul_assoc] using into hx
    have h₂ := into h
    exact ⟨by simpa using anti h₁ h₂, by simpa using into (trans h₁ h₂)⟩

variable {n : ℕ}

theorem lengthB_inv_mul_of_weakLEB_left {u v : PermB n} (h : u ≤ᴮ v) :
    lengthB (u⁻¹ * v) = lengthB v - lengthB u := by
  rw [← lengthB_inv (u⁻¹ * v), mul_inv_rev, inv_inv, lengthB_inv_mul_of_weakLEB h]

/-- The rank polynomial of a signed weak interval, with the rank of `u` set to zero. -/
public noncomputable def rankGenIntervalB (u v : PermB n) : Polynomial ℤ :=
  ∑ x ∈ upperIntervalB u ∩ lowerIntervalB v, X ^ (lengthB x - lengthB u)

public theorem mem_intervalB_iff_inv_mul {u v : PermB n} (h : u ≤ᴮ v) (x : PermB n) :
    u ≤ᴮ x ∧ x ≤ᴮ v ↔ u⁻¹ * x ≤ᴮ u⁻¹ * v :=
  translate_interval WeakLEB weakLEB_trans inv_mul_weakLEB_inv inv_mul_antitoneB h x

public theorem rankGenIntervalB_eq_lower {u v : PermB n} (h : u ≤ᴮ v) :
    rankGenIntervalB u v = rankGenLowerB (u⁻¹ * v) := by
  refine Finset.sum_bij (fun x _ ↦ u⁻¹ * x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa [mem_upperIntervalB, mem_lowerIntervalB, ← mem_intervalB_iff_inv_mul h] using hx
  · exact fun _ _ _ _ he ↦ mul_left_cancel he
  · intro y hy
    refine ⟨u * y, ?_, inv_mul_cancel_left _ _⟩
    simpa [mem_upperIntervalB, mem_lowerIntervalB, mem_intervalB_iff_inv_mul h] using hy
  · intro x hx
    rw [lengthB_inv_mul_of_weakLEB_left (mem_upperIntervalB.mp (Finset.mem_inter.mp hx).1)]

/-- The symmetry implication on all intervals is equivalent to the principal case. -/
public theorem rankSymmetricUnimodal_allIntervalsB_iff (n : ℕ) :
    (∀ u v : PermB n, u ≤ᴮ v → PalindromicPoly (rankGenIntervalB u v) →
      SymmetricUnimodalPoly (rankGenIntervalB u v)) ↔ RankSymmetricUnimodalConjectureB n := by
  constructor
  · intro h w
    simpa [rankGenIntervalB_eq_lower (one_weakLEB w), IsRankSymmetricB,
      IsRankSymmetricUnimodalB] using h 1 w (one_weakLEB w)
  · intro h u v huv
    rw [rankGenIntervalB_eq_lower huv]
    exact h _

end WeakBruhat
