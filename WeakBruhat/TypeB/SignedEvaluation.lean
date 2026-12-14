/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedNormalization
public import WeakBruhat.TypeB.RankTable

/-!
# Checking a table of signed interval polynomials by deletion

Store a polynomial as its evaluation at a power of two. Powers of the
variable then act by shifts. The evaluator handles nonstandardized
bounds using a table for the next smaller group.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open Equiv Polynomial RankColumns

variable {n : ℕ} {z : Fin (n + 1) → ℤ}

def unpack (a : List ℕ) (s : List Bool) : List ℤ :=
  List.zipWith (fun x t ↦ if t then -((x : ℤ) + 1) else (x : ℤ) + 1) a s

lemma unpack_ofFn (f : Fin n → ℕ) (s : Fin n → Bool) :
    unpack (List.ofFn f) (List.ofFn s) =
      List.ofFn (fun i ↦ if s i then -((f i : ℤ) + 1) else (f i : ℤ) + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, unpack, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact ih _ _

@[simp] lemma unpack_perm (w : PermB n) :
    unpack (word w.absPerm) (List.ofFn w.isNeg) = List.ofFn w.entry := unpack_ofFn _ _

lemma distinct_entry (u : PermB n) : Distinct u.entry := by
  have h (i : Fin n) : (u.entry i).natAbs = (u.absPerm i).val + 1 := by
    unfold PermB.entry
    split <;> omega
  intro i j he
  simp only [h, Nat.add_right_cancel_iff] at he
  exact u.absPerm.injective (Fin.ext he)

lemma erase_ofFn {α : Type} (z : Fin (n + 1) → α) (k : Fin (n + 1)) :
    (List.ofFn z).eraseIdx k.val = List.ofFn (z ∘ k.succAbove) := by
  have hk : k.val < (List.ofFn z).length := by simpa using k.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hk, List.length_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  · intro j h₁ h₂
    simp only [List.getElem_eraseIdx, List.getElem_ofFn, Function.comp_apply]
    split
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr ‹j < _›)]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_of_not_gt ‹¬j < _›))]
      rfl

def pos (xs : List ℤ) (k : ℕ) : Bool :=
  (xs.drop (k + 1)).all (fun a ↦ decide (a < xs[k]?.getD 0))

def neg (xs : List ℤ) (k : ℕ) : Bool :=
  let a := xs[k]?.getD 0
  (xs.take k).all (fun b ↦ decide (a < b)) && xs.all (fun b ↦ decide (a + b < 0))

lemma pos_iff (z : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    pos (List.ofFn z) k.val = true ↔ Active z k false := by
  simp only [pos, List.all_eq_true, List.getElem?_ofFn, k.isLt, ↓reduceDIte, Fin.eta,
    Option.getD_some, decide_eq_true_eq, Active, Bool.false_eq_true, false_implies,
    implies_true, and_true, true_implies]
  constructor
  · intro h j hj
    apply h
    refine List.mem_drop_iff_getElem.mpr ⟨j.val - (k.val + 1), by simp; omega, ?_⟩
    rw [List.getElem_ofFn]
    exact congrArg z (Fin.ext (by simp; omega))
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp ha
    rw [List.getElem_ofFn]
    exact h _ (Fin.lt_def.mpr (by simp; omega))

lemma neg_iff (z : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    neg (List.ofFn z) k.val = true ↔ Active z k true := by
  simp only [neg, Bool.and_eq_true, List.all_eq_true, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
    Fin.eta, Option.getD_some, decide_eq_true_eq, Active, Bool.true_eq_false, false_implies,
    implies_true, true_and, true_implies]
  apply and_congr
  · constructor
    · intro h j hj
      apply h
      refine List.mem_take_iff_getElem.mpr ⟨j.val, by simp; omega, ?_⟩
      rw [List.getElem_ofFn]
    · intro h a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp ha
      rw [List.getElem_ofFn]
      exact h _ (Fin.lt_def.mpr (lt_min_iff.mp hj).1)
  · constructor
    · exact fun h j ↦ h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · intro h a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact h j

/-- Twenty-two bits for the coefficient and one for comparing adjacent ranks. -/
def bits : ℕ := 23

def contribution (tab : ℕ → ℕ) (xs : List ℤ) (k : ℕ) : ℕ :=
  let v := tab (key (xs.eraseIdx k))
  (if neg xs k then v <<< (bits * (xs.length + k)) else 0) +
  (if pos xs k then v <<< (bits * (xs.length - 1 - k)) else 0)

def step (tab : ℕ → ℕ) (xs : List ℤ) : ℕ :=
  ((List.range xs.length).map (contribution tab xs)).sum

/-- Certificate invariant for upper bounds with any distinct absolute values. -/
def Represents (n : ℕ) (tab : ℕ → ℕ) : Prop :=
  ∀ y : Fin n → ℤ, Distinct y →
    (tab (key (List.ofFn y)) : ℤ) = (bounded y).eval (2 ^ bits)

theorem represents_zero : Represents 0 (fun _ ↦ 1) := by
  intro y _
  simp [bounded_zero]

lemma shift_cast (x d : ℕ) :
    ((x <<< (bits * d) : ℕ) : ℤ) = ((2 : ℤ) ^ bits) ^ d * x := by
  rw [Nat.shiftLeft_eq, pow_mul, mul_comm]
  push_cast
  rfl

theorem Represents.step_eq {tab : ℕ → ℕ} (ht : Represents n tab) (hz : Distinct z) :
    (step tab (List.ofFn z) : ℤ) = (bounded z).eval (2 ^ bits) := by
  classical
  rw [step, List.length_ofFn, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, bounded_succ, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  simp only [contribution, Nat.cast_add, List.length_ofFn, Nat.add_sub_cancel,
    Nat.cast_ite, Nat.cast_zero, shift_cast, neg_iff, pos_iff, erase_ofFn, ht _ (hz.erase k),
    eval_add, apply_ite (eval _), eval_mul, eval_pow, eval_X, eval_zero, Bool.false_eq_true,
    ↓reduceIte]

end WeakBruhat.SignedInsertion
