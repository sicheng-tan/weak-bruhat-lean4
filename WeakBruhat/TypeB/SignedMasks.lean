/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedWords

/-!
# Sign tests for inserting the largest absolute value

Fix an absolute permutation and an insertion position. Every larger
absolute entry to its right must have negative sign. With this common
test imposed, only one sign and two comparisons of absolute values
remain to decide the two possible contributions.
-/

@[expose] public section

namespace WeakBruhat.SignedInsertion

open BitFields

variable {n s : ℕ} {a : Fin (n+1) → ℕ}

def needed (n : ℕ) (xs : List ℕ) (i : ℕ) :=
  (List.range n).filter fun j ↦ decide (i < j ∧ xs[i]?.getD 0 < xs[j]?.getD 0)

def rightMin (n : ℕ) (xs : List ℕ) (i : ℕ) :=
  (List.range n).all fun j ↦ decide (i < j → xs[i]?.getD 0 < xs[j]?.getD 0)

def leftMax (n : ℕ) (xs : List ℕ) (i : ℕ) :=
  (List.range n).all fun j ↦ decide (j < i → xs[j]?.getD 0 < xs[i]?.getD 0)

lemma val_at {a : Fin n → ℕ} (i : Fin n) : (List.ofFn a)[i.val]?.getD 0 = a i := by
  simp [i.isLt]

lemma allRange_iff (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun h i ↦ h _ i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩

lemma needed_iff {a : Fin n → ℕ} (k : Fin n) :
    (needed n (List.ofFn a) k.val).all s.testBit = true ↔
      ∀ j, k < j → a k < a j → s.testBit j.val = true := by
  simp only [needed, List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h j hj ha
    exact h _ ⟨j.isLt, hj, by rwa [val_at, val_at]⟩
  · rintro h j ⟨hj, hkj, ha⟩
    apply h ⟨j, hj⟩ hkj
    rw [val_at] at ha
    simpa only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some] using ha

lemma rightMin_iff {a : Fin n → ℕ} (k : Fin n) :
    rightMin n (List.ofFn a) k.val = true ↔ ∀ j, k < j → a k < a j := by
  simp only [rightMin, allRange_iff, decide_eq_true_eq, val_at, Fin.lt_def]

lemma leftMax_iff {a : Fin n → ℕ} (k : Fin n) :
    leftMax n (List.ofFn a) k.val = true ↔ ∀ j, j < k → a j < a k := by
  simp only [leftMax, allRange_iff, decide_eq_true_eq, val_at, Fin.lt_def]

theorem pos_criterion (ha : Function.Injective a) (s : ℕ) (k : Fin (n+1)) :
    pos (List.ofFn (upper a s)) k.val = true ↔
      (needed (n+1) (List.ofFn a) k.val).all s.testBit = true ∧
      (rightMin (n+1) (List.ofFn a) k.val = true ∨ s.testBit k.val = false) := by
  simp only [pos_iff, Active, Bool.false_eq_true, false_implies, implies_true, and_true,
    true_implies, needed_iff, rightMin_iff]
  constructor
  · intro h
    constructor
    · intro j hj ha
      have he := h j hj
      by_contra! hsg
      simp only [upper, hsg, Bool.false_eq_true, ↓reduceIte] at he
      split at he <;> omega
    · cases hk : s.testBit k.val
      · exact Or.inr rfl
      · left
        intro j hj
        have he := h j hj
        simp only [upper, hk, ↓reduceIte] at he
        split at he <;> omega
  · rintro ⟨hr, hp⟩ j hj
    have hd := hr j hj
    rcases hp with h | h
    · have := h j hj
      simp only [upper, hd this, ↓reduceIte]
      split <;> omega
    · simp only [upper, h, Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · have hne := ‹¬s.testBit j.val = true›
        have := mt hd hne
        have := ha.ne hj.ne
        omega

theorem neg_criterion (ha : Function.Injective a) (s : ℕ) (k : Fin (n+1)) :
    neg (List.ofFn (upper a s)) k.val = true ↔
      (needed (n+1) (List.ofFn a) k.val).all s.testBit = true ∧
      leftMax (n+1) (List.ofFn a) k.val = true ∧ s.testBit k.val = true := by
  simp only [neg_iff, Active, Bool.true_eq_false, false_implies, implies_true, true_and,
    true_implies, needed_iff, leftMax_iff]
  constructor
  · rintro ⟨hl, hs⟩
    have hk : s.testBit k.val = true := (upper_neg a s k).mp (by have := hs k; omega)
    refine ⟨?_, ?_, hk⟩
    · intro j _ hj
      have := hs j
      by_contra! hsg
      simp only [upper, hk, hsg, Bool.false_eq_true, ↓reduceIte] at this
      omega
    · intro j hj
      have h1 := hl j hj
      have h2 := hs j
      cases hsg : s.testBit j.val <;> simp [upper, hk, hsg] at h1 h2 <;> omega
  · rintro ⟨hr, hl, hk⟩
    constructor
    · intro j hj
      have := hl j hj
      simp only [upper, hk, ↓reduceIte]
      split <;> omega
    · intro j
      rcases lt_trichotomy j k with hj | rfl | hj
      · have := hl j hj
        simp only [upper, hk, ↓reduceIte]
        split <;> omega
      · simp only [upper, hk, ↓reduceIte]
        omega
      · have hne := ha.ne hj.ne
        have h := hr j hj
        simp only [upper, hk, ↓reduceIte]
        split
        · omega
        · have := mt h ‹¬s.testBit j.val = true›
          omega

/-- Intersection of the sign masks for a specified set of positions. -/
def commonMask (n : ℕ) (js : List ℕ) : ℕ :=
  js.foldr (fun j v ↦ v &&& negBits lane n j) (low (lane * 2^n))

theorem slot_commonMask {js : List ℕ} (hj : ∀ j ∈ js, j < n) (hs : s < 2^n) :
    slot lane (commonMask n js) s = if js.all s.testBit then low lane else 0 := by
  induction js with
  | nil => exact slot_low hs
  | cons j js ih =>
    have ht : ∀ t ∈ js, t < n := fun t h ↦ hj t (List.mem_cons_of_mem j h)
    rw [show commonMask n (j :: js) = commonMask n js &&& negBits lane n j by rfl,
      slot_and, ih ht, slot_negBits _ (hj j (by simp)) hs, List.all_cons]
    cases js.all s.testBit <;> cases s.testBit j <;> simp

def withRequired (n : ℕ) (xs : List ℕ) (i v : ℕ) : ℕ :=
  v &&& commonMask n (needed n xs i)

def allowPos (n : ℕ) (xs : List ℕ) (i v : ℕ) : ℕ :=
  let t := withRequired n xs i v
  if rightMin n xs i then t else t &&& posBits lane n i

def allowNeg (n : ℕ) (xs : List ℕ) (i v : ℕ) : ℕ :=
  if leftMax n xs i then withRequired n xs i v &&& negBits lane n i else 0

lemma and_low (w x i : ℕ) : slot w x i &&& low w = slot w x i := by
  rw [low_eq, Nat.and_two_pow_sub_one_of_lt_two_pow (slot_lt _ _ _)]

lemma slot_withRequired (xs : List ℕ) (i v : ℕ) (hs : s < 2^n) :
    slot lane (withRequired n xs i v) s =
      if (needed n xs i).all s.testBit then slot lane v s else 0 := by
  have hj : ∀ j ∈ needed n xs i, j < n :=
    fun j h ↦ List.mem_range.mp (List.mem_filter.mp h).1
  rw [withRequired, slot_and, slot_commonMask hj hs]
  split <;> simp [and_low]

theorem slot_allowPos (ha : Function.Injective a) (hs : s < 2^(n+1)) (k : Fin (n+1)) (v : ℕ) :
    slot lane (allowPos (n+1) (List.ofFn a) k.val v) s =
      if pos (List.ofFn (upper a s)) k.val then slot lane v s else 0 := by
  simp only [allowPos, apply_ite (fun x ↦ slot lane x s), slot_and,
    slot_withRequired _ _ _ hs, slot_posBits _ k.isLt hs, pos_criterion ha]
  cases (needed (n+1) (List.ofFn a) k.val).all s.testBit <;>
    cases rightMin (n+1) (List.ofFn a) k.val <;> cases s.testBit k.val <;> simp [and_low]

theorem slot_allowNeg (ha : Function.Injective a) (hs : s < 2^(n+1)) (k : Fin (n+1)) (v : ℕ) :
    slot lane (allowNeg (n+1) (List.ofFn a) k.val v) s =
      if neg (List.ofFn (upper a s)) k.val then slot lane v s else 0 := by
  simp only [allowNeg, apply_ite (fun x ↦ slot lane x s), slot_and,
    slot_withRequired _ _ _ hs, slot_negBits _ k.isLt hs, neg_criterion ha]
  cases (needed (n+1) (List.ofFn a) k.val).all s.testBit <;>
    cases leftMax (n+1) (List.ofFn a) k.val <;> cases s.testBit k.val <;> simp [and_low]

end WeakBruhat.SignedInsertion
