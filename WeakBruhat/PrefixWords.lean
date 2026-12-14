/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.RankWords

/-!
# Enumerating permutations with prefix constraints

A predicate on prefixes can prune the enumeration as soon as a required
comparison fails. The unpruned enumeration has exactly `n!` entries and
contains every permutation. For a prefix-closed predicate, pruning gives
the same list as filtering after the full enumeration.
-/

@[expose] public section

namespace WeakBruhat.RankColumns

def extend (ok : List ℕ → Bool) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, pre, _ => if ok pre then [pre] else []
  | n + 1, pre, available =>
    if ok pre then
      available.flatMap (fun a ↦ extend ok n (pre ++ [a]) (available.erase a))
    else []

def allWords (n : ℕ) := extend (fun _ ↦ true) n [] (List.range n)

private lemma length_flatMap_const {α β : Type} {f : α → List β} {k : ℕ}
    {xs : List α} (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      ih (fun y hy ↦ h y (by simp [hy])), List.length_cons, Nat.succ_mul, Nat.add_comm]

private lemma extend_length (n : ℕ) (pre ys : List ℕ) (h : ys.length = n) :
    (extend (fun _ ↦ true) n pre ys).length = n.factorial := by
  induction n generalizing pre ys with
  | zero => rfl
  | succ n ih =>
    simp only [extend, ↓reduceIte]
    rw [length_flatMap_const (k := n.factorial), h, Nat.factorial_succ]
    intro y hy
    apply ih
    rw [List.length_erase_of_mem hy, h]
    rfl

public theorem allWords_length (n : ℕ) : (allWords n).length = n.factorial :=
  extend_length _ _ _ List.length_range

private lemma extend_mem (xs ys pre : List ℕ) (h : xs.Perm ys) :
    pre ++ xs ∈ extend (fun _ ↦ true) xs.length pre ys := by
  induction xs generalizing ys pre with
  | nil => simp [extend]
  | cons a xs ih =>
    simp only [List.length_cons, extend, ↓reduceIte]
    apply List.mem_flatMap.mpr
    refine ⟨a, h.mem_iff.mp (by simp), ?_⟩
    have he : xs.Perm (ys.erase a) := by simpa using h.erase a
    simpa using ih _ (pre ++ [a]) he

public theorem mem_allWords {n : ℕ} {xs : List ℕ} (h : xs ∈ words n) : xs ∈ allWords n := by
  have hp := List.mem_permutations'.mp h
  have ht := extend_mem xs _ [] hp
  simpa [allWords, hp.length_eq] using ht

private lemma extend_prefix {xs pre ys : List ℕ} {n : ℕ}
    (h : xs ∈ extend (fun _ ↦ true) n pre ys) : ∃ zs, xs = pre ++ zs := by
  induction n generalizing pre ys with
  | zero =>
    simp only [extend, ↓reduceIte, List.mem_singleton] at h
    exact ⟨[], by simp [h]⟩
  | succ n ih =>
    simp only [extend, ↓reduceIte, List.mem_flatMap] at h
    obtain ⟨a, _, ha⟩ := h
    obtain ⟨zs, rfl⟩ := ih ha
    exact ⟨a :: zs, by simp⟩

public theorem extend_filter {ok : List ℕ → Bool}
    (hok : ∀ pre rest, ok (pre ++ rest) = true → ok pre = true)
    (n : ℕ) (pre ys : List ℕ) :
    extend ok n pre ys = (extend (fun _ ↦ true) n pre ys).filter ok := by
  induction n generalizing pre ys with
  | zero => by_cases h : ok pre = true <;> simp [extend, h]
  | succ n ih =>
    by_cases hp : ok pre = true
    · simp only [extend, hp, ↓reduceIte, List.filter_flatMap, ih]
    · have hn : (extend (fun _ ↦ true) (n + 1) pre ys).filter ok = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro xs hx
        obtain ⟨hm, ht⟩ := List.mem_filter.mp hx
        obtain ⟨rest, rfl⟩ := extend_prefix hm
        exact hp (hok pre rest ht)
      rw [hn, extend, ite_eq_right hp]

end WeakBruhat.RankColumns
