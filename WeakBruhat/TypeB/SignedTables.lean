/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedBatch
public import WeakBruhat.RankWords
public meta import WeakBruhat.TypeB.SignedBatch
public meta import WeakBruhat.RankWords
public import Lean.Elab.Term

/-!
# Packed tables through Type B rank six

Each table has one large number per absolute permutation. The elaborator
proposes the numbers, and the kernel checks the recurrence from rank zero
upwards on every absolute permutation. No injectivity or size claim
about the indexing function is needed. The data are used only in proofs,
so these constants do not need to be compiled to executable code.
-/

namespace WeakBruhat.SignedInsertion

open RankColumns

@[expose] public section

abbrev Table := List (List ℕ)
def atIndex (t : Table) (i : ℕ) := (t[i/64]?.getD [])[i%64]?.getD 0

end

private meta def propose : ℕ → Array ℕ
  | 0 => #[1]
  | n+1 => Id.run do
    let prev := propose n
    let mut a := Array.replicate ((n+1) * prev.size) 0
    for w in words (n+1) do
      a := a.setIfInBounds (index w) (batch (n+1) (fun j ↦ prev[j]?.getD 0) w)
    return a

elab "signed_table% " n:num : term => do
  let rows := propose n.getNat
  return Lean.toExpr (batches rows.size rows.toList)

set_option maxHeartbeats 24000000
set_option maxRecDepth 32768
set_option Elab.async false

private noncomputable def table1 : Table := signed_table% 1
private theorem verified1 : Represents 1 (read 1 (atIndex table1)) := by
  apply advance initial (by decide)
  decide +kernel

private noncomputable def table2 : Table := signed_table% 2
private theorem verified2 : Represents 2 (read 2 (atIndex table2)) := by
  apply advance verified1 (by decide)
  decide +kernel

private noncomputable def table3 : Table := signed_table% 3
private theorem verified3 : Represents 3 (read 3 (atIndex table3)) := by
  apply advance verified2 (by decide)
  decide +kernel

@[expose] public noncomputable def table4 : Table := signed_table% 4
public theorem verified4 : Represents 4 (read 4 (atIndex table4)) := by
  apply advance verified3 (by decide)
  decide +kernel

private noncomputable def table5 : Table := signed_table% 5
private theorem verified5 : Represents 5 (read 5 (atIndex table5)) := by
  apply advance verified4 (by decide)
  iterate 3
    refine split_all 30 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

@[expose] public noncomputable def table6 : Table := signed_table% 6
public theorem verified6 : Represents 6 (read 6 (atIndex table6)) := by
  apply advance verified5 (by decide)
  iterate 19
    refine split_all 36 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

end WeakBruhat.SignedInsertion
