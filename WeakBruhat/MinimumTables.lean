/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.GapVerification
public import WeakBruhat.RankWords
public meta import WeakBruhat.GapVerification
public meta import WeakBruhat.RankWords
public import Lean.Elab.Term

/-!
# Tables in inversion-code order

Each row contains the values for all positions of the minimum of
a permutation. A block holds 64 consecutive rows. The elaborator is
used only to propose data. The kernel checks every row by the deletion
recurrence, starting with 1 for the one-letter group.
-/

namespace WeakBruhat.MinimumInsertion.Code

open RankColumns BitFields
open SignedInsertion (lane)

@[expose] public section

abbrev Grid := List (List ℕ)

def getRow (n : ℕ) (t : Grid) (i : ℕ) :=
  slot (lane*(n+1)) ((t[i/4096]?.getD [])[i/64%64]?.getD 0) (i%64)

end

private meta def propose : ℕ → Array ℕ
  | 0 => #[1]
  | n+1 => Id.run do
    let prev := propose n
    return Array.ofFn fun i : Fin ((n+1)*prev.size) ↦
      group (n+1) (fun j ↦ prev[j]?.getD 0) i.val

private meta def packRows (width : ℕ) (data : Array ℕ) : Array ℕ := Id.run do
  let mut blocks := #[]
  let mut acc := 0
  for i in [0:data.size] do
    acc := acc ||| ((data[i]?.getD 0) <<< (width*(i%64)))
    if (i+1)%64 == 0 || i+1 == data.size then
      blocks := blocks.push acc
      acc := 0
  return blocks

elab "gap_table% " n:num : term => do
  let blocks := packRows (lane*(n.getNat+1)) (propose n.getNat)
  return Lean.toExpr (batches blocks.size blocks.toList)

set_option maxHeartbeats 18000000
set_option maxRecDepth 32768
set_option Elab.async false

private noncomputable def table1 : Grid := gap_table% 1
private theorem verified1 : Valid 1 (getRow 1 table1) := by
  apply advance initial (small_of_le_nine (by decide))
  apply covered
  decide +kernel

private noncomputable def table2 : Grid := gap_table% 2
private theorem verified2 : Valid 2 (getRow 2 table2) := by
  apply advance verified1 (small_of_le_nine (by decide))
  apply covered
  decide +kernel

private noncomputable def table3 : Grid := gap_table% 3
private theorem verified3 : Valid 3 (getRow 3 table3) := by
  apply advance verified2 (small_of_le_nine (by decide))
  apply covered
  decide +kernel

private noncomputable def table4 : Grid := gap_table% 4
private theorem verified4 : Valid 4 (getRow 4 table4) := by
  apply advance verified3 (small_of_le_nine (by decide))
  apply covered
  decide +kernel

private noncomputable def table5 : Grid := gap_table% 5
private theorem verified5 : Valid 5 (getRow 5 table5) := by
  apply advance verified4 (small_of_le_nine (by decide))
  apply covered
  decide +kernel

@[expose] public noncomputable def table6 : Grid := gap_table% 6
public theorem verified6 : Valid 6 (getRow 6 table6) := by
  apply advance verified5 (small_of_le_nine (by decide))
  apply covered
  iterate 3
    refine Code.split 180 (by decide) ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

@[expose] public noncomputable def table7 : Grid := gap_table% 7
public theorem verified7 : Valid 7 (getRow 7 table7) := by
  apply advance verified6 (small_of_le_nine (by decide))
  apply covered
  iterate 23
    refine Code.split 210 (by decide) ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

end WeakBruhat.MinimumInsertion.Code
