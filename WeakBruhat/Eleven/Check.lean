/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.UnimodalTen

/-!
# Checking all positions of the minimum on eleven letters

The 10! inversion codes are partitioned into ten segments of 9! codes.
Each segment is checked in nine blocks of 8! codes. The smaller subdivisions
inside each block bound the memory used by a single kernel reduction.
The files for segments j ≥ 3 import segment j - 3 to limit the number
of simultaneous heavy checks on a cold build.
-/

namespace WeakBruhat.MinimumInsertion.Code

@[expose] public noncomputable def test10 := test 10 (getRow 9 table9)

macro "check_nine_factorial" : tactic => `(tactic| (
  iterate 8
    refine Code.split 40320 (by decide) ?_ ?_
    · as_aux_lemma => check_eight_factorial
  check_eight_factorial))

end WeakBruhat.MinimumInsertion.Code
