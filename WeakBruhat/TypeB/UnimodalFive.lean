/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.TypeB.SignedBatchCheck
public import WeakBruhat.TypeB.SignedTables

/-!
# Every signed lower interval through rank five is unimodal

One check for each of the 120 absolute permutations accounts for
all 32 choices of signs. No symmetry assumption enters the proof.
-/

namespace WeakBruhat

open SignedInsertion RankColumns

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checkFive :
    (words 5).all (fun a ↦ noDips 5 (batch 5 (atIndex table4) a)) = true := by
  iterate 3
    refine split_all 30 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

public theorem allLowerIntervalUnimodalConjectureB_five :
    AllLowerIntervalUnimodalConjectureB 5 :=
  verify_all_sound verified4 (by decide) checkFive

public theorem allLowerIntervalUnimodalConjectureB_le_five (n : ℕ) (hn : n ≤ 5) :
    AllLowerIntervalUnimodalConjectureB n :=
  allLowerIntervalUnimodalConjectureB_five.of_le hn

end WeakBruhat
