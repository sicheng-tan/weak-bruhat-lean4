/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.MinimumTables

/-!
# Candidate table for ten-letter intervals

This module stores the values separately so the kernel can check them
in blocks without regenerating the entire table for each block. No
mathematical assertion is made here. The recurrence for every index
is proved in `UnimodalTen`.
-/

namespace WeakBruhat.MinimumInsertion.Code

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
@[expose] public noncomputable def table9 : Grid := gap_table% 9

end WeakBruhat.MinimumInsertion.Code
