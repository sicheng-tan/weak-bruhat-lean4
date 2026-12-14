/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeakBruhat.Eleven.Check

/-! Check the half-open range [0, 362880) of the 10! inversion codes. -/

namespace WeakBruhat.MinimumInsertion.Code

set_option maxHeartbeats 650000000
set_option maxRecDepth 65536
set_option Elab.async false

public theorem segment0 : checkBlock test10 0 362880 = true := by
  check_nine_factorial

end WeakBruhat.MinimumInsertion.Code
