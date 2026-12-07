/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MerlinArthur
import CslibFrontier.Computability.Communication.Equality
import CslibFrontier.Foundations.Data.BitString.Basic

/-! # Tests for Merlin-Arthur communication complexity definitions and bounds -/

open Cslib
open Cslib.Communication

public section

namespace CslibFrontierTests.Computability.Communication.MerlinArthur

/-- Test the equality Merlin-Arthur ecomplexity upper bound. -/
example : MAProtocol.ecomplexity (1 / 3) (equality : BitString 1 → BitString 1 → Bool) ≤ 2 :=
  MAProtocol.ecomplexity_equality_le 1

end CslibFrontierTests.Computability.Communication.MerlinArthur
