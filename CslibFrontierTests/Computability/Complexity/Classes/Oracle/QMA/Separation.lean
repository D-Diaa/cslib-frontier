/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Separation`
-/

namespace CslibTests.Complexity.QMA.Separation

/-- Test that the separation theorem holds for a non-trivial witness type and oracle. -/
example : ∃ (U : Cslib.Quantum.UnitaryOracle),
    Cslib.Complexity.QCMAWithUnitaryOracle U Cslib.Quantum.encBits ⊂
      Cslib.Complexity.QMAWithUnitaryOracle U Cslib.Quantum.encBits := by
  exact Cslib.Complexity.exists_QCMAWithUnitaryOracle_ssubset_QMAWithUnitaryOracle

end CslibTests.Complexity.QMA.Separation
