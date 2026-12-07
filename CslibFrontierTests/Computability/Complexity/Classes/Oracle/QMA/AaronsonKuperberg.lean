/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg

/-!
# Tests for `AaronsonKuperberg`

Concrete checks for the Aaronson-Kuperberg two-sided unitary-oracle relativization barrier.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg

open Cslib.Quantum
open Cslib.Complexity
open Turing.MultiTapeTM

/-- Concrete sanity check on the barrier components. -/
example :
    (∃ U : UnitaryOracle,
      QMAWithUnitaryOracle U encBits = QCMAWithUnitaryOracle U encBits ∧
      QCMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits ∧
      BQPWithUnitaryOracle U encBits = PSPACE encBits) :=
  aaronson_kuperberg_unitary_oracle_barrier.1

example :
    (∃ U : UnitaryOracle,
      QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits) :=
  aaronson_kuperberg_unitary_oracle_barrier.2

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AaronsonKuperberg
