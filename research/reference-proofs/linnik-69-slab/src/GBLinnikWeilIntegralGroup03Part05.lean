import GBLinnikWeilIntegralGroup03Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup03Part05
open GBLinnikWeilIntegralGroup03Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (100:ℕ) 120, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup03Part05
