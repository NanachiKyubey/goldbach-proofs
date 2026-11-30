import GBLinnikWeilIntegralGroup05Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup05Part09
open GBLinnikWeilIntegralGroup05Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (180:ℕ) 200, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup05Part09
