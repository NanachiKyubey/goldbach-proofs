import GBLinnikWeilIntegralGroup00Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup00Part01
open GBLinnikWeilIntegralGroup00Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (20:ℕ) 40, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup00Part01
