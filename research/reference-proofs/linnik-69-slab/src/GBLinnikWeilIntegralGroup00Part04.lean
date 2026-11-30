import GBLinnikWeilIntegralGroup00Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup00Part04
open GBLinnikWeilIntegralGroup00Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (80:ℕ) 100, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup00Part04
