import GBLinnikWeilIntegralGroup01Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup01Part09
open GBLinnikWeilIntegralGroup01Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (180:ℕ) 200, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup01Part09
