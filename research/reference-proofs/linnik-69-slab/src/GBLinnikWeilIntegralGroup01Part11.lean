import GBLinnikWeilIntegralGroup01Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup01Part11
open GBLinnikWeilIntegralGroup01Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (220:ℕ) 240, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup01Part11
