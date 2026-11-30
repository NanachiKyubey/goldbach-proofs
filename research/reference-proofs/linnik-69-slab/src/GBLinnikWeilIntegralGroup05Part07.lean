import GBLinnikWeilIntegralGroup05Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup05Part07
open GBLinnikWeilIntegralGroup05Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (140:ℕ) 160, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup05Part07
