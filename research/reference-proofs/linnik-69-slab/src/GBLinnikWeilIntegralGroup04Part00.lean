import GBLinnikWeilIntegralGroup04Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup04Part00
open GBLinnikWeilIntegralGroup04Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (0:ℕ) 20, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup04Part00
