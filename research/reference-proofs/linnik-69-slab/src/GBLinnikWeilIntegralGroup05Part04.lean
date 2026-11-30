import GBLinnikWeilIntegralGroup05Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup05Part04
open GBLinnikWeilIntegralGroup05Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (80:ℕ) 100, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup05Part04
