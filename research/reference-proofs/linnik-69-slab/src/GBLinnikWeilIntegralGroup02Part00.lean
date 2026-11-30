import GBLinnikWeilIntegralGroup02Data
import Mathlib.Order.Interval.Finset.Nat

namespace GBLinnikWeilIntegralGroup02Part00
open GBLinnikWeilIntegralGroup02Data
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem local_check : ∀ j ∈ Finset.Ico (0:ℕ) 20, certificate.localChecks j := by
  decide +kernel
end GBLinnikWeilIntegralGroup02Part00
