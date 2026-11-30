import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def root5 : ℤ × ℤ := (86980551294885, 267698610774695)
def rot5 : Array (ℤ×ℤ) := #[(281474976710656, 0), (86980551294885, 267698610774695), (-227718039650212, 165446840199889), (-227718039650211, -165446840199890), (86980551294884, -267698610774693), (281474976710651, -1)]
theorem eqRoot5 : approx 5 = root5 := by decide +kernel
theorem eqRot5 : rotationWith 5 root5 = rot5 := by decide +kernel
end GBLinnikAngularExactRetained
