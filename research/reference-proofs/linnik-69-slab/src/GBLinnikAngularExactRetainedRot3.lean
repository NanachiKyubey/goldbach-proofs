import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def root3 : ℤ × ℤ := (-140737488355328, 243764480361061)
def rot3 : Array (ℤ×ℤ) := #[(281474976710656, 0), (-140737488355328, 243764480361061), (-140737488355328, -243764480361061), (281474976710655, 0)]
theorem eqRoot3 : approx 3 = root3 := by decide +kernel
theorem eqRot3 : rotationWith 3 root3 = rot3 := by decide +kernel
end GBLinnikAngularExactRetained
