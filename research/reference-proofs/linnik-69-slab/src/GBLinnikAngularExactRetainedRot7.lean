import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def root7 : ℤ × ℤ := (175496777457518, 220065998319346)
def rot7 : Array (ℤ×ℤ) := #[(281474976710656, 0), (175496777457518, 220065998319346), (-62634074702988, 274417811375945), (-253600191109858, 122127415363244), (-253600191109856, -122127415363248), (-62634074702984, -274417811375945), (175496777457518, -220065998319342), (281474976710651, 2)]
theorem eqRoot7 : approx 7 = root7 := by decide +kernel
theorem eqRot7 : rotationWith 7 root7 = rot7 := by decide +kernel
end GBLinnikAngularExactRetained
