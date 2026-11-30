import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def root13 : ℤ × ℤ := (249233714199047, 130807944027921)
def rot13 : Array (ℤ×ℤ) := #[(281474976710656, 0), (249233714199047, 130807944027921), (159896011356297, 231649364485660), (33928059267648, 279422707217208), (-99812402321780, 263183675133959), (-210687045409132, 186652434784634), (-273295825447395, 67361371031836), (-273295825447396, -67361371031832), (-210687045409135, -186652434784631), (-99812402321785, -263183675133957), (33928059267641, -279422707217208), (159896011356289, -231649364485663), (249233714199039, -130807944027927), (281474976710650, -10)]
theorem eqRoot13 : approx 13 = root13 := by decide +kernel
theorem eqRot13 : rotationWith 13 root13 = rot13 := by decide +kernel
end GBLinnikAngularExactRetained
