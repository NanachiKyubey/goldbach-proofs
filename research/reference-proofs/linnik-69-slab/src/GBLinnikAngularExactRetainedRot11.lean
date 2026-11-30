import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def root11 : ℤ × ℤ := (236791818561413, 152176861502144)
def rot11 : Array (ℤ×ℤ) := #[(281474976710656, 0), (236791818561413, 152176861502144), (116928931109961, 256038644707679), (-40058065788555, 278609967301140), (-184326909835971, 212724593840448), (-270073262402175, 79300664875571), (-270073262402173, -79300664875577), (-184326909835966, -212724593840452), (-40058065788549, -278609967301139), (116928931109964, -256038644707674), (236791818561410, -152176861502138), (281474976710648, 3)]
theorem eqRoot11 : approx 11 = root11 := by decide +kernel
theorem eqRot11 : rotationWith 11 root11 = rot11 := by decide +kernel
end GBLinnikAngularExactRetained
