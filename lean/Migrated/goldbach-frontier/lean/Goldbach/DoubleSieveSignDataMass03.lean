import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: overshoot chunks (minorant), shard 03 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `r_54_54_62`: 15514
* `r_55_55_62`: 9127
* `r_56_56_61`: 4808
* `r_57_57_61`: 2205
* `r_58_58_61`: 795
* `r_59_59_61`: 165
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_54_54_62 : dsRChunk tabM1 tabM2 tabM3 54 54 62 = 260085233232466192172120438 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_55_55_62 : dsRChunk tabM1 tabM2 tabM3 55 55 62 = 170896626537633782057264374 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_56_56_61 : dsRChunk tabM1 tabM2 tabM3 56 56 61 = 90946242679186129884478657 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_57_57_61 : dsRChunk tabM1 tabM2 tabM3 57 57 61 = 34152368087997691853828188 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_58_58_61 : dsRChunk tabM1 tabM2 tabM3 58 58 61 = 7852040323488189131668299 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_59_59_61 : dsRChunk tabM1 tabM2 tabM3 59 59 61 = 521149875338234769415921 := by
  decide +kernel

end Goldbach.DSData
