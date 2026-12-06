import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: overshoot chunks (minorant), shard 02 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `r_46_46_64`: 191797
* `r_47_47_64`: 153786
* `r_48_48_63`: 121124
* `r_49_49_63`: 93492
* `r_50_50_63`: 70384
* `r_51_51_63`: 51473
* `r_52_52_62`: 36279
* `r_53_53_62`: 24449
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_46_46_64 : dsRChunk tabM1 tabM2 tabM3 46 46 64 = 1138330839945838250227397253 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_47_47_64 : dsRChunk tabM1 tabM2 tabM3 47 47 64 = 950862788139639247345332276 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_48_48_63 : dsRChunk tabM1 tabM2 tabM3 48 48 63 = 818188096617185851984700117 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_49_49_63 : dsRChunk tabM1 tabM2 tabM3 49 49 63 = 724500093033211963178032440 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_50_50_63 : dsRChunk tabM1 tabM2 tabM3 50 50 63 = 637309037304599567088970914 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_51_51_63 : dsRChunk tabM1 tabM2 tabM3 51 51 63 = 545806062067972236222359456 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_52_52_62 : dsRChunk tabM1 tabM2 tabM3 52 52 62 = 450968359520345069853896147 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_53_53_62 : dsRChunk tabM1 tabM2 tabM3 53 53 62 = 354627496907832280384853701 := by
  decide +kernel

end Goldbach.DSData
