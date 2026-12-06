import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: minorant sign chunks, shard 01 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sM_c1_40_44_45`: 150752
* `sM_c1_40_45_47`: 198331
* `sM_c1_40_47_52`: 189290
* `sM_c1_40_52_300`: 105536
* `sM_ck_41_41_41_45`: 174287
* `sM_ck_41_41_45_300`: 134979
* `sM_ck_41_42_42_49`: 190157
* `sM_ck_41_42_49_300`: 49622
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_40_44_45 : dsChunk1 tabM1 tabM2 tabM3 false 40 44 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_40_45_47 : dsChunk1 tabM1 tabM2 tabM3 false 40 45 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_40_47_52 : dsChunk1 tabM1 tabM2 tabM3 false 40 47 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_40_52_300 : dsChunk1 tabM1 tabM2 tabM3 false 40 52 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_41_41_41_45 : dsChunk tabM1 tabM2 tabM3 false 41 41 41 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_41_41_45_300 : dsChunk tabM1 tabM2 tabM3 false 41 41 45 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_41_42_42_49 : dsChunk tabM1 tabM2 tabM3 false 41 42 42 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_41_42_49_300 : dsChunk tabM1 tabM2 tabM3 false 41 42 49 300 = true := by
  decide +kernel

end Goldbach.DSData
