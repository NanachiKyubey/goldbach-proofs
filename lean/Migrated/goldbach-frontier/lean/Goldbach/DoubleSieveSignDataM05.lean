import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: minorant sign chunks, shard 05 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sM_c1_46_52_300`: 77202
* `sM_c0_47_48`: 198892
* `sM_c0_48_49`: 151687
* `sM_c0_49_50`: 118070
* `sM_c0_50_52`: 164526
* `sM_c0_52_59`: 197202
* `sM_c0_59_300`: 69098
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_52_300 : dsChunk1 tabM1 tabM2 tabM3 false 46 52 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_47_48 : dsChunk0 tabM1 tabM2 tabM3 false 47 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_48_49 : dsChunk0 tabM1 tabM2 tabM3 false 48 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_49_50 : dsChunk0 tabM1 tabM2 tabM3 false 49 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_50_52 : dsChunk0 tabM1 tabM2 tabM3 false 50 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_52_59 : dsChunk0 tabM1 tabM2 tabM3 false 52 59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_59_300 : dsChunk0 tabM1 tabM2 tabM3 false 59 300 = true := by
  decide +kernel

end Goldbach.DSData
