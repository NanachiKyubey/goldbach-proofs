import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: minorant sign chunks, shard 03 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sM_c1_42_44_45`: 134869
* `sM_c1_42_45_47`: 174959
* `sM_c1_42_47_54`: 198906
* `sM_c1_42_54_300`: 64224
* `sM_c1_43_43_44`: 167941
* `sM_c1_43_44_45`: 127233
* `sM_c1_43_45_47`: 164145
* `sM_c1_43_47_55`: 199473
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_42_44_45 : dsChunk1 tabM1 tabM2 tabM3 false 42 44 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_42_45_47 : dsChunk1 tabM1 tabM2 tabM3 false 42 45 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_42_47_54 : dsChunk1 tabM1 tabM2 tabM3 false 42 47 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_42_54_300 : dsChunk1 tabM1 tabM2 tabM3 false 42 54 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_43_43_44 : dsChunk1 tabM1 tabM2 tabM3 false 43 43 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_43_44_45 : dsChunk1 tabM1 tabM2 tabM3 false 43 44 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_43_45_47 : dsChunk1 tabM1 tabM2 tabM3 false 43 45 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_43_47_55 : dsChunk1 tabM1 tabM2 tabM3 false 43 47 55 = true := by
  decide +kernel

end Goldbach.DSData
