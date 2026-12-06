import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: minorant sign chunks, shard 02 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sM_c1_41_43_44`: 186296
* `sM_c1_41_44_45`: 142845
* `sM_c1_41_45_47`: 186348
* `sM_c1_41_47_53`: 195572
* `sM_c1_41_53_300`: 82893
* `sM_ck_42_42_42_51`: 198318
* `sM_ck_42_42_51_300`: 30176
* `sM_c1_42_43_44`: 177143
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_41_43_44 : dsChunk1 tabM1 tabM2 tabM3 false 41 43 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_41_44_45 : dsChunk1 tabM1 tabM2 tabM3 false 41 44 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_41_45_47 : dsChunk1 tabM1 tabM2 tabM3 false 41 45 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_41_47_53 : dsChunk1 tabM1 tabM2 tabM3 false 41 47 53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_41_53_300 : dsChunk1 tabM1 tabM2 tabM3 false 41 53 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_42_42_42_51 : dsChunk tabM1 tabM2 tabM3 false 42 42 42 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_42_42_51_300 : dsChunk tabM1 tabM2 tabM3 false 42 42 51 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_42_43_44 : dsChunk1 tabM1 tabM2 tabM3 false 42 43 44 = true := by
  decide +kernel

end Goldbach.DSData
