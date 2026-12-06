import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: minorant sign chunks, shard 00 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sM_ck_40_40_40_42`: 150746
* `sM_ck_40_40_42_47`: 180649
* `sM_ck_40_40_47_300`: 95995
* `sM_ck_40_41_41_45`: 182604
* `sM_ck_40_41_45_300`: 142437
* `sM_ck_40_42_42_49`: 198471
* `sM_ck_40_42_49_300`: 52831
* `sM_c1_40_43_44`: 195800
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_40_40_42 : dsChunk tabM1 tabM2 tabM3 false 40 40 40 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_40_42_47 : dsChunk tabM1 tabM2 tabM3 false 40 40 42 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_40_47_300 : dsChunk tabM1 tabM2 tabM3 false 40 40 47 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_41_41_45 : dsChunk tabM1 tabM2 tabM3 false 40 41 41 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_41_45_300 : dsChunk tabM1 tabM2 tabM3 false 40 41 45 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_42_42_49 : dsChunk tabM1 tabM2 tabM3 false 40 42 42 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_40_42_49_300 : dsChunk tabM1 tabM2 tabM3 false 40 42 49 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_40_43_44 : dsChunk1 tabM1 tabM2 tabM3 false 40 43 44 = true := by
  decide +kernel

end Goldbach.DSData
