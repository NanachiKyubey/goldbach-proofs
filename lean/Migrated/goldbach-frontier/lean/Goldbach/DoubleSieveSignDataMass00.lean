import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: overshoot chunks (minorant), shard 00 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `r_40_40_43`: 171157
* `r_40_43_47`: 169419
* `r_40_47_58`: 196825
* `r_40_58_65`: 14318
* `r_41_41_45`: 198413
* `r_41_45_52`: 199648
* `r_41_52_65`: 77138
* `r_42_42_46`: 177656
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_40_40_43 : dsRChunk tabM1 tabM2 tabM3 40 40 43 = 1319662244962933865884328885 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_40_43_47 : dsRChunk tabM1 tabM2 tabM3 40 43 47 = 1798111126101574192075924950 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_40_47_58 : dsRChunk tabM1 tabM2 tabM3 40 47 58 = 1112483886939797955772406704 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_40_58_65 : dsRChunk tabM1 tabM2 tabM3 40 58 65 = 19550188011741882539184017 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_41_41_45 : dsRChunk tabM1 tabM2 tabM3 41 41 45 = 1644711080004364670378603832 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_41_45_52 : dsRChunk tabM1 tabM2 tabM3 41 45 52 = 1595610422917561146498954073 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_41_52_65 : dsRChunk tabM1 tabM2 tabM3 41 52 65 = 196360338545481309558084161 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_42_42_46 : dsRChunk tabM1 tabM2 tabM3 42 42 46 = 1531532075762234410066137793 := by
  decide +kernel

end Goldbach.DSData
