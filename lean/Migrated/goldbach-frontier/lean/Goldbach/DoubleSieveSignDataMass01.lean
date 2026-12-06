import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: overshoot chunks (minorant), shard 01 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `r_42_46_55`: 194782
* `r_42_55_65`: 33050
* `r_43_43_48`: 187069
* `r_43_48_65`: 155276
* `r_44_44_50`: 185616
* `r_44_50_64`: 100067
* `r_45_45_53`: 189364
* `r_45_53_64`: 46289
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_42_46_55 : dsRChunk tabM1 tabM2 tabM3 42 46 55 = 1217113952257299527628447358 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_42_55_65 : dsRChunk tabM1 tabM2 tabM3 42 55 65 = 113274243499607753684678147 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_43_43_48 : dsRChunk tabM1 tabM2 tabM3 43 43 48 = 1610437955925093911082925642 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_43_48_65 : dsRChunk tabM1 tabM2 tabM3 43 48 65 = 770756677871192015478483791 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_44_44_50 : dsRChunk tabM1 tabM2 tabM3 44 44 50 = 1361249032465030609408195911 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_44_50_64 : dsRChunk tabM1 tabM2 tabM3 44 50 64 = 484096255476620805107283280 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_45_45_53 : dsRChunk tabM1 tabM2 tabM3 45 45 53 = 1130995166642669713063282086 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_45_53_64 : dsRChunk tabM1 tabM2 tabM3 45 53 64 = 287765719136660486521409570 := by
  decide +kernel

end Goldbach.DSData
