import Goldbach.DoubleSieveSignAuxCompute
import Goldbach.DoubleSieveSignDataWords

/-!
# Double sieve sign data: majorant sign chunks, shard 04 (module S-data)

Generated certificate shard. Each theorem is one `decide +kernel`
on the S-core chunk checks (`Goldbach/DoubleSieveSignAuxCompute.lean`) for the table words of
`Goldbach/DoubleSieveSignDataWords.lean`; the chunks are joined in `Goldbach/DoubleSieveSignData.lean`.
Visited marks per chunk (the cost unit; at most 200000):

* `sP_c1_43_55_300`: 49169
* `sP_c1_44_44_45`: 119718
* `sP_c1_44_45_47`: 153925
* `sP_c1_44_47_56`: 197795
* `sP_c1_44_56_300`: 37260
* `sP_c1_45_45_48`: 188727
* `sP_c1_45_48_300`: 177741
* `sP_c1_46_46_52`: 189974
-/

set_option Elab.async false

namespace Goldbach.DSData

open Goldbach.DSSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_43_55_300 : dsChunk1 tabP1 tabP2 tabP3 true 43 55 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_44_44_45 : dsChunk1 tabP1 tabP2 tabP3 true 44 44 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_44_45_47 : dsChunk1 tabP1 tabP2 tabP3 true 44 45 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_44_47_56 : dsChunk1 tabP1 tabP2 tabP3 true 44 47 56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_44_56_300 : dsChunk1 tabP1 tabP2 tabP3 true 44 56 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_45_48 : dsChunk1 tabP1 tabP2 tabP3 true 45 45 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_48_300 : dsChunk1 tabP1 tabP2 tabP3 true 45 48 300 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_46_46_52 : dsChunk1 tabP1 tabP2 tabP3 true 46 46 52 = true := by
  decide +kernel

end Goldbach.DSData
