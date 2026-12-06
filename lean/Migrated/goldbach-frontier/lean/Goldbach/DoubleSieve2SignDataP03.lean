import Goldbach.DoubleSieve2SignAuxCompute
import Goldbach.DoubleSieve2SignDataWords

set_option Elab.async false

namespace Goldbach.DS2Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_50_51 : ds2Chunk1 tabP1 tabP2 tabP3 tabP4 true 45 50 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_51_52 : ds2Chunk1 tabP1 tabP2 tabP3 tabP4 true 45 51 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_52_54 : ds2Chunk1 tabP1 tabP2 tabP3 tabP4 true 45 52 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_54_58 : ds2Chunk1 tabP1 tabP2 tabP3 tabP4 true 45 54 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_c1_45_58_336 : ds2Chunk1 tabP1 tabP2 tabP3 tabP4 true 45 58 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_46_46_49 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 46 46 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_46_49_57 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 46 49 57 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_46_57_336 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 46 57 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_47_47_51 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 47 47 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_47_51_336 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 47 51 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_48_48_54 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 48 48 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_ck_46_48_54_336 : ds2Chunk tabP1 tabP2 tabP3 tabP4 true 46 48 54 336 = true := by
  decide +kernel

end Goldbach.DS2Sign
