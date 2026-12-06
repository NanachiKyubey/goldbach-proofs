import Goldbach.DoubleSieve2SignAuxCompute
import Goldbach.DoubleSieve2SignDataWords

set_option Elab.async false

namespace Goldbach.DS2Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_46_49_49_66 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 46 49 49 66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_46_49_66_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 46 49 66 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_50_51 : ds2Chunk1 tabM1 tabM2 tabM3 tabM4 false 46 50 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_51_52 : ds2Chunk1 tabM1 tabM2 tabM3 tabM4 false 46 51 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_52_54 : ds2Chunk1 tabM1 tabM2 tabM3 tabM4 false 46 52 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_54_58 : ds2Chunk1 tabM1 tabM2 tabM3 tabM4 false 46 54 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c1_46_58_336 : ds2Chunk1 tabM1 tabM2 tabM3 tabM4 false 46 58 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_47_47_47_51 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 47 47 47 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_47_47_51_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 47 47 51 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_47_48_48_55 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 47 48 48 55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_47_48_55_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 47 48 55 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_47_49_49_73 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 47 49 49 73 = true := by
  decide +kernel

end Goldbach.DS2Sign
