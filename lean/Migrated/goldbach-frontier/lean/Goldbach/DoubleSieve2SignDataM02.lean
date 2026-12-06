import Goldbach.DoubleSieve2SignAuxCompute
import Goldbach.DoubleSieve2SignDataWords

set_option Elab.async false

namespace Goldbach.DS2Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_45_47_50 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 45 47 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_45_50_63 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 45 50 63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_45_63_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 45 63 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_46_46_49 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 46 46 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_46_49_56 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 46 49 56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_46_56_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 46 56 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_47_47_51 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 47 47 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_47_51_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 47 51 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_48_48_54 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 48 48 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_48_54_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 48 54 336 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_49_49_62 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 49 49 62 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_ck_45_49_62_336 : ds2Chunk tabM1 tabM2 tabM3 tabM4 false 45 49 62 336 = true := by
  decide +kernel

end Goldbach.DS2Sign
