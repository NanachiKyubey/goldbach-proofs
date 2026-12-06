import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_87_89_94 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 87 89 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_87_94_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 87 94 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_87_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 87 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_88_0_91 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 88 0 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_88_91_102 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 88 91 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_88_102_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 88 102 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_89_0_95 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 89 0 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_89_95_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 89 95 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_89_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 89 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_90_0_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 90 0 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_90_100_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 90 100 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_91_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 85 91 0 103 = true := by
  decide +kernel

end Goldbach.DS4Sign
