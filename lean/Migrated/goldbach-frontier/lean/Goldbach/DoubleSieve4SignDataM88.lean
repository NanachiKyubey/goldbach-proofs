import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 89 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 89 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 89 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_110_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 89 110 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 89 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_90_0_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 90 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_90_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 90 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 91 106 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_92_0_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 92 0 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_92_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 92 109 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_93_0_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 90 93 0 112 = true := by
  decide +kernel

end Goldbach.DS4Sign
