import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_88_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 88 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_88_105_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 88 105 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_88_108_116 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 88 108 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_88_116_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 88 116 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_89_0_98 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 89 0 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_89_98_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 89 98 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_90_0_102 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 90 0 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_90_102_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 90 102 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_91_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 91 0 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_91_106_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 91 106 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_92_0_109 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 92 0 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_89_92_109_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 89 92 109 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
