import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_88_91_100 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 88 91 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_88_100_178 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 88 100 178 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_88_178_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 88 178 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_89_0_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 89 0 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_89_93_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 89 93 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_89_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 89 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_90_0_98 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 90 0 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_90_98_121 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 90 98 121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_90_121_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 90 121 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_91_0_102 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 91 0 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_91_102_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 91 102 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_85_92_0_106 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 85 92 0 106 = true := by
  decide +kernel

end Goldbach.DS4Sign
