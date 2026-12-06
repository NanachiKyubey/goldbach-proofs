import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84_87_88 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 84 87 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84_88_90 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 84 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84_90_93 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 84 90 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84_93_103 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 84 93 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_84_103_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 84 103 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_0_86 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 0 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_86_87 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_87_88 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 87 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_88_90 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_90_94 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 90 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_94_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 94 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_83_85_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 83 85 107 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
