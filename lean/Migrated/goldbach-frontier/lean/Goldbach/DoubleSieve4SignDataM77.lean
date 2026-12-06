import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_102_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 102 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_105_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 105 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_107_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 107 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_111_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 111 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_85_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 85 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_86_86_0_88 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 86 86 0 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_86_86_88_91 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 86 86 88 91 = true := by
  decide +kernel

end Goldbach.DS4Sign
