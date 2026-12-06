import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_104_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 90 104 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_106_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 90 106 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_110_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 90 110 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_90_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 90 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_91_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 91 0 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_91_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 91 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_93_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 93 0 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_93_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 93 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_94_0_116 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 94 0 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_91_94_116_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 91 94 116 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
