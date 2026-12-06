import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_104_104_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 104 104 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_104_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 104 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_105_105_140 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 105 105 140 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_105_140_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 97 105 140 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_106_107 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 106 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_107_108 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 107 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_108_109 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 108 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_109_110 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 109 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_110_111 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 110 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_111_112 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 111 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_113_114 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 97 113 114 = true := by
  decide +kernel

end Goldbach.DS4Sign
