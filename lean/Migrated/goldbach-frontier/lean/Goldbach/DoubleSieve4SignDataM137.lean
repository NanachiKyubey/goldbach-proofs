import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_92_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 92 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_92_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 92 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_92_109_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 92 109 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_92_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 92 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_93_0_115 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 93 93 0 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_93_115_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 93 93 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_94_0_157 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 93 94 0 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_94_157_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 87 93 94 157 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_87_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 87 93 98 99 = true := by
  decide +kernel

end Goldbach.DS4Sign
