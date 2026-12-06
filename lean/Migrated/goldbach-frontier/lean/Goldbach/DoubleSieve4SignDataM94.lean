import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_103_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 103 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_105_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 105 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_109_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 109 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_93_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 93 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_94_94_0_130 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 94 94 0 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_94_94_130_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 85 94 94 130 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_94_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 94 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_94_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 94 96 97 = true := by
  decide +kernel

end Goldbach.DS4Sign
