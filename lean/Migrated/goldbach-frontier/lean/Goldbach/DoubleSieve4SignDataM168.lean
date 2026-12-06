import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_106_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 106 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_92_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 92 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_93_93_0_117 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 93 93 0 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_93_93_117_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 89 93 93 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_93_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 93 94 95 = true := by
  decide +kernel

end Goldbach.DS4Sign
