import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_110_129 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 92 110 129 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_92_129_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 92 129 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_93_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 93 0 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_93_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 93 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_94_0_117 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 94 0 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_94_117_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 94 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_95_0_168 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 95 0 168 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_95_168_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 83 93 95 168 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_93_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 93 99 100 = true := by
  decide +kernel

end Goldbach.DS4Sign
