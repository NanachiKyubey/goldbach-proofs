import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_106_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 106 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_91_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 91 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_92_0_112 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 92 92 0 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_92_112_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 92 92 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_93_0_117 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 92 93 0 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_93_117_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 90 92 93 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_90_92_94_95 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 90 92 94 95 = true := by
  decide +kernel

end Goldbach.DS4Sign
