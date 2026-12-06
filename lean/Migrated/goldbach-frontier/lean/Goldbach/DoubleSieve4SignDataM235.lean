import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_112_113 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 112 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_113_115 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 113 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_115_117 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 115 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_117_120 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 117 120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_120_125 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 120 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_125_154 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 125 154 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_99_154_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 99 154 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_100_100_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 100 100 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_100_104_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 100 104 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_100_127_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 100 127 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_101_101_109 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 101 101 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_101_109_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 100 101 109 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
