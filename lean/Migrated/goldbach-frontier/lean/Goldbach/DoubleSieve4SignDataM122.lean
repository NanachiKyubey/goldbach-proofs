import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_98_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 98 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_98_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 98 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_98_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 98 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_99_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 99 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_99_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 99 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_99_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 99 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_99_105_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 99 105 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_99_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 99 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_100_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 100 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_100_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 100 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_100_105_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 100 105 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_100_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 100 114 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
