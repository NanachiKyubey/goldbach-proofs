import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_101_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 101 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_107_115 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 107 115 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_94_115_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 94 115 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_95_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 95 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_95_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 95 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_95_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 95 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_83_95_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 83 95 99 100 = true := by
  decide +kernel

end Goldbach.DS4Sign
