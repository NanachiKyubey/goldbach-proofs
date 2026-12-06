import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_96_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 96 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_96_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 96 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_96_104_111 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 96 104 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_96_111_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 96 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_104_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_97_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 97 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_92_98_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 92 98 100 102 = true := by
  decide +kernel

end Goldbach.DS4Sign
