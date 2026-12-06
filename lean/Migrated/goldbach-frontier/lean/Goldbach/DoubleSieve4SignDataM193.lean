import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_95_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 95 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_95_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 95 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_95_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 95 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_95_107_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 95 107 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_95_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 95 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_103_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_91_96_107_127 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 91 96 107 127 = true := by
  decide +kernel

end Goldbach.DS4Sign
