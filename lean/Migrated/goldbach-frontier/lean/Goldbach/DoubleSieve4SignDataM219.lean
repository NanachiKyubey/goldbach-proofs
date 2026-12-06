import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_95_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 95 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_95_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 95 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_95_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 95 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_106_126 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 106 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96_126_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 96 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_97_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 95 97 98 100 = true := by
  decide +kernel

end Goldbach.DS4Sign
