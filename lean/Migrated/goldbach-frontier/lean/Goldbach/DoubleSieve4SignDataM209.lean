import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_96_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 96 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_96_104_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 96 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_96_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 96 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_97_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 97 125 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_98_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_98_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 98 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_93_98_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 93 98 102 106 = true := by
  decide +kernel

end Goldbach.DS4Sign
