import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_95_99_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 95 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_95_101_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 95 101 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_95_104_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 95 104 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_95_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 95 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_102_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 102 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_106_125 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 106 125 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_94_96_125_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 94 96 125 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
