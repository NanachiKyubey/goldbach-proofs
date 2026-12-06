import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 100 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_101_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 101 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_103_106 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 103 106 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_106_113 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 106 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_95_113_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 95 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_96_100_101 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 96 100 101 = true := by
  decide +kernel

end Goldbach.DS4Sign
