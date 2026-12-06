import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_121_126 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 95 121 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_126_154 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 95 126 154 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_154_641 : ds4Chunk1 tabM1 tabM2 tabM3 tabM4 false 95 154 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_103_110 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 103 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_96_110_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 96 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 97 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_97_98_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 97 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_97_100_103 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 96 97 100 103 = true := by
  decide +kernel

end Goldbach.DS4Sign
