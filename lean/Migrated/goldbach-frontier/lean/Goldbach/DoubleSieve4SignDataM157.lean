import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_95_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 95 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_95_108_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 95 108 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_95_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 95 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_96_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 96 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_88_97_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 88 97 97 98 = true := by
  decide +kernel

end Goldbach.DS4Sign
