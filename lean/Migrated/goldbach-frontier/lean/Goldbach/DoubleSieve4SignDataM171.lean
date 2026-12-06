import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_95_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 95 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_96_97 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_97_98 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_89_96_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 89 96 102 105 = true := by
  decide +kernel

end Goldbach.DS4Sign
