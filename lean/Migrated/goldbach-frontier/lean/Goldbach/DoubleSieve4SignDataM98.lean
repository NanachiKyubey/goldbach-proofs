import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_98_99 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 98 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_102_104 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 102 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_104_108 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 104 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_108_128 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 108 128 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_98_128_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 98 128 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_99_99_100 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 99 99 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_99_100_102 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 99 100 102 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_99_102_105 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 99 102 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_99_105_112 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 99 105 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_85_99_112_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 85 99 112 641 = true := by
  decide +kernel

end Goldbach.DS4Sign
