import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_95_96 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_96_97 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_97_98 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_98_100 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_100_103 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_103_107 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_107_113 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 107 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_113_157 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 113 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_157_524 : ds3Chunk0 tabM1 tabM2 tabM3 tabM4 false 157 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
