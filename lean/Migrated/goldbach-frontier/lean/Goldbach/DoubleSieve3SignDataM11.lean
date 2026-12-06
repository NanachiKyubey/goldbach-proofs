import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_79_81_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 79 81 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_79_85_112 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 79 85 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_79_112_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 79 112 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_80_80_83 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 80 80 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_80_83_92 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 80 83 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_80_92_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 80 92 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_81_81_85 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 81 81 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_81_85_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 81 85 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_82_82_89 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 82 82 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_82_89_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 82 89 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_83_83_98 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 83 83 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_83_98_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 83 98 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
