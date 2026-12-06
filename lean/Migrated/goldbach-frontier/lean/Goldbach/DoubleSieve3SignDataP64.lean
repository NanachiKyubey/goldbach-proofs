import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_82_83 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_83_84 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_84_85 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_85_87 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 85 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_87_89 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_89_92 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 89 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_92_97 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 92 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_97_132 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 97 132 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_81_132_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 81 132 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_82_82_83 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 82 82 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_82_83_84 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 82 83 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_82_84_85 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 82 84 85 = true := by
  decide +kernel

end Goldbach.DS3Sign
