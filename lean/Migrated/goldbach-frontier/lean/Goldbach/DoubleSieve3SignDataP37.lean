import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_80_80_84 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 80 80 84 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_80_84_111 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 80 84 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_80_111_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 80 111 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_81_81_86 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 81 81 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_81_86_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 81 86 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_82_82_93 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 82 82 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_82_93_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 82 93 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_83_83_107 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 83 83 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_83_107_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 71 83 107 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_84_85 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 71 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_85_86 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 71 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_86_87 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 71 86 87 = true := by
  decide +kernel

end Goldbach.DS3Sign
