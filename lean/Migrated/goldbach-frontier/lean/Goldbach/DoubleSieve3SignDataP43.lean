import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_82_82_95 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 72 82 82 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_82_95_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 72 82 95 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_83_83_111 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 72 83 83 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_83_111_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 72 83 111 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_84_85 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 84 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_85_86 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 85 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_86_87 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_87_89 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 87 89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_89_91 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 89 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_91_94 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 91 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_94_98 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 94 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_72_98_111 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 72 98 111 = true := by
  decide +kernel

end Goldbach.DS3Sign
