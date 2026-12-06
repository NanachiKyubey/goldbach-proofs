import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_86_87 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 86 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_87_88 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 87 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_88_90 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 88 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_90_92 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 90 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_92_95 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 92 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_95_100 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 95 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_100_136 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 100 136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_70_136_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 70 136 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_71_71_0_87 : ds3Chunk3 tabP1 tabP2 tabP3 tabP4 true 71 71 71 0 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_71_71_87_524 : ds3Chunk3 tabP1 tabP2 tabP3 tabP4 true 71 71 71 87 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_71_72_0_103 : ds3Chunk3 tabP1 tabP2 tabP3 tabP4 true 71 71 72 0 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_71_71_72_103_524 : ds3Chunk3 tabP1 tabP2 tabP3 tabP4 true 71 71 72 103 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
