import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_89_93 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 89 89 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_93_103 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 89 93 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_89_103_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 89 103 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_90_90_95 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 90 90 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_90_95_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 90 95 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_91_91_97 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 91 91 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_91_97_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 91 97 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_92_92_101 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 92 92 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_92_101_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 92 101 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_93_113 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 93 93 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_93_113_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 93 113 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_94_95 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 94 95 = true := by
  decide +kernel

end Goldbach.DS3Sign
