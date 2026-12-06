import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_75_90_93 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 75 90 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_75_93_97 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 75 93 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_75_97_108 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 75 97 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_75_108_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 75 108 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_76_76_78 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 76 76 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_76_78_81 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 76 78 81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_76_81_86 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 76 81 86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_76_86_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 76 86 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_77_77_79 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 77 77 79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_77_79_82 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 77 79 82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_77_82_93 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 77 82 93 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_76_77_93_524 : ds3Chunk tabP1 tabP2 tabP3 tabP4 true 76 77 93 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
