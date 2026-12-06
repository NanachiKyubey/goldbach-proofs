import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_86_88 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 86 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_88_91 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 88 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_91_96 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 91 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_96_200 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 96 200 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_86_200_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 86 200 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_87_90 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 87 90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_90_94 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 90 94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_94_107 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 94 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_87_107_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 87 107 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_88_91 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 88 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_91_96 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 91 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_88_96_524 : ds3Chunk1 tabP1 tabP2 tabP3 tabP4 true 88 96 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
