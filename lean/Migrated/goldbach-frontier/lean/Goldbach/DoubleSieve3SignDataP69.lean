import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_95_96 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 95 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_97 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 96 97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_97_98 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 97 98 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_98_100 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_100_103 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_103_107 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 103 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_107_113 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 107 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_113_157 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 113 157 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_157_524 : ds3Chunk0 tabP1 tabP2 tabP3 tabP4 true 157 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
