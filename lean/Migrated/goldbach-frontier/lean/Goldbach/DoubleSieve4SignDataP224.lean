import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_97_103_111 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 97 103 111 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_97_111_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 97 111 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_98_98_100 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 98 98 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_98_100_103 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 98 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_98_103_112 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 98 103 112 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_98_112_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 98 112 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_99_99_101 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 99 99 101 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_99_101_105 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 99 101 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_99_105_126 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 99 105 126 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_99_126_641 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 99 126 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_100_100_103 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 100 100 103 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sP_96_100_103_115 : ds4Chunk tabP1 tabP2 tabP3 tabP4 true 96 100 103 115 = true := by
  decide +kernel

end Goldbach.DS4Sign
