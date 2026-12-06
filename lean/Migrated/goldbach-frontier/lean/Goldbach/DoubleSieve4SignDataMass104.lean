import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_99_123_129 : ds4RChunk tabM1 tabM2 tabM3 tabM4 99 123 129 = 36819312595754608706449755 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_99_129_136 : ds4RChunk tabM1 tabM2 tabM3 tabM4 99 129 136 = 11263738391117922591067137 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_100_100_113 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 100 100 113 = 9963289569096150002054477 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_100_113_141 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 100 113 141 = 8112629138345784658843324 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_100_141_147 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 100 141 147 = 21843440750429620 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_101_101_115 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 101 101 115 = 18119859618200632920889434 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_101_115_147 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 101 115 147 = 14836835596489075264325688 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_102_102_117 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 102 102 117 = 16300166180868422565782468 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_102_117_147 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 102 117 147 = 13290730099871681063096787 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_103_103_118 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 103 103 118 = 14195186129643112797534579 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_103_118_146 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 103 118 146 = 12502035443892791891735752 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_104_104_120 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 104 104 120 = 13238556566583974214242405 := by
  decide +kernel

end Goldbach.DS4Sign
