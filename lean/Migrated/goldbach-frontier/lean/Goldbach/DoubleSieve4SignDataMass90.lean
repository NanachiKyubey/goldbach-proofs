import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_95_123_127 : ds4RChunk tabM1 tabM2 tabM3 tabM4 95 123 127 = 23065771718959578514415536 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_95_127_137 : ds4RChunk tabM1 tabM2 tabM3 tabM4 95 127 137 = 21237331089722530459288809 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_96_96_107 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 96 96 107 = 16652250599196986886141035 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_96_107_123 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 96 107 123 = 10574369582677046245093975 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_96_123_150 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 96 123 150 = 3826030305207064105186492 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_97_97_109 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 97 97 109 = 32083855170396309999935325 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_97_109_126 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 97 109 126 = 18339431871648826138713970 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_97_126_150 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 97 126 150 = 5943242769596413826650416 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_98_98_110 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 98 98 110 = 28701036135340916329853825 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_98_110_128 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 98 110 128 = 16832490655909505811743732 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_98_128_149 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 98 128 149 = 4742902908610661975005251 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_99_99_111 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 96 99 99 111 = 25724032225923167701258627 := by
  decide +kernel

end Goldbach.DS4Sign
