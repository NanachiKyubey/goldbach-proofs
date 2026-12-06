import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_117_119 : ds4RChunk tabM1 tabM2 tabM3 tabM4 101 117 119 = 24930278100326026458371410 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_119_121 : ds4RChunk tabM1 tabM2 tabM3 tabM4 101 119 121 = 21871772006716295909841681 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_121_125 : ds4RChunk tabM1 tabM2 tabM3 tabM4 101 121 125 = 34720735241101047857649522 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_125_135 : ds4RChunk tabM1 tabM2 tabM3 tabM4 101 125 135 = 32660380825908613691047500 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_102_102_117 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 102 102 117 = 7414038185169998420840312 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_102_117_146 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 102 117 146 = 7072377277119616221094619 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_103_103_119 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 103 103 119 = 14344156677871942796825968 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_103_119_146 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 103 119 146 = 12587461662477608053443002 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_104_104_121 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 104 104 121 = 13912633182384788022631184 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_104_121_145 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 104 121 145 = 10923223387906896914154509 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_105_105_123 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 105 105 123 = 14309032772576632607632489 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_105_123_145 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 102 105 123 145 = 9276706808947356669802247 := by
  decide +kernel

end Goldbach.DS4Sign
