import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_93_123_127 : ds4RChunk tabM1 tabM2 tabM3 tabM4 93 123 127 = 20502588784587645675813148 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_93_127_137 : ds4RChunk tabM1 tabM2 tabM3 tabM4 93 127 137 = 20346967629267870696677756 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_94_94_104 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 94 94 104 = 20056406562693402488691624 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_94_104_117 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 94 104 117 = 12777079443041875985193572 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_94_117_144 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 94 117 144 = 7886715932319943732660209 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_94_144_151 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 94 144 151 = 31548623355480234 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_95_95_106 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 95 95 106 = 40000406454803884804481707 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_95_106_121 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 95 106 121 = 25392761114927565442992159 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_95_121_151 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 95 121 151 = 8888623029976772557781313 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_96_96_107 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 96 96 107 = 36140238943478702927365871 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_96_107_122 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 96 107 122 = 23069507712705191688742940 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94_96_122_151 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 94 96 122 151 = 7464352720006483661837631 := by
  decide +kernel

end Goldbach.DS4Sign
