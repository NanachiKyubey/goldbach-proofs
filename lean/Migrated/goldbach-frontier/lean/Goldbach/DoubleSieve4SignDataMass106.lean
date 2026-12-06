import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_110_140_144 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 100 110 140 144 = 14736120216692096 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_111_112 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 111 112 = 16909584847353629197904967 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_112_113 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 112 113 = 16137608710208545401297062 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_113_114 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 113 114 = 15373216933461265828854591 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_114_115 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 114 115 = 14616005267196108478184172 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_115_116 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 115 116 = 13865579429054270577997491 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_116_117 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 116 117 = 13121554474586107838061755 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_117_119 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 117 119 = 24034764727294025360404010 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_119_121 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 119 121 = 21126221356125107266373536 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_121_124 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 121 124 = 26317807605373976477653513 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_100_124_136 : ds4RChunk tabM1 tabM2 tabM3 tabM4 100 124 136 = 40358280479666313285996287 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_101_101_115 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 101 101 101 115 = 8419287480370251299794837 := by
  decide +kernel

end Goldbach.DS4Sign
