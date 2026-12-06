import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_122_125 : ds4RChunk tabM1 tabM2 tabM3 tabM4 96 122 125 = 20666720420282358603756054 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_96_125_137 : ds4RChunk tabM1 tabM2 tabM3 tabM4 96 125 137 = 32408470103007488652202883 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_97_97_109 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 97 97 109 = 15199133240415353083845176 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_97_109_127 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 97 109 127 = 9091633151105911295459881 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_97_127_149 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 97 127 149 = 2752157609579053142877542 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_98_98_110 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 98 98 110 = 27785449309513510602234231 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_98_110_129 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 98 110 129 = 16950141113987821185904228 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_98_129_149 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 98 129 149 = 4281392010739030355356222 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_99_99_112 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 99 99 112 = 26356681480955397949260466 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_99_112_134 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 99 112 134 = 15986019969890938580838886 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_99_134_149 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 99 134 149 = 1300969381298446817728990 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_97_100_100_113 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 97 100 100 113 = 23783088508541614192109518 := by
  decide +kernel

end Goldbach.DS4Sign
