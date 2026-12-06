import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_85_123_125 : ds4RChunk tabM1 tabM2 tabM3 tabM4 85 123 125 = 3571448518563190853591973 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_85_125_128 : ds4RChunk tabM1 tabM2 tabM3 tabM4 85 125 128 = 4434443587501512092323477 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_85_128_139 : ds4RChunk tabM1 tabM2 tabM3 tabM4 85 128 139 = 6984919391471804713694980 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_86_86_94 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 86 86 94 = 6931144347669859432791678 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_86_94_103 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 86 94 103 = 12958617528720551326190900 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_86_103_114 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 86 103 114 = 14465933940899219785662842 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_86_114_130 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 86 114 130 = 15788749472356363708027819 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_86_130_157 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 86 130 157 = 7109450436184916697682865 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_87_87_95 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 87 87 95 = 13749953742945383040866616 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_87_95_105 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 87 95 105 = 28341552284814651055076259 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_87_105_117 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 87 105 117 = 32633212340273627778883870 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_86_87_117_135 : ds4RChunk3 tabM1 tabM2 tabM3 tabM4 86 87 117 135 = 32599141238899833169383285 := by
  decide +kernel

end Goldbach.DS4Sign
