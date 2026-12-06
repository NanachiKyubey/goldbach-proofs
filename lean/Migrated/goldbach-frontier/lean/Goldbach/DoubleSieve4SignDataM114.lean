import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_104_107 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 90 104 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_107_114 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 90 107 114 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_90_114_641 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 90 114 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_91_0_107 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 91 0 107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_91_107_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 91 107 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_92_0_110 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 92 0 110 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_92_110_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 92 110 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_93_0_113 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 93 0 113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_93_113_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 93 113 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_94_0_117 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 94 0 117 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_94_117_641 : ds4Chunk3 tabM1 tabM2 tabM3 tabM4 false 86 91 94 117 641 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_86_91_95_96 : ds4Chunk tabM1 tabM2 tabM3 tabM4 false 86 91 95 96 = true := by
  decide +kernel

end Goldbach.DS4Sign
