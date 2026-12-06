import Goldbach.DoubleSieve2SignAuxCompute
import Goldbach.DoubleSieve2SignDataWords

set_option Elab.async false

namespace Goldbach.DS2Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_57_58 : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 57 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_58_60 : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 58 60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_60_64 : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 60 64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_64_83 : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 64 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_c0_83_336 : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 83 336 = true := by
  decide +kernel

end Goldbach.DS2Sign
