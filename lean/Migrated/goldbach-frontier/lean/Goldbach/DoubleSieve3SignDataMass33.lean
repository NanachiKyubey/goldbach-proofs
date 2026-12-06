import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_101_101_106 : ds3RChunk tabM1 tabM2 tabM3 tabM4 101 101 106 = 7959165054353720206149463 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_102_102_106 : ds3RChunk tabM1 tabM2 tabM3 tabM4 102 102 106 = 2755277075239009757723334 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_103_103_106 : ds3RChunk tabM1 tabM2 tabM3 tabM4 103 103 106 = 544904017415433687848458 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_104_104_105 : ds3RChunk tabM1 tabM2 tabM3 tabM4 104 104 105 = 22115457391011075573743 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_two : ds3RChunk2 tabM1 tabM2 tabM3 tabM4 = 87801461621575558739622718425 := by
  decide +kernel

end Goldbach.DS3Sign
