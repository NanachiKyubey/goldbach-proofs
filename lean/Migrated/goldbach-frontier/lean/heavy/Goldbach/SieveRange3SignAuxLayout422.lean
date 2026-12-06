import Goldbach.SieveRange3SignAuxTableData

namespace Goldbach.SieveRange3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout422 : layoutRange 422 64 = true := by
  decide +kernel

end Goldbach.SieveRange3Sign
