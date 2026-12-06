import Goldbach.SieveRange3SignAuxPackedData

namespace Goldbach.SieveRange3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2800 : signRange 4 2800 593 = true := by
  decide +kernel

end Goldbach.SieveRange3Sign
