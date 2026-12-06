import Goldbach.SieveRange3SignAuxPackedData

namespace Goldbach.SieveRange3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign5At1056 : signRange 5 1056 544 = true := by
  decide +kernel

end Goldbach.SieveRange3Sign
