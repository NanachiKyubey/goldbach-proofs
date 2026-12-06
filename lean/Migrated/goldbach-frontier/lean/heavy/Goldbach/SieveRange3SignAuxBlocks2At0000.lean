import Goldbach.SieveRange3SignAuxPackedData

namespace Goldbach.SieveRange3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign2At0000 : signRange 2 0 86 = true := by
  decide +kernel

end Goldbach.SieveRange3Sign
