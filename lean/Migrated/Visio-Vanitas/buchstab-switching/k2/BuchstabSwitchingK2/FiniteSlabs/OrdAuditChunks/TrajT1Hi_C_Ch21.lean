import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S1140
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S1141
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S1142
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S1143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem c_343_eq : runCountDp18 (bins18For 1) 343 1962 = c_343 := runCountDp18_step (by decide) c_341_eq cstep_343
theorem c_344_eq : runCountDp18 (bins18For 1) 344 1962 = c_344 := runCountDp18_step (by decide) c_343_eq cstep_344
theorem c_346_eq : runCountDp18 (bins18For 1) 346 1962 = c_346 := runCountDp18_step (by decide) c_344_eq cstep_346
theorem c_348_eq : runCountDp18 (bins18For 1) 348 1962 = c_348 := runCountDp18_step (by decide) c_346_eq cstep_348

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
