import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D70
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D72

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_26_9 : addCountBin18.loopR c_25 26 (1 + cpref_26_8.length) cseg_26_9 cr_26_8 = cr_26_9 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
