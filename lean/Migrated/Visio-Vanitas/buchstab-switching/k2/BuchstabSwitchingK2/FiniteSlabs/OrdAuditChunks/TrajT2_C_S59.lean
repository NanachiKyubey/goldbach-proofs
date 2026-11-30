import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_24_1 : addCountBin18.loopR c_23 24 (1 + cpref_24_0.length) cseg_24_1 cr_24_0 = cr_24_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
