import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_20_2 : addCountBin18.loopR c_19 20 (1 + cpref_20_1.length) cseg_20_2 cr_20_1 = cr_20_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
