import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_45_1 : addCountBin18.loopR c_44 45 (1 + cpref_45_0.length) cseg_45_1 cr_45_0 = c_45 := by decide +kernel
theorem cnonempty_45 : c_44.1.isEmpty = false := by decide
theorem crmax_45 : ((c_44.1.length - 1) / 45 == 0) = false := by decide
theorem ccoeffs_45 : binCountCoeffs18 (bins18For 2 45) ((c_44.1.length - 1) / 45) = cpref_45_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
