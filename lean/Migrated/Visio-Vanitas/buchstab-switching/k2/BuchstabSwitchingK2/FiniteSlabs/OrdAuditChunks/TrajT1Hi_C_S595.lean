import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D98
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D99

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_45_6 : addCountBin18.loopR c_44 45 (1 + cpref_45_5.length) cseg_45_6 cr_45_5 = c_45 := by decide +kernel
theorem cnonempty_45 : c_44.1.isEmpty = false := by decide
theorem crmax_45 : ((c_44.1.length - 1) / 45 == 0) = false := by decide
theorem ccoeffs_45 : binCountCoeffs18 (bins18For 1 45) ((c_44.1.length - 1) / 45) = cpref_45_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
