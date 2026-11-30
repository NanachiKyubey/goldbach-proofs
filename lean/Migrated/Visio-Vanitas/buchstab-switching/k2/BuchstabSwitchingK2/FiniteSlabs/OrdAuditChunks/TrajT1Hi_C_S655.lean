import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D108
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D109

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_55_4 : addCountBin18.loopR c_54 55 (1 + cpref_55_3.length) cseg_55_4 cr_55_3 = c_55 := by decide +kernel
theorem cnonempty_55 : c_54.1.isEmpty = false := by decide
theorem crmax_55 : ((c_54.1.length - 1) / 55 == 0) = false := by decide
theorem ccoeffs_55 : binCountCoeffs18 (bins18For 1 55) ((c_54.1.length - 1) / 55) = cpref_55_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
