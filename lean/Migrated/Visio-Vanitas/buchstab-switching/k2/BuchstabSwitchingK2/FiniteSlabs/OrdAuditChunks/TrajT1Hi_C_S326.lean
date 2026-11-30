import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D51
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D54

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_18_16 : addCountBin18.loopR c_17 18 (1 + cpref_18_15.length) cseg_18_16 cr_18_15 = c_18 := by decide +kernel
theorem cnonempty_18 : c_17.1.isEmpty = false := by decide
theorem crmax_18 : ((c_17.1.length - 1) / 18 == 0) = false := by decide
theorem ccoeffs_18 : binCountCoeffs18 (bins18For 1 18) ((c_17.1.length - 1) / 18) = cpref_18_16 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
