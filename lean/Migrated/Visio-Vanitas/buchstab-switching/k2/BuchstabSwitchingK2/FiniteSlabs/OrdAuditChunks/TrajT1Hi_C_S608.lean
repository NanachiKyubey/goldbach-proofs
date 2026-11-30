import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D100
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D101

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_47_5 : addCountBin18.loopR c_46 47 (1 + cpref_47_4.length) cseg_47_5 cr_47_4 = c_47 := by decide +kernel
theorem cnonempty_47 : c_46.1.isEmpty = false := by decide
theorem crmax_47 : ((c_46.1.length - 1) / 47 == 0) = false := by decide
theorem ccoeffs_47 : binCountCoeffs18 (bins18For 1 47) ((c_46.1.length - 1) / 47) = cpref_47_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
