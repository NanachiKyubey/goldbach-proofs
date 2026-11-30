import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D99
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D100

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_46_6 : addCountBin18.loopR c_45 46 (1 + cpref_46_5.length) cseg_46_6 cr_46_5 = c_46 := by decide +kernel
theorem cnonempty_46 : c_45.1.isEmpty = false := by decide
theorem crmax_46 : ((c_45.1.length - 1) / 46 == 0) = false := by decide
theorem ccoeffs_46 : binCountCoeffs18 (bins18For 1 46) ((c_45.1.length - 1) / 46) = cpref_46_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
