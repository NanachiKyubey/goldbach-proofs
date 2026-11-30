import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D125
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D126

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_78_3 : addCountBin18.loopR c_77 78 (1 + cpref_78_2.length) cseg_78_3 cr_78_2 = c_78 := by decide +kernel
theorem cnonempty_78 : c_77.1.isEmpty = false := by decide
theorem crmax_78 : ((c_77.1.length - 1) / 78 == 0) = false := by decide
theorem ccoeffs_78 : binCountCoeffs18 (bins18For 1 78) ((c_77.1.length - 1) / 78) = cpref_78_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
