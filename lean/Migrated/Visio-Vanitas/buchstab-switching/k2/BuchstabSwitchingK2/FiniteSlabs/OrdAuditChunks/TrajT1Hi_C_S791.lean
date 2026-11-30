import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D131
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D132

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_89_2 : addCountBin18.loopR c_88 89 (1 + cpref_89_1.length) cseg_89_2 cr_89_1 = c_89 := by decide +kernel
theorem cnonempty_89 : c_88.1.isEmpty = false := by decide
theorem crmax_89 : ((c_88.1.length - 1) / 89 == 0) = false := by decide
theorem ccoeffs_89 : binCountCoeffs18 (bins18For 1 89) ((c_88.1.length - 1) / 89) = cpref_89_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
