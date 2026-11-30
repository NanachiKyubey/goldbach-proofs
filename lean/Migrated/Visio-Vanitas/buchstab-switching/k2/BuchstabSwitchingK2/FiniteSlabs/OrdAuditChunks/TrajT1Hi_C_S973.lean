import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D162

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_167_1 : addCountBin18.loopR c_166 167 (1 + cpref_167_0.length) cseg_167_1 cr_167_0 = c_167 := by decide +kernel
theorem cnonempty_167 : c_166.1.isEmpty = false := by decide
theorem crmax_167 : ((c_166.1.length - 1) / 167 == 0) = false := by decide
theorem ccoeffs_167 : binCountCoeffs18 (bins18For 1 167) ((c_166.1.length - 1) / 167) = cpref_167_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
