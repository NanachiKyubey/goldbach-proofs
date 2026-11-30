import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D136
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_99_2 : addCountBin18.loopR c_98 99 (1 + cpref_99_1.length) cseg_99_2 cr_99_1 = c_99 := by decide +kernel
theorem cnonempty_99 : c_98.1.isEmpty = false := by decide
theorem crmax_99 : ((c_98.1.length - 1) / 99 == 0) = false := by decide
theorem ccoeffs_99 : binCountCoeffs18 (bins18For 1 99) ((c_98.1.length - 1) / 99) = cpref_99_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
