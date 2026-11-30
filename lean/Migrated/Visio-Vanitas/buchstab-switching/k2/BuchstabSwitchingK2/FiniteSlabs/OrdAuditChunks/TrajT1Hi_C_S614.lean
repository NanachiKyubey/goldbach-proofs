import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D101
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D102

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_48_5 : addCountBin18.loopR c_47 48 (1 + cpref_48_4.length) cseg_48_5 cr_48_4 = c_48 := by decide +kernel
theorem cnonempty_48 : c_47.1.isEmpty = false := by decide
theorem crmax_48 : ((c_47.1.length - 1) / 48 == 0) = false := by decide
theorem ccoeffs_48 : binCountCoeffs18 (bins18For 1 48) ((c_47.1.length - 1) / 48) = cpref_48_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
