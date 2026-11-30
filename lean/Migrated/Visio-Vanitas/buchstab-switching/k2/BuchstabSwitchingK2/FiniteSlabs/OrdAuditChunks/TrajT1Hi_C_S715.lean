import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D118
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D119

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_68_3 : addCountBin18.loopR c_67 68 (1 + cpref_68_2.length) cseg_68_3 cr_68_2 = c_68 := by decide +kernel
theorem cnonempty_68 : c_67.1.isEmpty = false := by decide
theorem crmax_68 : ((c_67.1.length - 1) / 68 == 0) = false := by decide
theorem ccoeffs_68 : binCountCoeffs18 (bins18For 1 68) ((c_67.1.length - 1) / 68) = cpref_68_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
