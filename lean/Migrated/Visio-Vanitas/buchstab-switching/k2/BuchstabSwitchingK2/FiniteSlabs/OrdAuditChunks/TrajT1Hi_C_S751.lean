import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D124
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D125

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_77_3 : addCountBin18.loopR c_76 77 (1 + cpref_77_2.length) cseg_77_3 cr_77_2 = c_77 := by decide +kernel
theorem cnonempty_77 : c_76.1.isEmpty = false := by decide
theorem crmax_77 : ((c_76.1.length - 1) / 77 == 0) = false := by decide
theorem ccoeffs_77 : binCountCoeffs18 (bins18For 1 77) ((c_76.1.length - 1) / 77) = cpref_77_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
