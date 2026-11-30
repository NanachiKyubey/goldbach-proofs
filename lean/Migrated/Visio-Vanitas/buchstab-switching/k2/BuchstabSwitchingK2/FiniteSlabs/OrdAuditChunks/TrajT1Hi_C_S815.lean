import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D135
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_97_2 : addCountBin18.loopR c_96 97 (1 + cpref_97_1.length) cseg_97_2 cr_97_1 = c_97 := by decide +kernel
theorem cnonempty_97 : c_96.1.isEmpty = false := by decide
theorem crmax_97 : ((c_96.1.length - 1) / 97 == 0) = false := by decide
theorem ccoeffs_97 : binCountCoeffs18 (bins18For 1 97) ((c_96.1.length - 1) / 97) = cpref_97_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
