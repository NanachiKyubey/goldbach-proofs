import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D133
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D134

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_93_2 : addCountBin18.loopR c_92 93 (1 + cpref_93_1.length) cseg_93_2 cr_93_1 = c_93 := by decide +kernel
theorem cnonempty_93 : c_92.1.isEmpty = false := by decide
theorem crmax_93 : ((c_92.1.length - 1) / 93 == 0) = false := by decide
theorem ccoeffs_93 : binCountCoeffs18 (bins18For 1 93) ((c_92.1.length - 1) / 93) = cpref_93_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
