import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D151
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D152

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_136_1 : addCountBin18.loopR c_135 136 (1 + cpref_136_0.length) cseg_136_1 cr_136_0 = c_136 := by decide +kernel
theorem cnonempty_136 : c_135.1.isEmpty = false := by decide
theorem crmax_136 : ((c_135.1.length - 1) / 136 == 0) = false := by decide
theorem ccoeffs_136 : binCountCoeffs18 (bins18For 1 136) ((c_135.1.length - 1) / 136) = cpref_136_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
