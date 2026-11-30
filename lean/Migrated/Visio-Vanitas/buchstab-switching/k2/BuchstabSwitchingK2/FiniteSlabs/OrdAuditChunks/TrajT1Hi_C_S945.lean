import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D157

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_153_1 : addCountBin18.loopR c_152 153 (1 + cpref_153_0.length) cseg_153_1 cr_153_0 = c_153 := by decide +kernel
theorem cnonempty_153 : c_152.1.isEmpty = false := by decide
theorem crmax_153 : ((c_152.1.length - 1) / 153 == 0) = false := by decide
theorem ccoeffs_153 : binCountCoeffs18 (bins18For 1 153) ((c_152.1.length - 1) / 153) = cpref_153_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
