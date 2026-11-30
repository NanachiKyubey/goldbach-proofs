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

theorem crstep_152_1 : addCountBin18.loopR c_151 152 (1 + cpref_152_0.length) cseg_152_1 cr_152_0 = c_152 := by decide +kernel
theorem cnonempty_152 : c_151.1.isEmpty = false := by decide
theorem crmax_152 : ((c_151.1.length - 1) / 152 == 0) = false := by decide
theorem ccoeffs_152 : binCountCoeffs18 (bins18For 1 152) ((c_151.1.length - 1) / 152) = cpref_152_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
