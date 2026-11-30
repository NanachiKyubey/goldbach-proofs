import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D156
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D157

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_151_1 : addCountBin18.loopR c_150 151 (1 + cpref_151_0.length) cseg_151_1 cr_151_0 = c_151 := by decide +kernel
theorem cnonempty_151 : c_150.1.isEmpty = false := by decide
theorem crmax_151 : ((c_150.1.length - 1) / 151 == 0) = false := by decide
theorem ccoeffs_151 : binCountCoeffs18 (bins18For 1 151) ((c_150.1.length - 1) / 151) = cpref_151_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
