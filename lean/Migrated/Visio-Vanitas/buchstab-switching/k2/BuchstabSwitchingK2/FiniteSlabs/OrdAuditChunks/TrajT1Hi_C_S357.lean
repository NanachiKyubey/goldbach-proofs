import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D57
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D59

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_20_14 : addCountBin18.loopR c_19 20 (1 + cpref_20_13.length) cseg_20_14 cr_20_13 = c_20 := by decide +kernel
theorem cnonempty_20 : c_19.1.isEmpty = false := by decide
theorem crmax_20 : ((c_19.1.length - 1) / 20 == 0) = false := by decide
theorem ccoeffs_20 : binCountCoeffs18 (bins18For 1 20) ((c_19.1.length - 1) / 20) = cpref_20_14 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
