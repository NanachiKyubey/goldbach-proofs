import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D42
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D45

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_15_19 : addCountBin18.loopR c_14 15 (1 + cpref_15_18.length) cseg_15_19 cr_15_18 = c_15 := by decide +kernel
theorem cnonempty_15 : c_14.1.isEmpty = false := by decide
theorem crmax_15 : ((c_14.1.length - 1) / 15 == 0) = false := by decide
theorem ccoeffs_15 : binCountCoeffs18 (bins18For 1 15) ((c_14.1.length - 1) / 15) = cpref_15_19 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
