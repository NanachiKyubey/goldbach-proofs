import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D45
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D48

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_16_18 : addCountBin18.loopR c_15 16 (1 + cpref_16_17.length) cseg_16_18 cr_16_17 = c_16 := by decide +kernel
theorem cnonempty_16 : c_15.1.isEmpty = false := by decide
theorem crmax_16 : ((c_15.1.length - 1) / 16 == 0) = false := by decide
theorem ccoeffs_16 : binCountCoeffs18 (bins18For 1 16) ((c_15.1.length - 1) / 16) = cpref_16_18 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
