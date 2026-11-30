import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D112
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D113

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_60_4 : addCountBin18.loopR c_59 60 (1 + cpref_60_3.length) cseg_60_4 cr_60_3 = c_60 := by decide +kernel
theorem cnonempty_60 : c_59.1.isEmpty = false := by decide
theorem crmax_60 : ((c_59.1.length - 1) / 60 == 0) = false := by decide
theorem ccoeffs_60 : binCountCoeffs18 (bins18For 1 60) ((c_59.1.length - 1) / 60) = cpref_60_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
