import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_20_3 : addCountBin18.loopR c_19 20 (1 + cpref_20_2.length) cseg_20_3 cr_20_2 = c_20 := by decide +kernel
theorem cnonempty_20 : c_19.1.isEmpty = false := by decide
theorem crmax_20 : ((c_19.1.length - 1) / 20 == 0) = false := by decide
theorem ccoeffs_20 : binCountCoeffs18 (bins18For 2 20) ((c_19.1.length - 1) / 20) = cpref_20_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
