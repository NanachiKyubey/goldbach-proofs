import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_17_3 : addCountBin18.loopR c_16 17 (1 + cpref_17_2.length) cseg_17_3 cr_17_2 = c_17 := by decide +kernel
theorem cnonempty_17 : c_16.1.isEmpty = false := by decide
theorem crmax_17 : ((c_16.1.length - 1) / 17 == 0) = false := by decide
theorem ccoeffs_17 : binCountCoeffs18 (bins18For 2 17) ((c_16.1.length - 1) / 17) = cpref_17_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
