import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_96_2 : addCountBin18.loopR c_95 96 (1 + cpref_96_1.length) cseg_96_2 cr_96_1 = c_96 := by decide +kernel
theorem cnonempty_96 : c_95.1.isEmpty = false := by decide
theorem crmax_96 : ((c_95.1.length - 1) / 96 == 0) = false := by decide
theorem ccoeffs_96 : binCountCoeffs18 (bins18For 1 96) ((c_95.1.length - 1) / 96) = cpref_96_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
