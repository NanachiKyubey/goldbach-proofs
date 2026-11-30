import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D105
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D106

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_52_5 : addCountBin18.loopR c_51 52 (1 + cpref_52_4.length) cseg_52_5 cr_52_4 = c_52 := by decide +kernel
theorem cnonempty_52 : c_51.1.isEmpty = false := by decide
theorem crmax_52 : ((c_51.1.length - 1) / 52 == 0) = false := by decide
theorem ccoeffs_52 : binCountCoeffs18 (bins18For 1 52) ((c_51.1.length - 1) / 52) = cpref_52_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
