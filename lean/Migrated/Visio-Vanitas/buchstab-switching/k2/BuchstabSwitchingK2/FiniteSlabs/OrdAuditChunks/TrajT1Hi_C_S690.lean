import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D114
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D115

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_62_4 : addCountBin18.loopR c_61 62 (1 + cpref_62_3.length) cseg_62_4 cr_62_3 = c_62 := by decide +kernel
theorem cnonempty_62 : c_61.1.isEmpty = false := by decide
theorem crmax_62 : ((c_61.1.length - 1) / 62 == 0) = false := by decide
theorem ccoeffs_62 : binCountCoeffs18 (bins18For 1 62) ((c_61.1.length - 1) / 62) = cpref_62_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
