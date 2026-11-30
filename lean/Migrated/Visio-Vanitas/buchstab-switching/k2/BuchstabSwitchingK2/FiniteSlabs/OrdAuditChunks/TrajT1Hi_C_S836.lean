import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D139

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_104_2 : addCountBin18.loopR c_103 104 (1 + cpref_104_1.length) cseg_104_2 cr_104_1 = c_104 := by decide +kernel
theorem cnonempty_104 : c_103.1.isEmpty = false := by decide
theorem crmax_104 : ((c_103.1.length - 1) / 104 == 0) = false := by decide
theorem ccoeffs_104 : binCountCoeffs18 (bins18For 1 104) ((c_103.1.length - 1) / 104) = cpref_104_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
