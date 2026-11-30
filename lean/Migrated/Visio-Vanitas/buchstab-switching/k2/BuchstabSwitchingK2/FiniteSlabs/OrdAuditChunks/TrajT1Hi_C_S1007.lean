import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D167
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D168

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_184_1 : addCountBin18.loopR c_183 184 (1 + cpref_184_0.length) cseg_184_1 cr_184_0 = c_184 := by decide +kernel
theorem cnonempty_184 : c_183.1.isEmpty = false := by decide
theorem crmax_184 : ((c_183.1.length - 1) / 184 == 0) = false := by decide
theorem ccoeffs_184 : binCountCoeffs18 (bins18For 1 184) ((c_183.1.length - 1) / 184) = cpref_184_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
