import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D164
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D165

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_175_1 : addCountBin18.loopR c_174 175 (1 + cpref_175_0.length) cseg_175_1 cr_175_0 = c_175 := by decide +kernel
theorem cnonempty_175 : c_174.1.isEmpty = false := by decide
theorem crmax_175 : ((c_174.1.length - 1) / 175 == 0) = false := by decide
theorem ccoeffs_175 : binCountCoeffs18 (bins18For 1 175) ((c_174.1.length - 1) / 175) = cpref_175_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
