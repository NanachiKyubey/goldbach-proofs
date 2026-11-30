import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D154

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_144_1 : addCountBin18.loopR c_143 144 (1 + cpref_144_0.length) cseg_144_1 cr_144_0 = c_144 := by decide +kernel
theorem cnonempty_144 : c_143.1.isEmpty = false := by decide
theorem crmax_144 : ((c_143.1.length - 1) / 144 == 0) = false := by decide
theorem ccoeffs_144 : binCountCoeffs18 (bins18For 1 144) ((c_143.1.length - 1) / 144) = cpref_144_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
