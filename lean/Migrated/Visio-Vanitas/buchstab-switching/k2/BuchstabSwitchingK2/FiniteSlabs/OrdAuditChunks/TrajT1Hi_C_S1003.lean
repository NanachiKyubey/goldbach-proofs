import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D167

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_182_1 : addCountBin18.loopR c_181 182 (1 + cpref_182_0.length) cseg_182_1 cr_182_0 = c_182 := by decide +kernel
theorem cnonempty_182 : c_181.1.isEmpty = false := by decide
theorem crmax_182 : ((c_181.1.length - 1) / 182 == 0) = false := by decide
theorem ccoeffs_182 : binCountCoeffs18 (bins18For 1 182) ((c_181.1.length - 1) / 182) = cpref_182_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
