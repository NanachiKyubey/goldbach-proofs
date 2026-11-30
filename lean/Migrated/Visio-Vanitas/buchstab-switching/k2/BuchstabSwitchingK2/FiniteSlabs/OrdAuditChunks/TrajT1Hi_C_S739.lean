import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D122
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D123

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_74_3 : addCountBin18.loopR c_73 74 (1 + cpref_74_2.length) cseg_74_3 cr_74_2 = c_74 := by decide +kernel
theorem cnonempty_74 : c_73.1.isEmpty = false := by decide
theorem crmax_74 : ((c_73.1.length - 1) / 74 == 0) = false := by decide
theorem ccoeffs_74 : binCountCoeffs18 (bins18For 1 74) ((c_73.1.length - 1) / 74) = cpref_74_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
