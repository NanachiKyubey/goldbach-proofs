import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D119
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D120

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_69_3 : addCountBin18.loopR c_68 69 (1 + cpref_69_2.length) cseg_69_3 cr_69_2 = c_69 := by decide +kernel
theorem cnonempty_69 : c_68.1.isEmpty = false := by decide
theorem crmax_69 : ((c_68.1.length - 1) / 69 == 0) = false := by decide
theorem ccoeffs_69 : binCountCoeffs18 (bins18For 1 69) ((c_68.1.length - 1) / 69) = cpref_69_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
