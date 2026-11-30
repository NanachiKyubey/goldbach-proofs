import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D85

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_57_6 : addGapBin18.loopR g_56 57 (1 + gpref_57_5.length) gseg_57_6 gr_57_5 = gr_57_6 := by decide +kernel
theorem gnonempty_57 : g_56.1.isEmpty = false := by decide
theorem gactive_57 : (1962 / 57 == 0 || ((bins18For 1 57).smallPrimes.isEmpty && bleInt (bins18For 1 57).restMassHi 0)) = false := by decide
theorem gsurv_57 : bleInt (bins18For 1 57).survLo18 0 = false := by decide
theorem gcoeffs_57 : (binElemCoeffs18 (bins18For 1 57) (1962 / 57)).tail = gpref_57_6 := by decide +kernel
theorem gfin_57 : (gr_57_6.1.map fun v => ceilDiv (v * S28) (bins18For 1 57).survLo18, gr_57_6.2.map fun v => ceilDiv (v * S28) (bins18For 1 57).survLo18) = g_57 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
