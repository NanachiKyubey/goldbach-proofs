import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D79
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D80

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_49_8 : addGapBin18.loopR g_48 49 (1 + gpref_49_7.length) gseg_49_8 gr_49_7 = gr_49_8 := by decide +kernel
theorem gnonempty_49 : g_48.1.isEmpty = false := by decide
theorem gactive_49 : (1962 / 49 == 0 || ((bins18For 1 49).smallPrimes.isEmpty && bleInt (bins18For 1 49).restMassHi 0)) = false := by decide
theorem gsurv_49 : bleInt (bins18For 1 49).survLo18 0 = false := by decide
theorem gcoeffs_49 : (binElemCoeffs18 (bins18For 1 49) (1962 / 49)).tail = gpref_49_8 := by decide +kernel
theorem gfin_49 : (gr_49_8.1.map fun v => ceilDiv (v * S28) (bins18For 1 49).survLo18, gr_49_8.2.map fun v => ceilDiv (v * S28) (bins18For 1 49).survLo18) = g_49 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
