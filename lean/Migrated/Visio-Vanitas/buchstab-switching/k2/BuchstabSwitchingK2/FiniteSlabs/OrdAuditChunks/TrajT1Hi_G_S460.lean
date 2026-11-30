import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D37
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D39

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_17_25 : addGapBin18.loopR g_16 17 (1 + gpref_17_24.length) gseg_17_25 gr_17_24 = gr_17_25 := by decide +kernel
theorem gnonempty_17 : g_16.1.isEmpty = false := by decide
theorem gactive_17 : (1962 / 17 == 0 || ((bins18For 1 17).smallPrimes.isEmpty && bleInt (bins18For 1 17).restMassHi 0)) = false := by decide
theorem gsurv_17 : bleInt (bins18For 1 17).survLo18 0 = false := by decide
theorem gcoeffs_17 : (binElemCoeffs18 (bins18For 1 17) (1962 / 17)).tail = gpref_17_25 := by decide +kernel
theorem gfin_17 : (gr_17_25.1.map fun v => ceilDiv (v * S28) (bins18For 1 17).survLo18, gr_17_25.2.map fun v => ceilDiv (v * S28) (bins18For 1 17).survLo18) = g_17 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
