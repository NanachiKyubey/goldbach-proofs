import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D51
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D52

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_24_17 : addGapBin18.loopR g_23 24 (1 + gpref_24_16.length) gseg_24_17 gr_24_16 = gr_24_17 := by decide +kernel
theorem gnonempty_24 : g_23.1.isEmpty = false := by decide
theorem gactive_24 : (1962 / 24 == 0 || ((bins18For 1 24).smallPrimes.isEmpty && bleInt (bins18For 1 24).restMassHi 0)) = false := by decide
theorem gsurv_24 : bleInt (bins18For 1 24).survLo18 0 = false := by decide
theorem gcoeffs_24 : (binElemCoeffs18 (bins18For 1 24) (1962 / 24)).tail = gpref_24_17 := by decide +kernel
theorem gfin_24 : (gr_24_17.1.map fun v => ceilDiv (v * S28) (bins18For 1 24).survLo18, gr_24_17.2.map fun v => ceilDiv (v * S28) (bins18For 1 24).survLo18) = g_24 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
