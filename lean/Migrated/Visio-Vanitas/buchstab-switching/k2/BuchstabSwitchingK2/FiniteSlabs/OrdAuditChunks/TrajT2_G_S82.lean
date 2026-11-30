import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_24_3 : addGapBin18.loopR g_23 24 (1 + gpref_24_2.length) gseg_24_3 gr_24_2 = gr_24_3 := by decide +kernel
theorem gnonempty_24 : g_23.1.isEmpty = false := by decide
theorem gactive_24 : (961 / 24 == 0 || ((bins18For 2 24).smallPrimes.isEmpty && bleInt (bins18For 2 24).restMassHi 0)) = false := by decide
theorem gsurv_24 : bleInt (bins18For 2 24).survLo18 0 = false := by decide
theorem gcoeffs_24 : (binElemCoeffs18 (bins18For 2 24) (961 / 24)).tail = gpref_24_3 := by decide +kernel
theorem gfin_24 : (gr_24_3.1.map fun v => ceilDiv (v * S28) (bins18For 2 24).survLo18, gr_24_3.2.map fun v => ceilDiv (v * S28) (bins18For 2 24).survLo18) = g_24 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
