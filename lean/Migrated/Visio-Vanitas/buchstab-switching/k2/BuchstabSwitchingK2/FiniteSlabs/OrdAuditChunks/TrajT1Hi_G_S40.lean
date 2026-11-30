import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_6_22 : addGapBin18.loopR g_5 6 (1 + gpref_6_21.length) gseg_6_22 gr_6_21 = gr_6_22 := by decide +kernel
theorem gnonempty_6 : g_5.1.isEmpty = false := by decide
theorem gactive_6 : (1962 / 6 == 0 || ((bins18For 1 6).smallPrimes.isEmpty && bleInt (bins18For 1 6).restMassHi 0)) = false := by decide
theorem gsurv_6 : bleInt (bins18For 1 6).survLo18 0 = false := by decide
theorem gcoeffs_6 : (binElemCoeffs18 (bins18For 1 6) (1962 / 6)).tail = gpref_6_22 := by decide +kernel
theorem gfin_6 : (gr_6_22.1.map fun v => ceilDiv (v * S28) (bins18For 1 6).survLo18, gr_6_22.2.map fun v => ceilDiv (v * S28) (bins18For 1 6).survLo18) = g_6 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
