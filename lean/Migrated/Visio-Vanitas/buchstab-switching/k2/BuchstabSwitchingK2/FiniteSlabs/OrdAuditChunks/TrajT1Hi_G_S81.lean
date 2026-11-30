import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_7_40 : addGapBin18.loopR g_6 7 (1 + gpref_7_39.length) gseg_7_40 gr_7_39 = gr_7_40 := by decide +kernel
theorem gnonempty_7 : g_6.1.isEmpty = false := by decide
theorem gactive_7 : (1962 / 7 == 0 || ((bins18For 1 7).smallPrimes.isEmpty && bleInt (bins18For 1 7).restMassHi 0)) = false := by decide
theorem gsurv_7 : bleInt (bins18For 1 7).survLo18 0 = false := by decide
theorem gcoeffs_7 : (binElemCoeffs18 (bins18For 1 7) (1962 / 7)).tail = gpref_7_40 := by decide +kernel
theorem gfin_7 : (gr_7_40.1.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18, gr_7_40.2.map fun v => ceilDiv (v * S28) (bins18For 1 7).survLo18) = g_7 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
