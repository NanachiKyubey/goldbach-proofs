import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D39
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D41

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_18_24 : addGapBin18.loopR g_17 18 (1 + gpref_18_23.length) gseg_18_24 gr_18_23 = gr_18_24 := by decide +kernel
theorem gnonempty_18 : g_17.1.isEmpty = false := by decide
theorem gactive_18 : (1962 / 18 == 0 || ((bins18For 1 18).smallPrimes.isEmpty && bleInt (bins18For 1 18).restMassHi 0)) = false := by decide
theorem gsurv_18 : bleInt (bins18For 1 18).survLo18 0 = false := by decide
theorem gcoeffs_18 : (binElemCoeffs18 (bins18For 1 18) (1962 / 18)).tail = gpref_18_24 := by decide +kernel
theorem gfin_18 : (gr_18_24.1.map fun v => ceilDiv (v * S28) (bins18For 1 18).survLo18, gr_18_24.2.map fun v => ceilDiv (v * S28) (bins18For 1 18).survLo18) = g_18 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
