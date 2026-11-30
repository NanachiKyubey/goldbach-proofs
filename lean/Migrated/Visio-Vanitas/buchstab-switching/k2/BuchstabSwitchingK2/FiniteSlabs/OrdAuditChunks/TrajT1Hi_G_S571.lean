import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D47
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D49

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_22_19 : addGapBin18.loopR g_21 22 (1 + gpref_22_18.length) gseg_22_19 gr_22_18 = gr_22_19 := by decide +kernel
theorem gnonempty_22 : g_21.1.isEmpty = false := by decide
theorem gactive_22 : (1962 / 22 == 0 || ((bins18For 1 22).smallPrimes.isEmpty && bleInt (bins18For 1 22).restMassHi 0)) = false := by decide
theorem gsurv_22 : bleInt (bins18For 1 22).survLo18 0 = false := by decide
theorem gcoeffs_22 : (binElemCoeffs18 (bins18For 1 22) (1962 / 22)).tail = gpref_22_19 := by decide +kernel
theorem gfin_22 : (gr_22_19.1.map fun v => ceilDiv (v * S28) (bins18For 1 22).survLo18, gr_22_19.2.map fun v => ceilDiv (v * S28) (bins18For 1 22).survLo18) = g_22 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
