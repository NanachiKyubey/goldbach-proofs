import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D58
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D59

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_29_14 : addGapBin18.loopR g_28 29 (1 + gpref_29_13.length) gseg_29_14 gr_29_13 = gr_29_14 := by decide +kernel
theorem gnonempty_29 : g_28.1.isEmpty = false := by decide
theorem gactive_29 : (1962 / 29 == 0 || ((bins18For 1 29).smallPrimes.isEmpty && bleInt (bins18For 1 29).restMassHi 0)) = false := by decide
theorem gsurv_29 : bleInt (bins18For 1 29).survLo18 0 = false := by decide
theorem gcoeffs_29 : (binElemCoeffs18 (bins18For 1 29) (1962 / 29)).tail = gpref_29_14 := by decide +kernel
theorem gfin_29 : (gr_29_14.1.map fun v => ceilDiv (v * S28) (bins18For 1 29).survLo18, gr_29_14.2.map fun v => ceilDiv (v * S28) (bins18For 1 29).survLo18) = g_29 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
