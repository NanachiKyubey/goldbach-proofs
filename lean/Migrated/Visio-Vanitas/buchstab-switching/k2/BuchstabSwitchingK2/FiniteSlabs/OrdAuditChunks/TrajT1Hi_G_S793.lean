import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D68
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D69

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_37_11 : addGapBin18.loopR g_36 37 (1 + gpref_37_10.length) gseg_37_11 gr_37_10 = gr_37_11 := by decide +kernel
theorem gnonempty_37 : g_36.1.isEmpty = false := by decide
theorem gactive_37 : (1962 / 37 == 0 || ((bins18For 1 37).smallPrimes.isEmpty && bleInt (bins18For 1 37).restMassHi 0)) = false := by decide
theorem gsurv_37 : bleInt (bins18For 1 37).survLo18 0 = false := by decide
theorem gcoeffs_37 : (binElemCoeffs18 (bins18For 1 37) (1962 / 37)).tail = gpref_37_11 := by decide +kernel
theorem gfin_37 : (gr_37_11.1.map fun v => ceilDiv (v * S28) (bins18For 1 37).survLo18, gr_37_11.2.map fun v => ceilDiv (v * S28) (bins18For 1 37).survLo18) = g_37 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
