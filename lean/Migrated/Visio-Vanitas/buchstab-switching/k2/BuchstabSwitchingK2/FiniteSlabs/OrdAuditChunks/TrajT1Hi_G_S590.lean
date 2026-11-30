import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D49
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D51
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D50

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_23_18 : addGapBin18.loopR g_22 23 (1 + gpref_23_17.length) gseg_23_18 gr_23_17 = gr_23_18 := by decide +kernel
theorem gnonempty_23 : g_22.1.isEmpty = false := by decide
theorem gactive_23 : (1962 / 23 == 0 || ((bins18For 1 23).smallPrimes.isEmpty && bleInt (bins18For 1 23).restMassHi 0)) = false := by decide
theorem gsurv_23 : bleInt (bins18For 1 23).survLo18 0 = false := by decide
theorem gcoeffs_23 : (binElemCoeffs18 (bins18For 1 23) (1962 / 23)).tail = gpref_23_18 := by decide +kernel
theorem gfin_23 : (gr_23_18.1.map fun v => ceilDiv (v * S28) (bins18For 1 23).survLo18, gr_23_18.2.map fun v => ceilDiv (v * S28) (bins18For 1 23).survLo18) = g_23 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
