import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D116
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D117

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_125_2 : addGapBin18.loopR g_124 125 (1 + gpref_125_1.length) gseg_125_2 gr_125_1 = gr_125_2 := by decide +kernel
theorem gnonempty_125 : g_124.1.isEmpty = false := by decide
theorem gactive_125 : (1962 / 125 == 0 || ((bins18For 1 125).smallPrimes.isEmpty && bleInt (bins18For 1 125).restMassHi 0)) = false := by decide
theorem gsurv_125 : bleInt (bins18For 1 125).survLo18 0 = false := by decide
theorem gcoeffs_125 : (binElemCoeffs18 (bins18For 1 125) (1962 / 125)).tail = gpref_125_2 := by decide +kernel
theorem gfin_125 : (gr_125_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 125).survLo18, gr_125_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 125).survLo18) = g_125 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
