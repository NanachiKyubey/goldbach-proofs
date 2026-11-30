import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D139
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D140

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_210_1 : addGapBin18.loopR g_209 210 (1 + gpref_210_0.length) gseg_210_1 gr_210_0 = gr_210_1 := by decide +kernel
theorem gnonempty_210 : g_209.1.isEmpty = false := by decide
theorem gactive_210 : (1962 / 210 == 0 || ((bins18For 1 210).smallPrimes.isEmpty && bleInt (bins18For 1 210).restMassHi 0)) = false := by decide
theorem gsurv_210 : bleInt (bins18For 1 210).survLo18 0 = false := by decide
theorem gcoeffs_210 : (binElemCoeffs18 (bins18For 1 210) (1962 / 210)).tail = gpref_210_1 := by decide +kernel
theorem gfin_210 : (gr_210_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 210).survLo18, gr_210_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 210).survLo18) = g_210 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
