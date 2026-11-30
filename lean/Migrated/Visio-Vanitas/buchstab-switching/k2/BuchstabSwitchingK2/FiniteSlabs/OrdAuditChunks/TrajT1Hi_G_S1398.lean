import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_173_1 : addGapBin18.loopR g_172 173 (1 + gpref_173_0.length) gseg_173_1 gr_173_0 = gr_173_1 := by decide +kernel
theorem gnonempty_173 : g_172.1.isEmpty = false := by decide
theorem gactive_173 : (1962 / 173 == 0 || ((bins18For 1 173).smallPrimes.isEmpty && bleInt (bins18For 1 173).restMassHi 0)) = false := by decide
theorem gsurv_173 : bleInt (bins18For 1 173).survLo18 0 = false := by decide
theorem gcoeffs_173 : (binElemCoeffs18 (bins18For 1 173) (1962 / 173)).tail = gpref_173_1 := by decide +kernel
theorem gfin_173 : (gr_173_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 173).survLo18, gr_173_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 173).survLo18) = g_173 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
