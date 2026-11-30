import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D118

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_130_2 : addGapBin18.loopR g_129 130 (1 + gpref_130_1.length) gseg_130_2 gr_130_1 = gr_130_2 := by decide +kernel
theorem gnonempty_130 : g_129.1.isEmpty = false := by decide
theorem gactive_130 : (1962 / 130 == 0 || ((bins18For 1 130).smallPrimes.isEmpty && bleInt (bins18For 1 130).restMassHi 0)) = false := by decide
theorem gsurv_130 : bleInt (bins18For 1 130).survLo18 0 = false := by decide
theorem gcoeffs_130 : (binElemCoeffs18 (bins18For 1 130) (1962 / 130)).tail = gpref_130_2 := by decide +kernel
theorem gfin_130 : (gr_130_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 130).survLo18, gr_130_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 130).survLo18) = g_130 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
