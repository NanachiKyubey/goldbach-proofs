import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D35
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D37

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_16_27 : addGapBin18.loopR g_15 16 (1 + gpref_16_26.length) gseg_16_27 gr_16_26 = gr_16_27 := by decide +kernel
theorem gnonempty_16 : g_15.1.isEmpty = false := by decide
theorem gactive_16 : (1962 / 16 == 0 || ((bins18For 1 16).smallPrimes.isEmpty && bleInt (bins18For 1 16).restMassHi 0)) = false := by decide
theorem gsurv_16 : bleInt (bins18For 1 16).survLo18 0 = false := by decide
theorem gcoeffs_16 : (binElemCoeffs18 (bins18For 1 16) (1962 / 16)).tail = gpref_16_27 := by decide +kernel
theorem gfin_16 : (gr_16_27.1.map fun v => ceilDiv (v * S28) (bins18For 1 16).survLo18, gr_16_27.2.map fun v => ceilDiv (v * S28) (bins18For 1 16).survLo18) = g_16 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
