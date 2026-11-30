import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_16_5 : addGapBin18.loopR g_15 16 (1 + gpref_16_4.length) gseg_16_5 gr_16_4 = gr_16_5 := by decide +kernel
theorem gnonempty_16 : g_15.1.isEmpty = false := by decide
theorem gactive_16 : (919 / 16 == 0 || ((bins18For 1 16).smallPrimes.isEmpty && bleInt (bins18For 1 16).restMassHi 0)) = false := by decide
theorem gsurv_16 : bleInt (bins18For 1 16).survLo18 0 = false := by decide
theorem gcoeffs_16 : (binElemCoeffs18 (bins18For 1 16) (919 / 16)).tail = gpref_16_5 := by decide +kernel
theorem gfin_16 : (gr_16_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 16).survLo18, gr_16_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 16).survLo18) = g_16 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
