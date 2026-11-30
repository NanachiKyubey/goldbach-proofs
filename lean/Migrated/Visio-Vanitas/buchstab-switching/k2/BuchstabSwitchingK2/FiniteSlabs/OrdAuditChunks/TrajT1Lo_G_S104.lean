import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_17_4 : addGapBin18.loopR g_16 17 (1 + gpref_17_3.length) gseg_17_4 gr_17_3 = gr_17_4 := by decide +kernel
theorem gnonempty_17 : g_16.1.isEmpty = false := by decide
theorem gactive_17 : (919 / 17 == 0 || ((bins18For 1 17).smallPrimes.isEmpty && bleInt (bins18For 1 17).restMassHi 0)) = false := by decide
theorem gsurv_17 : bleInt (bins18For 1 17).survLo18 0 = false := by decide
theorem gcoeffs_17 : (binElemCoeffs18 (bins18For 1 17) (919 / 17)).tail = gpref_17_4 := by decide +kernel
theorem gfin_17 : (gr_17_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 17).survLo18, gr_17_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 17).survLo18) = g_17 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
