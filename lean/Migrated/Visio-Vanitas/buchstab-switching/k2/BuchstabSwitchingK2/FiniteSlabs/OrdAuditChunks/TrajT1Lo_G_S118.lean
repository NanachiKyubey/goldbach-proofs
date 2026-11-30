import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_20_3 : addGapBin18.loopR g_19 20 (1 + gpref_20_2.length) gseg_20_3 gr_20_2 = gr_20_3 := by decide +kernel
theorem gnonempty_20 : g_19.1.isEmpty = false := by decide
theorem gactive_20 : (919 / 20 == 0 || ((bins18For 1 20).smallPrimes.isEmpty && bleInt (bins18For 1 20).restMassHi 0)) = false := by decide
theorem gsurv_20 : bleInt (bins18For 1 20).survLo18 0 = false := by decide
theorem gcoeffs_20 : (binElemCoeffs18 (bins18For 1 20) (919 / 20)).tail = gpref_20_3 := by decide +kernel
theorem gfin_20 : (gr_20_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 20).survLo18, gr_20_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 20).survLo18) = g_20 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
