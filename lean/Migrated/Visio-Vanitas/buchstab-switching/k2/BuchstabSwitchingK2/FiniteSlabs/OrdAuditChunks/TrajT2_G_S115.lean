import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_34_2 : addGapBin18.loopR g_33 34 (1 + gpref_34_1.length) gseg_34_2 gr_34_1 = gr_34_2 := by decide +kernel
theorem gnonempty_34 : g_33.1.isEmpty = false := by decide
theorem gactive_34 : (961 / 34 == 0 || ((bins18For 2 34).smallPrimes.isEmpty && bleInt (bins18For 2 34).restMassHi 0)) = false := by decide
theorem gsurv_34 : bleInt (bins18For 2 34).survLo18 0 = false := by decide
theorem gcoeffs_34 : (binElemCoeffs18 (bins18For 2 34) (961 / 34)).tail = gpref_34_2 := by decide +kernel
theorem gfin_34 : (gr_34_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 34).survLo18, gr_34_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 34).survLo18) = g_34 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
