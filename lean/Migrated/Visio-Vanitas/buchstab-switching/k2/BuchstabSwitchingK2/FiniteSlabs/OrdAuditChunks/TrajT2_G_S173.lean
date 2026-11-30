import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_60_1 : addGapBin18.loopR g_59 60 (1 + gpref_60_0.length) gseg_60_1 gr_60_0 = gr_60_1 := by decide +kernel
theorem gnonempty_60 : g_59.1.isEmpty = false := by decide
theorem gactive_60 : (961 / 60 == 0 || ((bins18For 2 60).smallPrimes.isEmpty && bleInt (bins18For 2 60).restMassHi 0)) = false := by decide
theorem gsurv_60 : bleInt (bins18For 2 60).survLo18 0 = false := by decide
theorem gcoeffs_60 : (binElemCoeffs18 (bins18For 2 60) (961 / 60)).tail = gpref_60_1 := by decide +kernel
theorem gfin_60 : (gr_60_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 60).survLo18, gr_60_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 60).survLo18) = g_60 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
