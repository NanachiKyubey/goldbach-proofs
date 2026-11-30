import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_40_2 : addGapBin18.loopR g_39 40 (1 + gpref_40_1.length) gseg_40_2 gr_40_1 = gr_40_2 := by decide +kernel
theorem gnonempty_40 : g_39.1.isEmpty = false := by decide
theorem gactive_40 : (961 / 40 == 0 || ((bins18For 2 40).smallPrimes.isEmpty && bleInt (bins18For 2 40).restMassHi 0)) = false := by decide
theorem gsurv_40 : bleInt (bins18For 2 40).survLo18 0 = false := by decide
theorem gcoeffs_40 : (binElemCoeffs18 (bins18For 2 40) (961 / 40)).tail = gpref_40_2 := by decide +kernel
theorem gfin_40 : (gr_40_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 40).survLo18, gr_40_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 40).survLo18) = g_40 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
