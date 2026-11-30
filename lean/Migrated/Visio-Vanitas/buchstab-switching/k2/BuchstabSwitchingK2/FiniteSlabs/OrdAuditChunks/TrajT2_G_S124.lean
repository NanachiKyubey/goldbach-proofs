import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_37_2 : addGapBin18.loopR g_36 37 (1 + gpref_37_1.length) gseg_37_2 gr_37_1 = gr_37_2 := by decide +kernel
theorem gnonempty_37 : g_36.1.isEmpty = false := by decide
theorem gactive_37 : (961 / 37 == 0 || ((bins18For 2 37).smallPrimes.isEmpty && bleInt (bins18For 2 37).restMassHi 0)) = false := by decide
theorem gsurv_37 : bleInt (bins18For 2 37).survLo18 0 = false := by decide
theorem gcoeffs_37 : (binElemCoeffs18 (bins18For 2 37) (961 / 37)).tail = gpref_37_2 := by decide +kernel
theorem gfin_37 : (gr_37_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 37).survLo18, gr_37_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 37).survLo18) = g_37 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
