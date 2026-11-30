import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_37_1 : addGapBin18.loopR g_36 37 (1 + gpref_37_0.length) gseg_37_1 gr_37_0 = gr_37_1 := by decide +kernel
theorem gnonempty_37 : g_36.1.isEmpty = false := by decide
theorem gactive_37 : (745 / 37 == 0 || ((bins18For 4 37).smallPrimes.isEmpty && bleInt (bins18For 4 37).restMassHi 0)) = false := by decide
theorem gsurv_37 : bleInt (bins18For 4 37).survLo18 0 = false := by decide
theorem gcoeffs_37 : (binElemCoeffs18 (bins18For 4 37) (745 / 37)).tail = gpref_37_1 := by decide +kernel
theorem gfin_37 : (gr_37_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 37).survLo18, gr_37_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 37).survLo18) = g_37 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
