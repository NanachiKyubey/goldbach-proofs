import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_18_5 : addGapBin18.loopR g_17 18 (1 + gpref_18_4.length) gseg_18_5 gr_18_4 = gr_18_5 := by decide +kernel
theorem gnonempty_18 : g_17.1.isEmpty = false := by decide
theorem gactive_18 : (961 / 18 == 0 || ((bins18For 2 18).smallPrimes.isEmpty && bleInt (bins18For 2 18).restMassHi 0)) = false := by decide
theorem gsurv_18 : bleInt (bins18For 2 18).survLo18 0 = false := by decide
theorem gcoeffs_18 : (binElemCoeffs18 (bins18For 2 18) (961 / 18)).tail = gpref_18_5 := by decide +kernel
theorem gfin_18 : (gr_18_5.1.map fun v => ceilDiv (v * S28) (bins18For 2 18).survLo18, gr_18_5.2.map fun v => ceilDiv (v * S28) (bins18For 2 18).survLo18) = g_18 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
