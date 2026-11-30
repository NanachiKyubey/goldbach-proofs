import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_17_5 : addGapBin18.loopR g_16 17 (1 + gpref_17_4.length) gseg_17_5 gr_17_4 = gr_17_5 := by decide +kernel
theorem gnonempty_17 : g_16.1.isEmpty = false := by decide
theorem gactive_17 : (961 / 17 == 0 || ((bins18For 2 17).smallPrimes.isEmpty && bleInt (bins18For 2 17).restMassHi 0)) = false := by decide
theorem gsurv_17 : bleInt (bins18For 2 17).survLo18 0 = false := by decide
theorem gcoeffs_17 : (binElemCoeffs18 (bins18For 2 17) (961 / 17)).tail = gpref_17_5 := by decide +kernel
theorem gfin_17 : (gr_17_5.1.map fun v => ceilDiv (v * S28) (bins18For 2 17).survLo18, gr_17_5.2.map fun v => ceilDiv (v * S28) (bins18For 2 17).survLo18) = g_17 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
