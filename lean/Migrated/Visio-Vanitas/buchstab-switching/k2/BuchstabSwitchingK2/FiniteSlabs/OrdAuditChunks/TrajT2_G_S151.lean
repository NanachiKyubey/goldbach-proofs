import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_49_1 : addGapBin18.loopR g_48 49 (1 + gpref_49_0.length) gseg_49_1 gr_49_0 = gr_49_1 := by decide +kernel
theorem gnonempty_49 : g_48.1.isEmpty = false := by decide
theorem gactive_49 : (961 / 49 == 0 || ((bins18For 2 49).smallPrimes.isEmpty && bleInt (bins18For 2 49).restMassHi 0)) = false := by decide
theorem gsurv_49 : bleInt (bins18For 2 49).survLo18 0 = false := by decide
theorem gcoeffs_49 : (binElemCoeffs18 (bins18For 2 49) (961 / 49)).tail = gpref_49_1 := by decide +kernel
theorem gfin_49 : (gr_49_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 49).survLo18, gr_49_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 49).survLo18) = g_49 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
