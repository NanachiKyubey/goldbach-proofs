import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem grstep_35_1 : addGapBin18.loopR g_34 35 (1 + gpref_35_0.length) gseg_35_1 gr_35_0 = gr_35_1 := by decide +kernel
theorem gnonempty_35 : g_34.1.isEmpty = false := by decide
theorem gactive_35 : (745 / 35 == 0 || ((bins18For 4 35).smallPrimes.isEmpty && bleInt (bins18For 4 35).restMassHi 0)) = false := by decide
theorem gsurv_35 : bleInt (bins18For 4 35).survLo18 0 = false := by decide
theorem gcoeffs_35 : (binElemCoeffs18 (bins18For 4 35) (745 / 35)).tail = gpref_35_1 := by decide +kernel
theorem gfin_35 : (gr_35_1.1.map fun v => ceilDiv (v * S28) (bins18For 4 35).survLo18, gr_35_1.2.map fun v => ceilDiv (v * S28) (bins18For 4 35).survLo18) = g_35 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
