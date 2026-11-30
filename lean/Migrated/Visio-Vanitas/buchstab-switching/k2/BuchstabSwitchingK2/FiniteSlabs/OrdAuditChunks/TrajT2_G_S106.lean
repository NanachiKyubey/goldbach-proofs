import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_31_2 : addGapBin18.loopR g_30 31 (1 + gpref_31_1.length) gseg_31_2 gr_31_1 = gr_31_2 := by decide +kernel
theorem gnonempty_31 : g_30.1.isEmpty = false := by decide
theorem gactive_31 : (961 / 31 == 0 || ((bins18For 2 31).smallPrimes.isEmpty && bleInt (bins18For 2 31).restMassHi 0)) = false := by decide
theorem gsurv_31 : bleInt (bins18For 2 31).survLo18 0 = false := by decide
theorem gcoeffs_31 : (binElemCoeffs18 (bins18For 2 31) (961 / 31)).tail = gpref_31_2 := by decide +kernel
theorem gfin_31 : (gr_31_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 31).survLo18, gr_31_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 31).survLo18) = g_31 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
