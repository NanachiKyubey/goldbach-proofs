import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D100
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D101

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_84_4 : addGapBin18.loopR g_83 84 (1 + gpref_84_3.length) gseg_84_4 gr_84_3 = gr_84_4 := by decide +kernel
theorem gnonempty_84 : g_83.1.isEmpty = false := by decide
theorem gactive_84 : (1962 / 84 == 0 || ((bins18For 1 84).smallPrimes.isEmpty && bleInt (bins18For 1 84).restMassHi 0)) = false := by decide
theorem gsurv_84 : bleInt (bins18For 1 84).survLo18 0 = false := by decide
theorem gcoeffs_84 : (binElemCoeffs18 (bins18For 1 84) (1962 / 84)).tail = gpref_84_4 := by decide +kernel
theorem gfin_84 : (gr_84_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 84).survLo18, gr_84_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 84).survLo18) = g_84 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
