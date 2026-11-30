import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D115

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_120_2 : addGapBin18.loopR g_119 120 (1 + gpref_120_1.length) gseg_120_2 gr_120_1 = gr_120_2 := by decide +kernel
theorem gnonempty_120 : g_119.1.isEmpty = false := by decide
theorem gactive_120 : (1962 / 120 == 0 || ((bins18For 1 120).smallPrimes.isEmpty && bleInt (bins18For 1 120).restMassHi 0)) = false := by decide
theorem gsurv_120 : bleInt (bins18For 1 120).survLo18 0 = false := by decide
theorem gcoeffs_120 : (binElemCoeffs18 (bins18For 1 120) (1962 / 120)).tail = gpref_120_2 := by decide +kernel
theorem gfin_120 : (gr_120_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 120).survLo18, gr_120_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 120).survLo18) = g_120 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
