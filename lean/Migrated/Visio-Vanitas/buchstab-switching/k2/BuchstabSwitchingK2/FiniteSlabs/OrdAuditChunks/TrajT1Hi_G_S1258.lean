import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D114

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_118_2 : addGapBin18.loopR g_117 118 (1 + gpref_118_1.length) gseg_118_2 gr_118_1 = gr_118_2 := by decide +kernel
theorem gnonempty_118 : g_117.1.isEmpty = false := by decide
theorem gactive_118 : (1962 / 118 == 0 || ((bins18For 1 118).smallPrimes.isEmpty && bleInt (bins18For 1 118).restMassHi 0)) = false := by decide
theorem gsurv_118 : bleInt (bins18For 1 118).survLo18 0 = false := by decide
theorem gcoeffs_118 : (binElemCoeffs18 (bins18For 1 118) (1962 / 118)).tail = gpref_118_2 := by decide +kernel
theorem gfin_118 : (gr_118_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 118).survLo18, gr_118_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 118).survLo18) = g_118 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
