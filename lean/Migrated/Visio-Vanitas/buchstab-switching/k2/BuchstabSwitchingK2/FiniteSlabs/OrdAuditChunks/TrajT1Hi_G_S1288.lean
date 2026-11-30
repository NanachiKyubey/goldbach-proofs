import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D117
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D118

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_128_2 : addGapBin18.loopR g_127 128 (1 + gpref_128_1.length) gseg_128_2 gr_128_1 = gr_128_2 := by decide +kernel
theorem gnonempty_128 : g_127.1.isEmpty = false := by decide
theorem gactive_128 : (1962 / 128 == 0 || ((bins18For 1 128).smallPrimes.isEmpty && bleInt (bins18For 1 128).restMassHi 0)) = false := by decide
theorem gsurv_128 : bleInt (bins18For 1 128).survLo18 0 = false := by decide
theorem gcoeffs_128 : (binElemCoeffs18 (bins18For 1 128) (1962 / 128)).tail = gpref_128_2 := by decide +kernel
theorem gfin_128 : (gr_128_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 128).survLo18, gr_128_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 128).survLo18) = g_128 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
