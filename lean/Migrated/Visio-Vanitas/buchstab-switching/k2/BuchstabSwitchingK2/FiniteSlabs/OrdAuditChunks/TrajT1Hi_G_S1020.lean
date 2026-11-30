import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D89
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D90

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_64_5 : addGapBin18.loopR g_63 64 (1 + gpref_64_4.length) gseg_64_5 gr_64_4 = gr_64_5 := by decide +kernel
theorem gnonempty_64 : g_63.1.isEmpty = false := by decide
theorem gactive_64 : (1962 / 64 == 0 || ((bins18For 1 64).smallPrimes.isEmpty && bleInt (bins18For 1 64).restMassHi 0)) = false := by decide
theorem gsurv_64 : bleInt (bins18For 1 64).survLo18 0 = false := by decide
theorem gcoeffs_64 : (binElemCoeffs18 (bins18For 1 64) (1962 / 64)).tail = gpref_64_5 := by decide +kernel
theorem gfin_64 : (gr_64_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 64).survLo18, gr_64_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 64).survLo18) = g_64 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
