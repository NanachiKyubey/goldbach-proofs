import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D104
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D105

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_92_3 : addGapBin18.loopR g_91 92 (1 + gpref_92_2.length) gseg_92_3 gr_92_2 = gr_92_3 := by decide +kernel
theorem gnonempty_92 : g_91.1.isEmpty = false := by decide
theorem gactive_92 : (1962 / 92 == 0 || ((bins18For 1 92).smallPrimes.isEmpty && bleInt (bins18For 1 92).restMassHi 0)) = false := by decide
theorem gsurv_92 : bleInt (bins18For 1 92).survLo18 0 = false := by decide
theorem gcoeffs_92 : (binElemCoeffs18 (bins18For 1 92) (1962 / 92)).tail = gpref_92_3 := by decide +kernel
theorem gfin_92 : (gr_92_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 92).survLo18, gr_92_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 92).survLo18) = g_92 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
