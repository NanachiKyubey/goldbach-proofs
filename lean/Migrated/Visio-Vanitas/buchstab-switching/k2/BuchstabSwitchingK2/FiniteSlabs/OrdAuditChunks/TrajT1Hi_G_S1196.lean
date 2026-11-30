import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D107

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_99_3 : addGapBin18.loopR g_98 99 (1 + gpref_99_2.length) gseg_99_3 gr_99_2 = gr_99_3 := by decide +kernel
theorem gnonempty_99 : g_98.1.isEmpty = false := by decide
theorem gactive_99 : (1962 / 99 == 0 || ((bins18For 1 99).smallPrimes.isEmpty && bleInt (bins18For 1 99).restMassHi 0)) = false := by decide
theorem gsurv_99 : bleInt (bins18For 1 99).survLo18 0 = false := by decide
theorem gcoeffs_99 : (binElemCoeffs18 (bins18For 1 99) (1962 / 99)).tail = gpref_99_3 := by decide +kernel
theorem gfin_99 : (gr_99_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 99).survLo18, gr_99_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 99).survLo18) = g_99 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
