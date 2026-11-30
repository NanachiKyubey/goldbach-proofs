import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D122
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D123

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_143_2 : addGapBin18.loopR g_142 143 (1 + gpref_143_1.length) gseg_143_2 gr_143_1 = gr_143_2 := by decide +kernel
theorem gnonempty_143 : g_142.1.isEmpty = false := by decide
theorem gactive_143 : (1962 / 143 == 0 || ((bins18For 1 143).smallPrimes.isEmpty && bleInt (bins18For 1 143).restMassHi 0)) = false := by decide
theorem gsurv_143 : bleInt (bins18For 1 143).survLo18 0 = false := by decide
theorem gcoeffs_143 : (binElemCoeffs18 (bins18For 1 143) (1962 / 143)).tail = gpref_143_2 := by decide +kernel
theorem gfin_143 : (gr_143_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 143).survLo18, gr_143_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 143).survLo18) = g_143 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
