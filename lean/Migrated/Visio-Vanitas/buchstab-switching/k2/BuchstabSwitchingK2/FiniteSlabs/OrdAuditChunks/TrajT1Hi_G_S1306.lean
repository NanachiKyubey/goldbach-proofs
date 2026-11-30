import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D119
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D120

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_134_2 : addGapBin18.loopR g_133 134 (1 + gpref_134_1.length) gseg_134_2 gr_134_1 = gr_134_2 := by decide +kernel
theorem gnonempty_134 : g_133.1.isEmpty = false := by decide
theorem gactive_134 : (1962 / 134 == 0 || ((bins18For 1 134).smallPrimes.isEmpty && bleInt (bins18For 1 134).restMassHi 0)) = false := by decide
theorem gsurv_134 : bleInt (bins18For 1 134).survLo18 0 = false := by decide
theorem gcoeffs_134 : (binElemCoeffs18 (bins18For 1 134) (1962 / 134)).tail = gpref_134_2 := by decide +kernel
theorem gfin_134 : (gr_134_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 134).survLo18, gr_134_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 134).survLo18) = g_134 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
