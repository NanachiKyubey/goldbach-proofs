import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D121

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_139_2 : addGapBin18.loopR g_138 139 (1 + gpref_139_1.length) gseg_139_2 gr_139_1 = gr_139_2 := by decide +kernel
theorem gnonempty_139 : g_138.1.isEmpty = false := by decide
theorem gactive_139 : (1962 / 139 == 0 || ((bins18For 1 139).smallPrimes.isEmpty && bleInt (bins18For 1 139).restMassHi 0)) = false := by decide
theorem gsurv_139 : bleInt (bins18For 1 139).survLo18 0 = false := by decide
theorem gcoeffs_139 : (binElemCoeffs18 (bins18For 1 139) (1962 / 139)).tail = gpref_139_2 := by decide +kernel
theorem gfin_139 : (gr_139_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 139).survLo18, gr_139_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 139).survLo18) = g_139 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
