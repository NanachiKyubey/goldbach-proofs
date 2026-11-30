import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D117

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_127_2 : addGapBin18.loopR g_126 127 (1 + gpref_127_1.length) gseg_127_2 gr_127_1 = gr_127_2 := by decide +kernel
theorem gnonempty_127 : g_126.1.isEmpty = false := by decide
theorem gactive_127 : (1962 / 127 == 0 || ((bins18For 1 127).smallPrimes.isEmpty && bleInt (bins18For 1 127).restMassHi 0)) = false := by decide
theorem gsurv_127 : bleInt (bins18For 1 127).survLo18 0 = false := by decide
theorem gcoeffs_127 : (binElemCoeffs18 (bins18For 1 127) (1962 / 127)).tail = gpref_127_2 := by decide +kernel
theorem gfin_127 : (gr_127_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 127).survLo18, gr_127_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 127).survLo18) = g_127 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
