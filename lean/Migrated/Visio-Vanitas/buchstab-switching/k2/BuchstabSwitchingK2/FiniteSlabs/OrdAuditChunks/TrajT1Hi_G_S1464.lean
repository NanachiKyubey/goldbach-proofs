import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D138
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D139

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_206_1 : addGapBin18.loopR g_205 206 (1 + gpref_206_0.length) gseg_206_1 gr_206_0 = gr_206_1 := by decide +kernel
theorem gnonempty_206 : g_205.1.isEmpty = false := by decide
theorem gactive_206 : (1962 / 206 == 0 || ((bins18For 1 206).smallPrimes.isEmpty && bleInt (bins18For 1 206).restMassHi 0)) = false := by decide
theorem gsurv_206 : bleInt (bins18For 1 206).survLo18 0 = false := by decide
theorem gcoeffs_206 : (binElemCoeffs18 (bins18For 1 206) (1962 / 206)).tail = gpref_206_1 := by decide +kernel
theorem gfin_206 : (gr_206_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 206).survLo18, gr_206_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 206).survLo18) = g_206 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
