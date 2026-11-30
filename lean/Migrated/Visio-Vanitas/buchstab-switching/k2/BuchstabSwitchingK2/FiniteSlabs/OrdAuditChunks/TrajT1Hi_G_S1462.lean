import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D138

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_205_1 : addGapBin18.loopR g_204 205 (1 + gpref_205_0.length) gseg_205_1 gr_205_0 = gr_205_1 := by decide +kernel
theorem gnonempty_205 : g_204.1.isEmpty = false := by decide
theorem gactive_205 : (1962 / 205 == 0 || ((bins18For 1 205).smallPrimes.isEmpty && bleInt (bins18For 1 205).restMassHi 0)) = false := by decide
theorem gsurv_205 : bleInt (bins18For 1 205).survLo18 0 = false := by decide
theorem gcoeffs_205 : (binElemCoeffs18 (bins18For 1 205) (1962 / 205)).tail = gpref_205_1 := by decide +kernel
theorem gfin_205 : (gr_205_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 205).survLo18, gr_205_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 205).survLo18) = g_205 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
