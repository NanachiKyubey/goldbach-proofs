import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D133
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D134

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_186_1 : addGapBin18.loopR g_185 186 (1 + gpref_186_0.length) gseg_186_1 gr_186_0 = gr_186_1 := by decide +kernel
theorem gnonempty_186 : g_185.1.isEmpty = false := by decide
theorem gactive_186 : (1962 / 186 == 0 || ((bins18For 1 186).smallPrimes.isEmpty && bleInt (bins18For 1 186).restMassHi 0)) = false := by decide
theorem gsurv_186 : bleInt (bins18For 1 186).survLo18 0 = false := by decide
theorem gcoeffs_186 : (binElemCoeffs18 (bins18For 1 186) (1962 / 186)).tail = gpref_186_1 := by decide +kernel
theorem gfin_186 : (gr_186_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 186).survLo18, gr_186_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 186).survLo18) = g_186 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
