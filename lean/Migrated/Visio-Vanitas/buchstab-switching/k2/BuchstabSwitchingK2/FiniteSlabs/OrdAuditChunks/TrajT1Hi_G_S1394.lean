import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_171_1 : addGapBin18.loopR g_170 171 (1 + gpref_171_0.length) gseg_171_1 gr_171_0 = gr_171_1 := by decide +kernel
theorem gnonempty_171 : g_170.1.isEmpty = false := by decide
theorem gactive_171 : (1962 / 171 == 0 || ((bins18For 1 171).smallPrimes.isEmpty && bleInt (bins18For 1 171).restMassHi 0)) = false := by decide
theorem gsurv_171 : bleInt (bins18For 1 171).survLo18 0 = false := by decide
theorem gcoeffs_171 : (binElemCoeffs18 (bins18For 1 171) (1962 / 171)).tail = gpref_171_1 := by decide +kernel
theorem gfin_171 : (gr_171_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 171).survLo18, gr_171_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 171).survLo18) = g_171 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
