import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_191_1 : addGapBin18.loopR g_190 191 (1 + gpref_191_0.length) gseg_191_1 gr_191_0 = gr_191_1 := by decide +kernel
theorem gnonempty_191 : g_190.1.isEmpty = false := by decide
theorem gactive_191 : (1962 / 191 == 0 || ((bins18For 1 191).smallPrimes.isEmpty && bleInt (bins18For 1 191).restMassHi 0)) = false := by decide
theorem gsurv_191 : bleInt (bins18For 1 191).survLo18 0 = false := by decide
theorem gcoeffs_191 : (binElemCoeffs18 (bins18For 1 191) (1962 / 191)).tail = gpref_191_1 := by decide +kernel
theorem gfin_191 : (gr_191_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 191).survLo18, gr_191_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 191).survLo18) = g_191 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
