import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D102

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_87_4 : addGapBin18.loopR g_86 87 (1 + gpref_87_3.length) gseg_87_4 gr_87_3 = gr_87_4 := by decide +kernel
theorem gnonempty_87 : g_86.1.isEmpty = false := by decide
theorem gactive_87 : (1962 / 87 == 0 || ((bins18For 1 87).smallPrimes.isEmpty && bleInt (bins18For 1 87).restMassHi 0)) = false := by decide
theorem gsurv_87 : bleInt (bins18For 1 87).survLo18 0 = false := by decide
theorem gcoeffs_87 : (binElemCoeffs18 (bins18For 1 87) (1962 / 87)).tail = gpref_87_4 := by decide +kernel
theorem gfin_87 : (gr_87_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 87).survLo18, gr_87_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 87).survLo18) = g_87 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
