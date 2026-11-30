import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D101
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D102

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_86_4 : addGapBin18.loopR g_85 86 (1 + gpref_86_3.length) gseg_86_4 gr_86_3 = gr_86_4 := by decide +kernel
theorem gnonempty_86 : g_85.1.isEmpty = false := by decide
theorem gactive_86 : (1962 / 86 == 0 || ((bins18For 1 86).smallPrimes.isEmpty && bleInt (bins18For 1 86).restMassHi 0)) = false := by decide
theorem gsurv_86 : bleInt (bins18For 1 86).survLo18 0 = false := by decide
theorem gcoeffs_86 : (binElemCoeffs18 (bins18For 1 86) (1962 / 86)).tail = gpref_86_4 := by decide +kernel
theorem gfin_86 : (gr_86_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 86).survLo18, gr_86_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 86).survLo18) = g_86 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
