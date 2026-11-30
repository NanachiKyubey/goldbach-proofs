import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D92

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_68_5 : addGapBin18.loopR g_67 68 (1 + gpref_68_4.length) gseg_68_5 gr_68_4 = gr_68_5 := by decide +kernel
theorem gnonempty_68 : g_67.1.isEmpty = false := by decide
theorem gactive_68 : (1962 / 68 == 0 || ((bins18For 1 68).smallPrimes.isEmpty && bleInt (bins18For 1 68).restMassHi 0)) = false := by decide
theorem gsurv_68 : bleInt (bins18For 1 68).survLo18 0 = false := by decide
theorem gcoeffs_68 : (binElemCoeffs18 (bins18For 1 68) (1962 / 68)).tail = gpref_68_5 := by decide +kernel
theorem gfin_68 : (gr_68_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 68).survLo18, gr_68_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 68).survLo18) = g_68 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
