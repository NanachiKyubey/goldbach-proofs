import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D97

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_77_4 : addGapBin18.loopR g_76 77 (1 + gpref_77_3.length) gseg_77_4 gr_77_3 = gr_77_4 := by decide +kernel
theorem gnonempty_77 : g_76.1.isEmpty = false := by decide
theorem gactive_77 : (1962 / 77 == 0 || ((bins18For 1 77).smallPrimes.isEmpty && bleInt (bins18For 1 77).restMassHi 0)) = false := by decide
theorem gsurv_77 : bleInt (bins18For 1 77).survLo18 0 = false := by decide
theorem gcoeffs_77 : (binElemCoeffs18 (bins18For 1 77) (1962 / 77)).tail = gpref_77_4 := by decide +kernel
theorem gfin_77 : (gr_77_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 77).survLo18, gr_77_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 77).survLo18) = g_77 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
