import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D110

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_105_2 : addGapBin18.loopR g_104 105 (1 + gpref_105_1.length) gseg_105_2 gr_105_1 = gr_105_2 := by decide +kernel
theorem gnonempty_105 : g_104.1.isEmpty = false := by decide
theorem gactive_105 : (1962 / 105 == 0 || ((bins18For 1 105).smallPrimes.isEmpty && bleInt (bins18For 1 105).restMassHi 0)) = false := by decide
theorem gsurv_105 : bleInt (bins18For 1 105).survLo18 0 = false := by decide
theorem gcoeffs_105 : (binElemCoeffs18 (bins18For 1 105) (1962 / 105)).tail = gpref_105_2 := by decide +kernel
theorem gfin_105 : (gr_105_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 105).survLo18, gr_105_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 105).survLo18) = g_105 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
