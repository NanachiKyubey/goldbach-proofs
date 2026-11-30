import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D109
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D110

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_104_3 : addGapBin18.loopR g_103 104 (1 + gpref_104_2.length) gseg_104_3 gr_104_2 = gr_104_3 := by decide +kernel
theorem gnonempty_104 : g_103.1.isEmpty = false := by decide
theorem gactive_104 : (1962 / 104 == 0 || ((bins18For 1 104).smallPrimes.isEmpty && bleInt (bins18For 1 104).restMassHi 0)) = false := by decide
theorem gsurv_104 : bleInt (bins18For 1 104).survLo18 0 = false := by decide
theorem gcoeffs_104 : (binElemCoeffs18 (bins18For 1 104) (1962 / 104)).tail = gpref_104_3 := by decide +kernel
theorem gfin_104 : (gr_104_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 104).survLo18, gr_104_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 104).survLo18) = g_104 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
