import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D81
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D82

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_52_7 : addGapBin18.loopR g_51 52 (1 + gpref_52_6.length) gseg_52_7 gr_52_6 = gr_52_7 := by decide +kernel
theorem gnonempty_52 : g_51.1.isEmpty = false := by decide
theorem gactive_52 : (1962 / 52 == 0 || ((bins18For 1 52).smallPrimes.isEmpty && bleInt (bins18For 1 52).restMassHi 0)) = false := by decide
theorem gsurv_52 : bleInt (bins18For 1 52).survLo18 0 = false := by decide
theorem gcoeffs_52 : (binElemCoeffs18 (bins18For 1 52) (1962 / 52)).tail = gpref_52_7 := by decide +kernel
theorem gfin_52 : (gr_52_7.1.map fun v => ceilDiv (v * S28) (bins18For 1 52).survLo18, gr_52_7.2.map fun v => ceilDiv (v * S28) (bins18For 1 52).survLo18) = g_52 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
