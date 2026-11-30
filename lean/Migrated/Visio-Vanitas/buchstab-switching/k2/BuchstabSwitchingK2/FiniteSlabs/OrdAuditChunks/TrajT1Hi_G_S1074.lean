import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D95

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_73_5 : addGapBin18.loopR g_72 73 (1 + gpref_73_4.length) gseg_73_5 gr_73_4 = gr_73_5 := by decide +kernel
theorem gnonempty_73 : g_72.1.isEmpty = false := by decide
theorem gactive_73 : (1962 / 73 == 0 || ((bins18For 1 73).smallPrimes.isEmpty && bleInt (bins18For 1 73).restMassHi 0)) = false := by decide
theorem gsurv_73 : bleInt (bins18For 1 73).survLo18 0 = false := by decide
theorem gcoeffs_73 : (binElemCoeffs18 (bins18For 1 73) (1962 / 73)).tail = gpref_73_5 := by decide +kernel
theorem gfin_73 : (gr_73_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 73).survLo18, gr_73_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 73).survLo18) = g_73 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
