import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D83

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_54_7 : addGapBin18.loopR g_53 54 (1 + gpref_54_6.length) gseg_54_7 gr_54_6 = gr_54_7 := by decide +kernel
theorem gnonempty_54 : g_53.1.isEmpty = false := by decide
theorem gactive_54 : (1962 / 54 == 0 || ((bins18For 1 54).smallPrimes.isEmpty && bleInt (bins18For 1 54).restMassHi 0)) = false := by decide
theorem gsurv_54 : bleInt (bins18For 1 54).survLo18 0 = false := by decide
theorem gcoeffs_54 : (binElemCoeffs18 (bins18For 1 54) (1962 / 54)).tail = gpref_54_7 := by decide +kernel
theorem gfin_54 : (gr_54_7.1.map fun v => ceilDiv (v * S28) (bins18For 1 54).survLo18, gr_54_7.2.map fun v => ceilDiv (v * S28) (bins18For 1 54).survLo18) = g_54 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
