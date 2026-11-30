import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D26
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D29

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_13_33 : addGapBin18.loopR g_12 13 (1 + gpref_13_32.length) gseg_13_33 gr_13_32 = gr_13_33 := by decide +kernel
theorem gnonempty_13 : g_12.1.isEmpty = false := by decide
theorem gactive_13 : (1962 / 13 == 0 || ((bins18For 1 13).smallPrimes.isEmpty && bleInt (bins18For 1 13).restMassHi 0)) = false := by decide
theorem gsurv_13 : bleInt (bins18For 1 13).survLo18 0 = false := by decide
theorem gcoeffs_13 : (binElemCoeffs18 (bins18For 1 13) (1962 / 13)).tail = gpref_13_33 := by decide +kernel
theorem gfin_13 : (gr_13_33.1.map fun v => ceilDiv (v * S28) (bins18For 1 13).survLo18, gr_13_33.2.map fun v => ceilDiv (v * S28) (bins18For 1 13).survLo18) = g_13 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
