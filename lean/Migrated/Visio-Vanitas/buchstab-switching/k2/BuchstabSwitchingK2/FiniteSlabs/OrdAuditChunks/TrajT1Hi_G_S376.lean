import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D29
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D32

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_14_31 : addGapBin18.loopR g_13 14 (1 + gpref_14_30.length) gseg_14_31 gr_14_30 = gr_14_31 := by decide +kernel
theorem gnonempty_14 : g_13.1.isEmpty = false := by decide
theorem gactive_14 : (1962 / 14 == 0 || ((bins18For 1 14).smallPrimes.isEmpty && bleInt (bins18For 1 14).restMassHi 0)) = false := by decide
theorem gsurv_14 : bleInt (bins18For 1 14).survLo18 0 = false := by decide
theorem gcoeffs_14 : (binElemCoeffs18 (bins18For 1 14) (1962 / 14)).tail = gpref_14_31 := by decide +kernel
theorem gfin_14 : (gr_14_31.1.map fun v => ceilDiv (v * S28) (bins18For 1 14).survLo18, gr_14_31.2.map fun v => ceilDiv (v * S28) (bins18For 1 14).survLo18) = g_14 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
