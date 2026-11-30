import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D41
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D43

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_19_22 : addGapBin18.loopR g_18 19 (1 + gpref_19_21.length) gseg_19_22 gr_19_21 = gr_19_22 := by decide +kernel
theorem gnonempty_19 : g_18.1.isEmpty = false := by decide
theorem gactive_19 : (1962 / 19 == 0 || ((bins18For 1 19).smallPrimes.isEmpty && bleInt (bins18For 1 19).restMassHi 0)) = false := by decide
theorem gsurv_19 : bleInt (bins18For 1 19).survLo18 0 = false := by decide
theorem gcoeffs_19 : (binElemCoeffs18 (bins18For 1 19) (1962 / 19)).tail = gpref_19_22 := by decide +kernel
theorem gfin_19 : (gr_19_22.1.map fun v => ceilDiv (v * S28) (bins18For 1 19).survLo18, gr_19_22.2.map fun v => ceilDiv (v * S28) (bins18For 1 19).survLo18) = g_19 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
