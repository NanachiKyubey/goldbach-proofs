import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D130
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_174_1 : addGapBin18.loopR g_173 174 (1 + gpref_174_0.length) gseg_174_1 gr_174_0 = gr_174_1 := by decide +kernel
theorem gnonempty_174 : g_173.1.isEmpty = false := by decide
theorem gactive_174 : (1962 / 174 == 0 || ((bins18For 1 174).smallPrimes.isEmpty && bleInt (bins18For 1 174).restMassHi 0)) = false := by decide
theorem gsurv_174 : bleInt (bins18For 1 174).survLo18 0 = false := by decide
theorem gcoeffs_174 : (binElemCoeffs18 (bins18For 1 174) (1962 / 174)).tail = gpref_174_1 := by decide +kernel
theorem gfin_174 : (gr_174_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 174).survLo18, gr_174_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 174).survLo18) = g_174 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
