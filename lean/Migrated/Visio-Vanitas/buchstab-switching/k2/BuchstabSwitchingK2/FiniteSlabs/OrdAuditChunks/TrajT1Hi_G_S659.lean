import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D55
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D57

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_27_15 : addGapBin18.loopR g_26 27 (1 + gpref_27_14.length) gseg_27_15 gr_27_14 = gr_27_15 := by decide +kernel
theorem gnonempty_27 : g_26.1.isEmpty = false := by decide
theorem gactive_27 : (1962 / 27 == 0 || ((bins18For 1 27).smallPrimes.isEmpty && bleInt (bins18For 1 27).restMassHi 0)) = false := by decide
theorem gsurv_27 : bleInt (bins18For 1 27).survLo18 0 = false := by decide
theorem gcoeffs_27 : (binElemCoeffs18 (bins18For 1 27) (1962 / 27)).tail = gpref_27_15 := by decide +kernel
theorem gfin_27 : (gr_27_15.1.map fun v => ceilDiv (v * S28) (bins18For 1 27).survLo18, gr_27_15.2.map fun v => ceilDiv (v * S28) (bins18For 1 27).survLo18) = g_27 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
