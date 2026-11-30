import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_27_2 : addGapBin18.loopR g_26 27 (1 + gpref_27_1.length) gseg_27_2 gr_27_1 = gr_27_2 := by decide +kernel
theorem gnonempty_27 : g_26.1.isEmpty = false := by decide
theorem gactive_27 : (919 / 27 == 0 || ((bins18For 1 27).smallPrimes.isEmpty && bleInt (bins18For 1 27).restMassHi 0)) = false := by decide
theorem gsurv_27 : bleInt (bins18For 1 27).survLo18 0 = false := by decide
theorem gcoeffs_27 : (binElemCoeffs18 (bins18For 1 27) (919 / 27)).tail = gpref_27_2 := by decide +kernel
theorem gfin_27 : (gr_27_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 27).survLo18, gr_27_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 27).survLo18) = g_27 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
