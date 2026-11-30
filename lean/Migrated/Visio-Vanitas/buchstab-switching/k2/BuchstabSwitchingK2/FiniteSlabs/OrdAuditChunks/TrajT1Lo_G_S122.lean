import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_21_3 : addGapBin18.loopR g_20 21 (1 + gpref_21_2.length) gseg_21_3 gr_21_2 = gr_21_3 := by decide +kernel
theorem gnonempty_21 : g_20.1.isEmpty = false := by decide
theorem gactive_21 : (919 / 21 == 0 || ((bins18For 1 21).smallPrimes.isEmpty && bleInt (bins18For 1 21).restMassHi 0)) = false := by decide
theorem gsurv_21 : bleInt (bins18For 1 21).survLo18 0 = false := by decide
theorem gcoeffs_21 : (binElemCoeffs18 (bins18For 1 21) (919 / 21)).tail = gpref_21_3 := by decide +kernel
theorem gfin_21 : (gr_21_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 21).survLo18, gr_21_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 21).survLo18) = g_21 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
