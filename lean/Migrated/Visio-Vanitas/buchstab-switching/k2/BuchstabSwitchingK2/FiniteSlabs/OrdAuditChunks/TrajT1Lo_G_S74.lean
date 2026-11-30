import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_12_7 : addGapBin18.loopR g_11 12 (1 + gpref_12_6.length) gseg_12_7 gr_12_6 = gr_12_7 := by decide +kernel
theorem gnonempty_12 : g_11.1.isEmpty = false := by decide
theorem gactive_12 : (919 / 12 == 0 || ((bins18For 1 12).smallPrimes.isEmpty && bleInt (bins18For 1 12).restMassHi 0)) = false := by decide
theorem gsurv_12 : bleInt (bins18For 1 12).survLo18 0 = false := by decide
theorem gcoeffs_12 : (binElemCoeffs18 (bins18For 1 12) (919 / 12)).tail = gpref_12_7 := by decide +kernel
theorem gfin_12 : (gr_12_7.1.map fun v => ceilDiv (v * S28) (bins18For 1 12).survLo18, gr_12_7.2.map fun v => ceilDiv (v * S28) (bins18For 1 12).survLo18) = g_12 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
