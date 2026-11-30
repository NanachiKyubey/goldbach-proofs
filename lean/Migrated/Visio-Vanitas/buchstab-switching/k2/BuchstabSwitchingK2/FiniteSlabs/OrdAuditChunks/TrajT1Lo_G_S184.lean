import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_42_1 : addGapBin18.loopR g_41 42 (1 + gpref_42_0.length) gseg_42_1 gr_42_0 = gr_42_1 := by decide +kernel
theorem gnonempty_42 : g_41.1.isEmpty = false := by decide
theorem gactive_42 : (919 / 42 == 0 || ((bins18For 1 42).smallPrimes.isEmpty && bleInt (bins18For 1 42).restMassHi 0)) = false := by decide
theorem gsurv_42 : bleInt (bins18For 1 42).survLo18 0 = false := by decide
theorem gcoeffs_42 : (binElemCoeffs18 (bins18For 1 42) (919 / 42)).tail = gpref_42_1 := by decide +kernel
theorem gfin_42 : (gr_42_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 42).survLo18, gr_42_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 42).survLo18) = g_42 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
