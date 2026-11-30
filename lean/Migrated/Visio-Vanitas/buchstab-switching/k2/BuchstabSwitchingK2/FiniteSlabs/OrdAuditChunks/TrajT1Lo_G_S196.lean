import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_48_1 : addGapBin18.loopR g_47 48 (1 + gpref_48_0.length) gseg_48_1 gr_48_0 = gr_48_1 := by decide +kernel
theorem gnonempty_48 : g_47.1.isEmpty = false := by decide
theorem gactive_48 : (919 / 48 == 0 || ((bins18For 1 48).smallPrimes.isEmpty && bleInt (bins18For 1 48).restMassHi 0)) = false := by decide
theorem gsurv_48 : bleInt (bins18For 1 48).survLo18 0 = false := by decide
theorem gcoeffs_48 : (binElemCoeffs18 (bins18For 1 48) (919 / 48)).tail = gpref_48_1 := by decide +kernel
theorem gfin_48 : (gr_48_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 48).survLo18, gr_48_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 48).survLo18) = g_48 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
