import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_57_1 : addGapBin18.loopR g_56 57 (1 + gpref_57_0.length) gseg_57_1 gr_57_0 = gr_57_1 := by decide +kernel
theorem gnonempty_57 : g_56.1.isEmpty = false := by decide
theorem gactive_57 : (919 / 57 == 0 || ((bins18For 1 57).smallPrimes.isEmpty && bleInt (bins18For 1 57).restMassHi 0)) = false := by decide
theorem gsurv_57 : bleInt (bins18For 1 57).survLo18 0 = false := by decide
theorem gcoeffs_57 : (binElemCoeffs18 (bins18For 1 57) (919 / 57)).tail = gpref_57_1 := by decide +kernel
theorem gfin_57 : (gr_57_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 57).survLo18, gr_57_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 57).survLo18) = g_57 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
