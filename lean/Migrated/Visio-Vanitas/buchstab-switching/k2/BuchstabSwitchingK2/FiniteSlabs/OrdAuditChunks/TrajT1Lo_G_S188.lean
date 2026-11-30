import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_44_1 : addGapBin18.loopR g_43 44 (1 + gpref_44_0.length) gseg_44_1 gr_44_0 = gr_44_1 := by decide +kernel
theorem gnonempty_44 : g_43.1.isEmpty = false := by decide
theorem gactive_44 : (919 / 44 == 0 || ((bins18For 1 44).smallPrimes.isEmpty && bleInt (bins18For 1 44).restMassHi 0)) = false := by decide
theorem gsurv_44 : bleInt (bins18For 1 44).survLo18 0 = false := by decide
theorem gcoeffs_44 : (binElemCoeffs18 (bins18For 1 44) (919 / 44)).tail = gpref_44_1 := by decide +kernel
theorem gfin_44 : (gr_44_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 44).survLo18, gr_44_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 44).survLo18) = g_44 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
