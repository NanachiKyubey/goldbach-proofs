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

theorem grstep_47_1 : addGapBin18.loopR g_46 47 (1 + gpref_47_0.length) gseg_47_1 gr_47_0 = gr_47_1 := by decide +kernel
theorem gnonempty_47 : g_46.1.isEmpty = false := by decide
theorem gactive_47 : (919 / 47 == 0 || ((bins18For 1 47).smallPrimes.isEmpty && bleInt (bins18For 1 47).restMassHi 0)) = false := by decide
theorem gsurv_47 : bleInt (bins18For 1 47).survLo18 0 = false := by decide
theorem gcoeffs_47 : (binElemCoeffs18 (bins18For 1 47) (919 / 47)).tail = gpref_47_1 := by decide +kernel
theorem gfin_47 : (gr_47_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 47).survLo18, gr_47_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 47).survLo18) = g_47 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
