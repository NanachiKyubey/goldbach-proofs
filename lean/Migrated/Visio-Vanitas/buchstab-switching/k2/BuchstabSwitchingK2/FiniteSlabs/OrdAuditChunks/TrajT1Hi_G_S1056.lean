import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D93

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_70_5 : addGapBin18.loopR g_69 70 (1 + gpref_70_4.length) gseg_70_5 gr_70_4 = gr_70_5 := by decide +kernel
theorem gnonempty_70 : g_69.1.isEmpty = false := by decide
theorem gactive_70 : (1962 / 70 == 0 || ((bins18For 1 70).smallPrimes.isEmpty && bleInt (bins18For 1 70).restMassHi 0)) = false := by decide
theorem gsurv_70 : bleInt (bins18For 1 70).survLo18 0 = false := by decide
theorem gcoeffs_70 : (binElemCoeffs18 (bins18For 1 70) (1962 / 70)).tail = gpref_70_5 := by decide +kernel
theorem gfin_70 : (gr_70_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 70).survLo18, gr_70_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 70).survLo18) = g_70 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
