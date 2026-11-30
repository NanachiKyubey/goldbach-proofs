import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D87
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D88

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_61_6 : addGapBin18.loopR g_60 61 (1 + gpref_61_5.length) gseg_61_6 gr_61_5 = gr_61_6 := by decide +kernel
theorem gnonempty_61 : g_60.1.isEmpty = false := by decide
theorem gactive_61 : (1962 / 61 == 0 || ((bins18For 1 61).smallPrimes.isEmpty && bleInt (bins18For 1 61).restMassHi 0)) = false := by decide
theorem gsurv_61 : bleInt (bins18For 1 61).survLo18 0 = false := by decide
theorem gcoeffs_61 : (binElemCoeffs18 (bins18For 1 61) (1962 / 61)).tail = gpref_61_6 := by decide +kernel
theorem gfin_61 : (gr_61_6.1.map fun v => ceilDiv (v * S28) (bins18For 1 61).survLo18, gr_61_6.2.map fun v => ceilDiv (v * S28) (bins18For 1 61).survLo18) = g_61 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
