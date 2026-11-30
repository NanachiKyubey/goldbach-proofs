import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D98
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D99

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_80_4 : addGapBin18.loopR g_79 80 (1 + gpref_80_3.length) gseg_80_4 gr_80_3 = gr_80_4 := by decide +kernel
theorem gnonempty_80 : g_79.1.isEmpty = false := by decide
theorem gactive_80 : (1962 / 80 == 0 || ((bins18For 1 80).smallPrimes.isEmpty && bleInt (bins18For 1 80).restMassHi 0)) = false := by decide
theorem gsurv_80 : bleInt (bins18For 1 80).survLo18 0 = false := by decide
theorem gcoeffs_80 : (binElemCoeffs18 (bins18For 1 80) (1962 / 80)).tail = gpref_80_4 := by decide +kernel
theorem gfin_80 : (gr_80_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 80).survLo18, gr_80_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 80).survLo18) = g_80 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
