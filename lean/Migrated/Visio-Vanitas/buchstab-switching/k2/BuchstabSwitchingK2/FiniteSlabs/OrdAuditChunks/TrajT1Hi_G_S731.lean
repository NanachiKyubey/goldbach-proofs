import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D62
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D63

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_32_13 : addGapBin18.loopR g_31 32 (1 + gpref_32_12.length) gseg_32_13 gr_32_12 = gr_32_13 := by decide +kernel
theorem gnonempty_32 : g_31.1.isEmpty = false := by decide
theorem gactive_32 : (1962 / 32 == 0 || ((bins18For 1 32).smallPrimes.isEmpty && bleInt (bins18For 1 32).restMassHi 0)) = false := by decide
theorem gsurv_32 : bleInt (bins18For 1 32).survLo18 0 = false := by decide
theorem gcoeffs_32 : (binElemCoeffs18 (bins18For 1 32) (1962 / 32)).tail = gpref_32_13 := by decide +kernel
theorem gfin_32 : (gr_32_13.1.map fun v => ceilDiv (v * S28) (bins18For 1 32).survLo18, gr_32_13.2.map fun v => ceilDiv (v * S28) (bins18For 1 32).survLo18) = g_32 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
