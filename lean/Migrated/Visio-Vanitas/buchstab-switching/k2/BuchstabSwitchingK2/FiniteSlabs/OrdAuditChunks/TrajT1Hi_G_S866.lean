import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D74
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D75

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_44_9 : addGapBin18.loopR g_43 44 (1 + gpref_44_8.length) gseg_44_9 gr_44_8 = gr_44_9 := by decide +kernel
theorem gnonempty_44 : g_43.1.isEmpty = false := by decide
theorem gactive_44 : (1962 / 44 == 0 || ((bins18For 1 44).smallPrimes.isEmpty && bleInt (bins18For 1 44).restMassHi 0)) = false := by decide
theorem gsurv_44 : bleInt (bins18For 1 44).survLo18 0 = false := by decide
theorem gcoeffs_44 : (binElemCoeffs18 (bins18For 1 44) (1962 / 44)).tail = gpref_44_9 := by decide +kernel
theorem gfin_44 : (gr_44_9.1.map fun v => ceilDiv (v * S28) (bins18For 1 44).survLo18, gr_44_9.2.map fun v => ceilDiv (v * S28) (bins18For 1 44).survLo18) = g_44 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
