import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D106
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D107

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_97_3 : addGapBin18.loopR g_96 97 (1 + gpref_97_2.length) gseg_97_3 gr_97_2 = gr_97_3 := by decide +kernel
theorem gnonempty_97 : g_96.1.isEmpty = false := by decide
theorem gactive_97 : (1962 / 97 == 0 || ((bins18For 1 97).smallPrimes.isEmpty && bleInt (bins18For 1 97).restMassHi 0)) = false := by decide
theorem gsurv_97 : bleInt (bins18For 1 97).survLo18 0 = false := by decide
theorem gcoeffs_97 : (binElemCoeffs18 (bins18For 1 97) (1962 / 97)).tail = gpref_97_3 := by decide +kernel
theorem gfin_97 : (gr_97_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 97).survLo18, gr_97_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 97).survLo18) = g_97 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
