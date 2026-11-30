import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D135
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D136

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_194_1 : addGapBin18.loopR g_193 194 (1 + gpref_194_0.length) gseg_194_1 gr_194_0 = gr_194_1 := by decide +kernel
theorem gnonempty_194 : g_193.1.isEmpty = false := by decide
theorem gactive_194 : (1962 / 194 == 0 || ((bins18For 1 194).smallPrimes.isEmpty && bleInt (bins18For 1 194).restMassHi 0)) = false := by decide
theorem gsurv_194 : bleInt (bins18For 1 194).survLo18 0 = false := by decide
theorem gcoeffs_194 : (binElemCoeffs18 (bins18For 1 194) (1962 / 194)).tail = gpref_194_1 := by decide +kernel
theorem gfin_194 : (gr_194_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 194).survLo18, gr_194_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 194).survLo18) = g_194 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
