import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D92
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D93

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_69_5 : addGapBin18.loopR g_68 69 (1 + gpref_69_4.length) gseg_69_5 gr_69_4 = gr_69_5 := by decide +kernel
theorem gnonempty_69 : g_68.1.isEmpty = false := by decide
theorem gactive_69 : (1962 / 69 == 0 || ((bins18For 1 69).smallPrimes.isEmpty && bleInt (bins18For 1 69).restMassHi 0)) = false := by decide
theorem gsurv_69 : bleInt (bins18For 1 69).survLo18 0 = false := by decide
theorem gcoeffs_69 : (binElemCoeffs18 (bins18For 1 69) (1962 / 69)).tail = gpref_69_5 := by decide +kernel
theorem gfin_69 : (gr_69_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 69).survLo18, gr_69_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 69).survLo18) = g_69 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
