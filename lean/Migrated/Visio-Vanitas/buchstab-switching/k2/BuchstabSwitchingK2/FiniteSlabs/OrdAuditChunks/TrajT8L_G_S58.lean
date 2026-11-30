import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_69_1 : addGapBin18.loopR g_68 69 (1 + gpref_69_0.length) gseg_69_1 gr_69_0 = gr_69_1 := by decide +kernel
theorem gnonempty_69 : g_68.1.isEmpty = false := by decide
theorem gactive_69 : (982 / 69 == 0 || ((bins18For 8 69).smallPrimes.isEmpty && bleInt (bins18For 8 69).restMassHi 0)) = false := by decide
theorem gsurv_69 : bleInt (bins18For 8 69).survLo18 0 = false := by decide
theorem gcoeffs_69 : (binElemCoeffs18 (bins18For 8 69) (982 / 69)).tail = gpref_69_1 := by decide +kernel
theorem gfin_69 : (gr_69_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 69).survLo18, gr_69_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 69).survLo18) = g_69 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
