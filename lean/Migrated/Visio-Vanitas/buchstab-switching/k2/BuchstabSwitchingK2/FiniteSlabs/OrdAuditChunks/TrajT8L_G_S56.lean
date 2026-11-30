import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_D4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem grstep_68_1 : addGapBin18.loopR g_67 68 (1 + gpref_68_0.length) gseg_68_1 gr_68_0 = gr_68_1 := by decide +kernel
theorem gnonempty_68 : g_67.1.isEmpty = false := by decide
theorem gactive_68 : (982 / 68 == 0 || ((bins18For 8 68).smallPrimes.isEmpty && bleInt (bins18For 8 68).restMassHi 0)) = false := by decide
theorem gsurv_68 : bleInt (bins18For 8 68).survLo18 0 = false := by decide
theorem gcoeffs_68 : (binElemCoeffs18 (bins18For 8 68) (982 / 68)).tail = gpref_68_1 := by decide +kernel
theorem gfin_68 : (gr_68_1.1.map fun v => ceilDiv (v * S28) (bins18For 8 68).survLo18, gr_68_1.2.map fun v => ceilDiv (v * S28) (bins18For 8 68).survLo18) = g_68 := by decide +kernel

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
