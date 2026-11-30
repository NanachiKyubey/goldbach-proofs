import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D97
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D98

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_78_4 : addGapBin18.loopR g_77 78 (1 + gpref_78_3.length) gseg_78_4 gr_78_3 = gr_78_4 := by decide +kernel
theorem gnonempty_78 : g_77.1.isEmpty = false := by decide
theorem gactive_78 : (1962 / 78 == 0 || ((bins18For 1 78).smallPrimes.isEmpty && bleInt (bins18For 1 78).restMassHi 0)) = false := by decide
theorem gsurv_78 : bleInt (bins18For 1 78).survLo18 0 = false := by decide
theorem gcoeffs_78 : (binElemCoeffs18 (bins18For 1 78) (1962 / 78)).tail = gpref_78_4 := by decide +kernel
theorem gfin_78 : (gr_78_4.1.map fun v => ceilDiv (v * S28) (bins18For 1 78).survLo18, gr_78_4.2.map fun v => ceilDiv (v * S28) (bins18For 1 78).survLo18) = g_78 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
