import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D123

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_145_2 : addGapBin18.loopR g_144 145 (1 + gpref_145_1.length) gseg_145_2 gr_145_1 = gr_145_2 := by decide +kernel
theorem gnonempty_145 : g_144.1.isEmpty = false := by decide
theorem gactive_145 : (1962 / 145 == 0 || ((bins18For 1 145).smallPrimes.isEmpty && bleInt (bins18For 1 145).restMassHi 0)) = false := by decide
theorem gsurv_145 : bleInt (bins18For 1 145).survLo18 0 = false := by decide
theorem gcoeffs_145 : (binElemCoeffs18 (bins18For 1 145) (1962 / 145)).tail = gpref_145_2 := by decide +kernel
theorem gfin_145 : (gr_145_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 145).survLo18, gr_145_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 145).survLo18) = g_145 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
