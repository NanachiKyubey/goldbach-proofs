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

theorem grstep_144_2 : addGapBin18.loopR g_143 144 (1 + gpref_144_1.length) gseg_144_2 gr_144_1 = gr_144_2 := by decide +kernel
theorem gnonempty_144 : g_143.1.isEmpty = false := by decide
theorem gactive_144 : (1962 / 144 == 0 || ((bins18For 1 144).smallPrimes.isEmpty && bleInt (bins18For 1 144).restMassHi 0)) = false := by decide
theorem gsurv_144 : bleInt (bins18For 1 144).survLo18 0 = false := by decide
theorem gcoeffs_144 : (binElemCoeffs18 (bins18For 1 144) (1962 / 144)).tail = gpref_144_2 := by decide +kernel
theorem gfin_144 : (gr_144_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 144).survLo18, gr_144_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 144).survLo18) = g_144 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
