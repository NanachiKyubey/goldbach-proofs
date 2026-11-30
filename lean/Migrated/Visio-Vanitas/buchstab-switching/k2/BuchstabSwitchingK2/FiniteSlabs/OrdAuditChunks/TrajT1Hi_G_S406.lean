import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D32
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D35
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D34

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_15_29 : addGapBin18.loopR g_14 15 (1 + gpref_15_28.length) gseg_15_29 gr_15_28 = gr_15_29 := by decide +kernel
theorem gnonempty_15 : g_14.1.isEmpty = false := by decide
theorem gactive_15 : (1962 / 15 == 0 || ((bins18For 1 15).smallPrimes.isEmpty && bleInt (bins18For 1 15).restMassHi 0)) = false := by decide
theorem gsurv_15 : bleInt (bins18For 1 15).survLo18 0 = false := by decide
theorem gcoeffs_15 : (binElemCoeffs18 (bins18For 1 15) (1962 / 15)).tail = gpref_15_29 := by decide +kernel
theorem gfin_15 : (gr_15_29.1.map fun v => ceilDiv (v * S28) (bins18For 1 15).survLo18, gr_15_29.2.map fun v => ceilDiv (v * S28) (bins18For 1 15).survLo18) = g_15 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
