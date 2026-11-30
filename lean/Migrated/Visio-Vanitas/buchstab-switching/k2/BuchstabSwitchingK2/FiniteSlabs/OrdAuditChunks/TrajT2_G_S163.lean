import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_55_1 : addGapBin18.loopR g_54 55 (1 + gpref_55_0.length) gseg_55_1 gr_55_0 = gr_55_1 := by decide +kernel
theorem gnonempty_55 : g_54.1.isEmpty = false := by decide
theorem gactive_55 : (961 / 55 == 0 || ((bins18For 2 55).smallPrimes.isEmpty && bleInt (bins18For 2 55).restMassHi 0)) = false := by decide
theorem gsurv_55 : bleInt (bins18For 2 55).survLo18 0 = false := by decide
theorem gcoeffs_55 : (binElemCoeffs18 (bins18For 2 55) (961 / 55)).tail = gpref_55_1 := by decide +kernel
theorem gfin_55 : (gr_55_1.1.map fun v => ceilDiv (v * S28) (bins18For 2 55).survLo18, gr_55_1.2.map fun v => ceilDiv (v * S28) (bins18For 2 55).survLo18) = g_55 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
