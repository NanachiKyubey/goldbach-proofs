import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_G_D9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem grstep_38_2 : addGapBin18.loopR g_37 38 (1 + gpref_38_1.length) gseg_38_2 gr_38_1 = gr_38_2 := by decide +kernel
theorem gnonempty_38 : g_37.1.isEmpty = false := by decide
theorem gactive_38 : (961 / 38 == 0 || ((bins18For 2 38).smallPrimes.isEmpty && bleInt (bins18For 2 38).restMassHi 0)) = false := by decide
theorem gsurv_38 : bleInt (bins18For 2 38).survLo18 0 = false := by decide
theorem gcoeffs_38 : (binElemCoeffs18 (bins18For 2 38) (961 / 38)).tail = gpref_38_2 := by decide +kernel
theorem gfin_38 : (gr_38_2.1.map fun v => ceilDiv (v * S28) (bins18For 2 38).survLo18, gr_38_2.2.map fun v => ceilDiv (v * S28) (bins18For 2 38).survLo18) = g_38 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
