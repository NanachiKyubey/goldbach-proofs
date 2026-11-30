import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_35_2 : addGapBin18.loopR g_34 35 (1 + gpref_35_1.length) gseg_35_2 gr_35_1 = gr_35_2 := by decide +kernel
theorem gnonempty_35 : g_34.1.isEmpty = false := by decide
theorem gactive_35 : (919 / 35 == 0 || ((bins18For 1 35).smallPrimes.isEmpty && bleInt (bins18For 1 35).restMassHi 0)) = false := by decide
theorem gsurv_35 : bleInt (bins18For 1 35).survLo18 0 = false := by decide
theorem gcoeffs_35 : (binElemCoeffs18 (bins18For 1 35) (919 / 35)).tail = gpref_35_2 := by decide +kernel
theorem gfin_35 : (gr_35_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 35).survLo18, gr_35_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 35).survLo18) = g_35 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
