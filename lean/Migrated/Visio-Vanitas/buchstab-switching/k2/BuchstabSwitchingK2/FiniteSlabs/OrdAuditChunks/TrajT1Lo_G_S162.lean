import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_D12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem grstep_33_2 : addGapBin18.loopR g_32 33 (1 + gpref_33_1.length) gseg_33_2 gr_33_1 = gr_33_2 := by decide +kernel
theorem gnonempty_33 : g_32.1.isEmpty = false := by decide
theorem gactive_33 : (919 / 33 == 0 || ((bins18For 1 33).smallPrimes.isEmpty && bleInt (bins18For 1 33).restMassHi 0)) = false := by decide
theorem gsurv_33 : bleInt (bins18For 1 33).survLo18 0 = false := by decide
theorem gcoeffs_33 : (binElemCoeffs18 (bins18For 1 33) (919 / 33)).tail = gpref_33_2 := by decide +kernel
theorem gfin_33 : (gr_33_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 33).survLo18, gr_33_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 33).survLo18) = g_33 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
