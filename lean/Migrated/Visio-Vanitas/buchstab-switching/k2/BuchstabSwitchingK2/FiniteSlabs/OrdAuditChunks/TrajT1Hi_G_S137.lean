import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_8_55 : addGapBin18.loopR g_7 8 (1 + gpref_8_54.length) gseg_8_55 gr_8_54 = gr_8_55 := by decide +kernel
theorem gnonempty_8 : g_7.1.isEmpty = false := by decide
theorem gactive_8 : (1962 / 8 == 0 || ((bins18For 1 8).smallPrimes.isEmpty && bleInt (bins18For 1 8).restMassHi 0)) = false := by decide
theorem gsurv_8 : bleInt (bins18For 1 8).survLo18 0 = false := by decide
theorem gcoeffs_8 : (binElemCoeffs18 (bins18For 1 8) (1962 / 8)).tail = gpref_8_55 := by decide +kernel
theorem gfin_8 : (gr_8_55.1.map fun v => ceilDiv (v * S28) (bins18For 1 8).survLo18, gr_8_55.2.map fun v => ceilDiv (v * S28) (bins18For 1 8).survLo18) = g_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
