import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D90

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_65_5 : addGapBin18.loopR g_64 65 (1 + gpref_65_4.length) gseg_65_5 gr_65_4 = gr_65_5 := by decide +kernel
theorem gnonempty_65 : g_64.1.isEmpty = false := by decide
theorem gactive_65 : (1962 / 65 == 0 || ((bins18For 1 65).smallPrimes.isEmpty && bleInt (bins18For 1 65).restMassHi 0)) = false := by decide
theorem gsurv_65 : bleInt (bins18For 1 65).survLo18 0 = false := by decide
theorem gcoeffs_65 : (binElemCoeffs18 (bins18For 1 65) (1962 / 65)).tail = gpref_65_5 := by decide +kernel
theorem gfin_65 : (gr_65_5.1.map fun v => ceilDiv (v * S28) (bins18For 1 65).survLo18, gr_65_5.2.map fun v => ceilDiv (v * S28) (bins18For 1 65).survLo18) = g_65 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
