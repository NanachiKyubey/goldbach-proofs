import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D23

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_11_40 : addGapBin18.loopR g_10 11 (1 + gpref_11_39.length) gseg_11_40 gr_11_39 = gr_11_40 := by decide +kernel
theorem gnonempty_11 : g_10.1.isEmpty = false := by decide
theorem gactive_11 : (1962 / 11 == 0 || ((bins18For 1 11).smallPrimes.isEmpty && bleInt (bins18For 1 11).restMassHi 0)) = false := by decide
theorem gsurv_11 : bleInt (bins18For 1 11).survLo18 0 = false := by decide
theorem gcoeffs_11 : (binElemCoeffs18 (bins18For 1 11) (1962 / 11)).tail = gpref_11_40 := by decide +kernel
theorem gfin_11 : (gr_11_40.1.map fun v => ceilDiv (v * S28) (bins18For 1 11).survLo18, gr_11_40.2.map fun v => ceilDiv (v * S28) (bins18For 1 11).survLo18) = g_11 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
