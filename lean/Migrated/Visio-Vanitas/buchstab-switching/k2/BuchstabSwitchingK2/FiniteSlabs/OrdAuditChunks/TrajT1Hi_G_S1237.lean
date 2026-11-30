import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D112

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_111_2 : addGapBin18.loopR g_110 111 (1 + gpref_111_1.length) gseg_111_2 gr_111_1 = gr_111_2 := by decide +kernel
theorem gnonempty_111 : g_110.1.isEmpty = false := by decide
theorem gactive_111 : (1962 / 111 == 0 || ((bins18For 1 111).smallPrimes.isEmpty && bleInt (bins18For 1 111).restMassHi 0)) = false := by decide
theorem gsurv_111 : bleInt (bins18For 1 111).survLo18 0 = false := by decide
theorem gcoeffs_111 : (binElemCoeffs18 (bins18For 1 111) (1962 / 111)).tail = gpref_111_2 := by decide +kernel
theorem gfin_111 : (gr_111_2.1.map fun v => ceilDiv (v * S28) (bins18For 1 111).survLo18, gr_111_2.2.map fun v => ceilDiv (v * S28) (bins18For 1 111).survLo18) = g_111 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
