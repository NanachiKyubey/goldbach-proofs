import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D103

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_89_3 : addGapBin18.loopR g_88 89 (1 + gpref_89_2.length) gseg_89_3 gr_89_2 = gr_89_3 := by decide +kernel
theorem gnonempty_89 : g_88.1.isEmpty = false := by decide
theorem gactive_89 : (1962 / 89 == 0 || ((bins18For 1 89).smallPrimes.isEmpty && bleInt (bins18For 1 89).restMassHi 0)) = false := by decide
theorem gsurv_89 : bleInt (bins18For 1 89).survLo18 0 = false := by decide
theorem gcoeffs_89 : (binElemCoeffs18 (bins18For 1 89) (1962 / 89)).tail = gpref_89_3 := by decide +kernel
theorem gfin_89 : (gr_89_3.1.map fun v => ceilDiv (v * S28) (bins18For 1 89).survLo18, gr_89_3.2.map fun v => ceilDiv (v * S28) (bins18For 1 89).survLo18) = g_89 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
