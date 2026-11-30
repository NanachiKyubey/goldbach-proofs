import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D137

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_201_1 : addGapBin18.loopR g_200 201 (1 + gpref_201_0.length) gseg_201_1 gr_201_0 = gr_201_1 := by decide +kernel
theorem gnonempty_201 : g_200.1.isEmpty = false := by decide
theorem gactive_201 : (1962 / 201 == 0 || ((bins18For 1 201).smallPrimes.isEmpty && bleInt (bins18For 1 201).restMassHi 0)) = false := by decide
theorem gsurv_201 : bleInt (bins18For 1 201).survLo18 0 = false := by decide
theorem gcoeffs_201 : (binElemCoeffs18 (bins18For 1 201) (1962 / 201)).tail = gpref_201_1 := by decide +kernel
theorem gfin_201 : (gr_201_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 201).survLo18, gr_201_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 201).survLo18) = g_201 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
