import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D137
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D138

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_202_1 : addGapBin18.loopR g_201 202 (1 + gpref_202_0.length) gseg_202_1 gr_202_0 = gr_202_1 := by decide +kernel
theorem gnonempty_202 : g_201.1.isEmpty = false := by decide
theorem gactive_202 : (1962 / 202 == 0 || ((bins18For 1 202).smallPrimes.isEmpty && bleInt (bins18For 1 202).restMassHi 0)) = false := by decide
theorem gsurv_202 : bleInt (bins18For 1 202).survLo18 0 = false := by decide
theorem gcoeffs_202 : (binElemCoeffs18 (bins18For 1 202) (1962 / 202)).tail = gpref_202_1 := by decide +kernel
theorem gfin_202 : (gr_202_1.1.map fun v => ceilDiv (v * S28) (bins18For 1 202).survLo18, gr_202_1.2.map fun v => ceilDiv (v * S28) (bins18For 1 202).survLo18) = g_202 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
