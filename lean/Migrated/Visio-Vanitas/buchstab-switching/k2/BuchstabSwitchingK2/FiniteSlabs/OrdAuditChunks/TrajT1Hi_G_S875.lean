import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D75
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D76

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem grstep_45_8 : addGapBin18.loopR g_44 45 (1 + gpref_45_7.length) gseg_45_8 gr_45_7 = gr_45_8 := by decide +kernel
theorem gnonempty_45 : g_44.1.isEmpty = false := by decide
theorem gactive_45 : (1962 / 45 == 0 || ((bins18For 1 45).smallPrimes.isEmpty && bleInt (bins18For 1 45).restMassHi 0)) = false := by decide
theorem gsurv_45 : bleInt (bins18For 1 45).survLo18 0 = false := by decide
theorem gcoeffs_45 : (binElemCoeffs18 (bins18For 1 45) (1962 / 45)).tail = gpref_45_8 := by decide +kernel
theorem gfin_45 : (gr_45_8.1.map fun v => ceilDiv (v * S28) (bins18For 1 45).survLo18, gr_45_8.2.map fun v => ceilDiv (v * S28) (bins18For 1 45).survLo18) = g_45 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
