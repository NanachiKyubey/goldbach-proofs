import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_C_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_C_S1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT16

theorem c_0_eq : runCountDp18 (bins18For 16) 0 461 = c_0 := rfl

theorem c_65_eq : runCountDp18 (bins18For 16) 65 461 = c_65 := runCountDp18_step (by decide) c_0_eq cstep_65
theorem c_66_eq : runCountDp18 (bins18For 16) 66 461 = c_66 := runCountDp18_step (by decide) c_65_eq cstep_66
theorem c_67_eq : runCountDp18 (bins18For 16) 67 461 = c_67 := runCountDp18_step (by decide) c_66_eq cstep_67
theorem c_68_eq : runCountDp18 (bins18For 16) 68 461 = c_68 := runCountDp18_step (by decide) c_67_eq cstep_68
theorem c_69_eq : runCountDp18 (bins18For 16) 69 461 = c_69 := runCountDp18_step (by decide) c_68_eq cstep_69
theorem c_70_eq : runCountDp18 (bins18For 16) 70 461 = c_70 := runCountDp18_step (by decide) c_69_eq cstep_70
theorem c_71_eq : runCountDp18 (bins18For 16) 71 461 = c_71 := runCountDp18_step (by decide) c_70_eq cstep_71
theorem c_72_eq : runCountDp18 (bins18For 16) 72 461 = c_72 := runCountDp18_step (by decide) c_71_eq cstep_72
theorem c_73_eq : runCountDp18 (bins18For 16) 73 461 = c_73 := runCountDp18_step (by decide) c_72_eq cstep_73
theorem c_74_eq : runCountDp18 (bins18For 16) 74 461 = c_74 := runCountDp18_step (by decide) c_73_eq cstep_74
theorem c_75_eq : runCountDp18 (bins18For 16) 75 461 = c_75 := runCountDp18_step (by decide) c_74_eq cstep_75
theorem c_76_eq : runCountDp18 (bins18For 16) 76 461 = c_76 := runCountDp18_step (by decide) c_75_eq cstep_76

end TrajT16
end BuchstabSwitchingK2.FiniteSlabs
