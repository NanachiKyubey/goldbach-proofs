import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_S2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT16

theorem g_0_eq : runGapDp18 (bins18For 16) 0 461 = g_0 := rfl

theorem g_61_eq : runGapDp18 (bins18For 16) 61 461 = g_61 := runGapDp18_step (by decide) g_0_eq gstep_61
theorem g_65_eq : runGapDp18 (bins18For 16) 65 461 = g_65 := runGapDp18_step (by decide) g_61_eq gstep_65
theorem g_66_eq : runGapDp18 (bins18For 16) 66 461 = g_66 := runGapDp18_step (by decide) g_65_eq gstep_66
theorem g_67_eq : runGapDp18 (bins18For 16) 67 461 = g_67 := runGapDp18_step (by decide) g_66_eq gstep_67
theorem g_68_eq : runGapDp18 (bins18For 16) 68 461 = g_68 := runGapDp18_step (by decide) g_67_eq gstep_68
theorem g_69_eq : runGapDp18 (bins18For 16) 69 461 = g_69 := runGapDp18_step (by decide) g_68_eq gstep_69
theorem g_70_eq : runGapDp18 (bins18For 16) 70 461 = g_70 := runGapDp18_step (by decide) g_69_eq gstep_70
theorem g_71_eq : runGapDp18 (bins18For 16) 71 461 = g_71 := runGapDp18_step (by decide) g_70_eq gstep_71
theorem g_72_eq : runGapDp18 (bins18For 16) 72 461 = g_72 := runGapDp18_step (by decide) g_71_eq gstep_72
theorem g_73_eq : runGapDp18 (bins18For 16) 73 461 = g_73 := runGapDp18_step (by decide) g_72_eq gstep_73
theorem g_74_eq : runGapDp18 (bins18For 16) 74 461 = g_74 := runGapDp18_step (by decide) g_73_eq gstep_74
theorem g_75_eq : runGapDp18 (bins18For 16) 75 461 = g_75 := runGapDp18_step (by decide) g_74_eq gstep_75
theorem g_76_eq : runGapDp18 (bins18For 16) 76 461 = g_76 := runGapDp18_step (by decide) g_75_eq gstep_76

end TrajT16
end BuchstabSwitchingK2.FiniteSlabs
