import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_S11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem g_0_eq : runGapDp18 (bins18For 8) 0 457 = g_0 := rfl

theorem g_30_eq : runGapDp18 (bins18For 8) 30 457 = g_30 := runGapDp18_step (by decide) g_0_eq gstep_30
theorem g_37_eq : runGapDp18 (bins18For 8) 37 457 = g_37 := runGapDp18_step (by decide) g_30_eq gstep_37
theorem g_38_eq : runGapDp18 (bins18For 8) 38 457 = g_38 := runGapDp18_step (by decide) g_37_eq gstep_38
theorem g_39_eq : runGapDp18 (bins18For 8) 39 457 = g_39 := runGapDp18_step (by decide) g_38_eq gstep_39
theorem g_40_eq : runGapDp18 (bins18For 8) 40 457 = g_40 := runGapDp18_step (by decide) g_39_eq gstep_40
theorem g_41_eq : runGapDp18 (bins18For 8) 41 457 = g_41 := runGapDp18_step (by decide) g_40_eq gstep_41
theorem g_42_eq : runGapDp18 (bins18For 8) 42 457 = g_42 := runGapDp18_step (by decide) g_41_eq gstep_42
theorem g_43_eq : runGapDp18 (bins18For 8) 43 457 = g_43 := runGapDp18_step (by decide) g_42_eq gstep_43
theorem g_44_eq : runGapDp18 (bins18For 8) 44 457 = g_44 := runGapDp18_step (by decide) g_43_eq gstep_44
theorem g_45_eq : runGapDp18 (bins18For 8) 45 457 = g_45 := runGapDp18_step (by decide) g_44_eq gstep_45
theorem g_46_eq : runGapDp18 (bins18For 8) 46 457 = g_46 := runGapDp18_step (by decide) g_45_eq gstep_46
theorem g_47_eq : runGapDp18 (bins18For 8) 47 457 = g_47 := runGapDp18_step (by decide) g_46_eq gstep_47
theorem g_48_eq : runGapDp18 (bins18For 8) 48 457 = g_48 := runGapDp18_step (by decide) g_47_eq gstep_48
theorem g_49_eq : runGapDp18 (bins18For 8) 49 457 = g_49 := runGapDp18_step (by decide) g_48_eq gstep_49
theorem g_50_eq : runGapDp18 (bins18For 8) 50 457 = g_50 := runGapDp18_step (by decide) g_49_eq gstep_50
theorem g_51_eq : runGapDp18 (bins18For 8) 51 457 = g_51 := runGapDp18_step (by decide) g_50_eq gstep_51
theorem g_52_eq : runGapDp18 (bins18For 8) 52 457 = g_52 := runGapDp18_step (by decide) g_51_eq gstep_52
theorem g_53_eq : runGapDp18 (bins18For 8) 53 457 = g_53 := runGapDp18_step (by decide) g_52_eq gstep_53
theorem g_54_eq : runGapDp18 (bins18For 8) 54 457 = g_54 := runGapDp18_step (by decide) g_53_eq gstep_54
theorem g_55_eq : runGapDp18 (bins18For 8) 55 457 = g_55 := runGapDp18_step (by decide) g_54_eq gstep_55
theorem g_56_eq : runGapDp18 (bins18For 8) 56 457 = g_56 := runGapDp18_step (by decide) g_55_eq gstep_56
theorem g_57_eq : runGapDp18 (bins18For 8) 57 457 = g_57 := runGapDp18_step (by decide) g_56_eq gstep_57
theorem g_58_eq : runGapDp18 (bins18For 8) 58 457 = g_58 := runGapDp18_step (by decide) g_57_eq gstep_58
theorem g_59_eq : runGapDp18 (bins18For 8) 59 457 = g_59 := runGapDp18_step (by decide) g_58_eq gstep_59
theorem g_60_eq : runGapDp18 (bins18For 8) 60 457 = g_60 := runGapDp18_step (by decide) g_59_eq gstep_60
theorem g_61_eq : runGapDp18 (bins18For 8) 61 457 = g_61 := runGapDp18_step (by decide) g_60_eq gstep_61
theorem g_62_eq : runGapDp18 (bins18For 8) 62 457 = g_62 := runGapDp18_step (by decide) g_61_eq gstep_62
theorem g_63_eq : runGapDp18 (bins18For 8) 63 457 = g_63 := runGapDp18_step (by decide) g_62_eq gstep_63
theorem g_64_eq : runGapDp18 (bins18For 8) 64 457 = g_64 := runGapDp18_step (by decide) g_63_eq gstep_64
theorem g_65_eq : runGapDp18 (bins18For 8) 65 457 = g_65 := runGapDp18_step (by decide) g_64_eq gstep_65
theorem g_66_eq : runGapDp18 (bins18For 8) 66 457 = g_66 := runGapDp18_step (by decide) g_65_eq gstep_66
theorem g_67_eq : runGapDp18 (bins18For 8) 67 457 = g_67 := runGapDp18_step (by decide) g_66_eq gstep_67
theorem g_68_eq : runGapDp18 (bins18For 8) 68 457 = g_68 := runGapDp18_step (by decide) g_67_eq gstep_68
theorem g_69_eq : runGapDp18 (bins18For 8) 69 457 = g_69 := runGapDp18_step (by decide) g_68_eq gstep_69
theorem g_70_eq : runGapDp18 (bins18For 8) 70 457 = g_70 := runGapDp18_step (by decide) g_69_eq gstep_70
theorem g_71_eq : runGapDp18 (bins18For 8) 71 457 = g_71 := runGapDp18_step (by decide) g_70_eq gstep_71
theorem g_72_eq : runGapDp18 (bins18For 8) 72 457 = g_72 := runGapDp18_step (by decide) g_71_eq gstep_72
theorem g_73_eq : runGapDp18 (bins18For 8) 73 457 = g_73 := runGapDp18_step (by decide) g_72_eq gstep_73
theorem g_74_eq : runGapDp18 (bins18For 8) 74 457 = g_74 := runGapDp18_step (by decide) g_73_eq gstep_74
theorem g_75_eq : runGapDp18 (bins18For 8) 75 457 = g_75 := runGapDp18_step (by decide) g_74_eq gstep_75
theorem g_76_eq : runGapDp18 (bins18For 8) 76 457 = g_76 := runGapDp18_step (by decide) g_75_eq gstep_76
theorem g_77_eq : runGapDp18 (bins18For 8) 77 457 = g_77 := runGapDp18_step (by decide) g_76_eq gstep_77
theorem g_78_eq : runGapDp18 (bins18For 8) 78 457 = g_78 := runGapDp18_step (by decide) g_77_eq gstep_78
theorem g_79_eq : runGapDp18 (bins18For 8) 79 457 = g_79 := runGapDp18_step (by decide) g_78_eq gstep_79

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
