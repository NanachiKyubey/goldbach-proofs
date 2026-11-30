import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_S7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8Q

theorem c_0_eq : runCountDp18 (bins18For 8) 0 457 = c_0 := rfl

theorem c_33_eq : runCountDp18 (bins18For 8) 33 457 = c_33 := runCountDp18_step (by decide) c_0_eq cstep_33
theorem c_37_eq : runCountDp18 (bins18For 8) 37 457 = c_37 := runCountDp18_step (by decide) c_33_eq cstep_37
theorem c_38_eq : runCountDp18 (bins18For 8) 38 457 = c_38 := runCountDp18_step (by decide) c_37_eq cstep_38
theorem c_39_eq : runCountDp18 (bins18For 8) 39 457 = c_39 := runCountDp18_step (by decide) c_38_eq cstep_39
theorem c_40_eq : runCountDp18 (bins18For 8) 40 457 = c_40 := runCountDp18_step (by decide) c_39_eq cstep_40
theorem c_41_eq : runCountDp18 (bins18For 8) 41 457 = c_41 := runCountDp18_step (by decide) c_40_eq cstep_41
theorem c_42_eq : runCountDp18 (bins18For 8) 42 457 = c_42 := runCountDp18_step (by decide) c_41_eq cstep_42
theorem c_43_eq : runCountDp18 (bins18For 8) 43 457 = c_43 := runCountDp18_step (by decide) c_42_eq cstep_43
theorem c_44_eq : runCountDp18 (bins18For 8) 44 457 = c_44 := runCountDp18_step (by decide) c_43_eq cstep_44
theorem c_45_eq : runCountDp18 (bins18For 8) 45 457 = c_45 := runCountDp18_step (by decide) c_44_eq cstep_45
theorem c_46_eq : runCountDp18 (bins18For 8) 46 457 = c_46 := runCountDp18_step (by decide) c_45_eq cstep_46
theorem c_47_eq : runCountDp18 (bins18For 8) 47 457 = c_47 := runCountDp18_step (by decide) c_46_eq cstep_47
theorem c_48_eq : runCountDp18 (bins18For 8) 48 457 = c_48 := runCountDp18_step (by decide) c_47_eq cstep_48
theorem c_49_eq : runCountDp18 (bins18For 8) 49 457 = c_49 := runCountDp18_step (by decide) c_48_eq cstep_49
theorem c_50_eq : runCountDp18 (bins18For 8) 50 457 = c_50 := runCountDp18_step (by decide) c_49_eq cstep_50
theorem c_51_eq : runCountDp18 (bins18For 8) 51 457 = c_51 := runCountDp18_step (by decide) c_50_eq cstep_51
theorem c_52_eq : runCountDp18 (bins18For 8) 52 457 = c_52 := runCountDp18_step (by decide) c_51_eq cstep_52
theorem c_53_eq : runCountDp18 (bins18For 8) 53 457 = c_53 := runCountDp18_step (by decide) c_52_eq cstep_53
theorem c_54_eq : runCountDp18 (bins18For 8) 54 457 = c_54 := runCountDp18_step (by decide) c_53_eq cstep_54
theorem c_55_eq : runCountDp18 (bins18For 8) 55 457 = c_55 := runCountDp18_step (by decide) c_54_eq cstep_55
theorem c_56_eq : runCountDp18 (bins18For 8) 56 457 = c_56 := runCountDp18_step (by decide) c_55_eq cstep_56
theorem c_57_eq : runCountDp18 (bins18For 8) 57 457 = c_57 := runCountDp18_step (by decide) c_56_eq cstep_57
theorem c_58_eq : runCountDp18 (bins18For 8) 58 457 = c_58 := runCountDp18_step (by decide) c_57_eq cstep_58
theorem c_59_eq : runCountDp18 (bins18For 8) 59 457 = c_59 := runCountDp18_step (by decide) c_58_eq cstep_59
theorem c_60_eq : runCountDp18 (bins18For 8) 60 457 = c_60 := runCountDp18_step (by decide) c_59_eq cstep_60
theorem c_61_eq : runCountDp18 (bins18For 8) 61 457 = c_61 := runCountDp18_step (by decide) c_60_eq cstep_61
theorem c_62_eq : runCountDp18 (bins18For 8) 62 457 = c_62 := runCountDp18_step (by decide) c_61_eq cstep_62
theorem c_63_eq : runCountDp18 (bins18For 8) 63 457 = c_63 := runCountDp18_step (by decide) c_62_eq cstep_63
theorem c_64_eq : runCountDp18 (bins18For 8) 64 457 = c_64 := runCountDp18_step (by decide) c_63_eq cstep_64
theorem c_65_eq : runCountDp18 (bins18For 8) 65 457 = c_65 := runCountDp18_step (by decide) c_64_eq cstep_65
theorem c_66_eq : runCountDp18 (bins18For 8) 66 457 = c_66 := runCountDp18_step (by decide) c_65_eq cstep_66
theorem c_67_eq : runCountDp18 (bins18For 8) 67 457 = c_67 := runCountDp18_step (by decide) c_66_eq cstep_67
theorem c_68_eq : runCountDp18 (bins18For 8) 68 457 = c_68 := runCountDp18_step (by decide) c_67_eq cstep_68
theorem c_69_eq : runCountDp18 (bins18For 8) 69 457 = c_69 := runCountDp18_step (by decide) c_68_eq cstep_69
theorem c_70_eq : runCountDp18 (bins18For 8) 70 457 = c_70 := runCountDp18_step (by decide) c_69_eq cstep_70
theorem c_71_eq : runCountDp18 (bins18For 8) 71 457 = c_71 := runCountDp18_step (by decide) c_70_eq cstep_71
theorem c_72_eq : runCountDp18 (bins18For 8) 72 457 = c_72 := runCountDp18_step (by decide) c_71_eq cstep_72
theorem c_73_eq : runCountDp18 (bins18For 8) 73 457 = c_73 := runCountDp18_step (by decide) c_72_eq cstep_73
theorem c_74_eq : runCountDp18 (bins18For 8) 74 457 = c_74 := runCountDp18_step (by decide) c_73_eq cstep_74
theorem c_75_eq : runCountDp18 (bins18For 8) 75 457 = c_75 := runCountDp18_step (by decide) c_74_eq cstep_75
theorem c_76_eq : runCountDp18 (bins18For 8) 76 457 = c_76 := runCountDp18_step (by decide) c_75_eq cstep_76
theorem c_77_eq : runCountDp18 (bins18For 8) 77 457 = c_77 := runCountDp18_step (by decide) c_76_eq cstep_77
theorem c_78_eq : runCountDp18 (bins18For 8) 78 457 = c_78 := runCountDp18_step (by decide) c_77_eq cstep_78
theorem c_79_eq : runCountDp18 (bins18For 8) 79 457 = c_79 := runCountDp18_step (by decide) c_78_eq cstep_79

end TrajT8Q
end BuchstabSwitchingK2.FiniteSlabs
