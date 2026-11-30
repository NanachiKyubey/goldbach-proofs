import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_S15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem c_0_eq : runCountDp18 (bins18For 8) 0 561 = c_0 := rfl

theorem c_30_eq : runCountDp18 (bins18For 8) 30 561 = c_30 := runCountDp18_step (by decide) c_0_eq cstep_30
theorem c_37_eq : runCountDp18 (bins18For 8) 37 561 = c_37 := runCountDp18_step (by decide) c_30_eq cstep_37
theorem c_42_eq : runCountDp18 (bins18For 8) 42 561 = c_42 := runCountDp18_step (by decide) c_37_eq cstep_42
theorem c_45_eq : runCountDp18 (bins18For 8) 45 561 = c_45 := runCountDp18_step (by decide) c_42_eq cstep_45
theorem c_48_eq : runCountDp18 (bins18For 8) 48 561 = c_48 := runCountDp18_step (by decide) c_45_eq cstep_48
theorem c_51_eq : runCountDp18 (bins18For 8) 51 561 = c_51 := runCountDp18_step (by decide) c_48_eq cstep_51
theorem c_54_eq : runCountDp18 (bins18For 8) 54 561 = c_54 := runCountDp18_step (by decide) c_51_eq cstep_54
theorem c_57_eq : runCountDp18 (bins18For 8) 57 561 = c_57 := runCountDp18_step (by decide) c_54_eq cstep_57
theorem c_61_eq : runCountDp18 (bins18For 8) 61 561 = c_61 := runCountDp18_step (by decide) c_57_eq cstep_61
theorem c_65_eq : runCountDp18 (bins18For 8) 65 561 = c_65 := runCountDp18_step (by decide) c_61_eq cstep_65
theorem c_70_eq : runCountDp18 (bins18For 8) 70 561 = c_70 := runCountDp18_step (by decide) c_65_eq cstep_70
theorem c_75_eq : runCountDp18 (bins18For 8) 75 561 = c_75 := runCountDp18_step (by decide) c_70_eq cstep_75
theorem c_79_eq : runCountDp18 (bins18For 8) 79 561 = c_79 := runCountDp18_step (by decide) c_75_eq cstep_79
theorem c_80_eq : runCountDp18 (bins18For 8) 80 561 = c_80 := runCountDp18_step (by decide) c_79_eq cstep_80
theorem c_81_eq : runCountDp18 (bins18For 8) 81 561 = c_81 := runCountDp18_step (by decide) c_80_eq cstep_81
theorem c_82_eq : runCountDp18 (bins18For 8) 82 561 = c_82 := runCountDp18_step (by decide) c_81_eq cstep_82
theorem c_83_eq : runCountDp18 (bins18For 8) 83 561 = c_83 := runCountDp18_step (by decide) c_82_eq cstep_83
theorem c_84_eq : runCountDp18 (bins18For 8) 84 561 = c_84 := runCountDp18_step (by decide) c_83_eq cstep_84
theorem c_85_eq : runCountDp18 (bins18For 8) 85 561 = c_85 := runCountDp18_step (by decide) c_84_eq cstep_85
theorem c_86_eq : runCountDp18 (bins18For 8) 86 561 = c_86 := runCountDp18_step (by decide) c_85_eq cstep_86
theorem c_87_eq : runCountDp18 (bins18For 8) 87 561 = c_87 := runCountDp18_step (by decide) c_86_eq cstep_87
theorem c_88_eq : runCountDp18 (bins18For 8) 88 561 = c_88 := runCountDp18_step (by decide) c_87_eq cstep_88
theorem c_89_eq : runCountDp18 (bins18For 8) 89 561 = c_89 := runCountDp18_step (by decide) c_88_eq cstep_89
theorem c_90_eq : runCountDp18 (bins18For 8) 90 561 = c_90 := runCountDp18_step (by decide) c_89_eq cstep_90
theorem c_91_eq : runCountDp18 (bins18For 8) 91 561 = c_91 := runCountDp18_step (by decide) c_90_eq cstep_91
theorem c_92_eq : runCountDp18 (bins18For 8) 92 561 = c_92 := runCountDp18_step (by decide) c_91_eq cstep_92
theorem c_93_eq : runCountDp18 (bins18For 8) 93 561 = c_93 := runCountDp18_step (by decide) c_92_eq cstep_93
theorem c_94_eq : runCountDp18 (bins18For 8) 94 561 = c_94 := runCountDp18_step (by decide) c_93_eq cstep_94
theorem c_95_eq : runCountDp18 (bins18For 8) 95 561 = c_95 := runCountDp18_step (by decide) c_94_eq cstep_95
theorem c_96_eq : runCountDp18 (bins18For 8) 96 561 = c_96 := runCountDp18_step (by decide) c_95_eq cstep_96
theorem c_97_eq : runCountDp18 (bins18For 8) 97 561 = c_97 := runCountDp18_step (by decide) c_96_eq cstep_97

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
