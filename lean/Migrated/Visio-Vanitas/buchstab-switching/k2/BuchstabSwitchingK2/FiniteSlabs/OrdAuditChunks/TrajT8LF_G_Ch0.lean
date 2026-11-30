import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S16
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S18
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S19
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_S21

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8LF

theorem g_0_eq : runGapDp18 (bins18For 8) 0 561 = g_0 := rfl

theorem g_27_eq : runGapDp18 (bins18For 8) 27 561 = g_27 := runGapDp18_step (by decide) g_0_eq gstep_27
theorem g_34_eq : runGapDp18 (bins18For 8) 34 561 = g_34 := runGapDp18_step (by decide) g_27_eq gstep_34
theorem g_38_eq : runGapDp18 (bins18For 8) 38 561 = g_38 := runGapDp18_step (by decide) g_34_eq gstep_38
theorem g_42_eq : runGapDp18 (bins18For 8) 42 561 = g_42 := runGapDp18_step (by decide) g_38_eq gstep_42
theorem g_44_eq : runGapDp18 (bins18For 8) 44 561 = g_44 := runGapDp18_step (by decide) g_42_eq gstep_44
theorem g_46_eq : runGapDp18 (bins18For 8) 46 561 = g_46 := runGapDp18_step (by decide) g_44_eq gstep_46
theorem g_48_eq : runGapDp18 (bins18For 8) 48 561 = g_48 := runGapDp18_step (by decide) g_46_eq gstep_48
theorem g_50_eq : runGapDp18 (bins18For 8) 50 561 = g_50 := runGapDp18_step (by decide) g_48_eq gstep_50
theorem g_52_eq : runGapDp18 (bins18For 8) 52 561 = g_52 := runGapDp18_step (by decide) g_50_eq gstep_52
theorem g_54_eq : runGapDp18 (bins18For 8) 54 561 = g_54 := runGapDp18_step (by decide) g_52_eq gstep_54
theorem g_56_eq : runGapDp18 (bins18For 8) 56 561 = g_56 := runGapDp18_step (by decide) g_54_eq gstep_56
theorem g_58_eq : runGapDp18 (bins18For 8) 58 561 = g_58 := runGapDp18_step (by decide) g_56_eq gstep_58
theorem g_61_eq : runGapDp18 (bins18For 8) 61 561 = g_61 := runGapDp18_step (by decide) g_58_eq gstep_61
theorem g_64_eq : runGapDp18 (bins18For 8) 64 561 = g_64 := runGapDp18_step (by decide) g_61_eq gstep_64
theorem g_67_eq : runGapDp18 (bins18For 8) 67 561 = g_67 := runGapDp18_step (by decide) g_64_eq gstep_67
theorem g_70_eq : runGapDp18 (bins18For 8) 70 561 = g_70 := runGapDp18_step (by decide) g_67_eq gstep_70
theorem g_74_eq : runGapDp18 (bins18For 8) 74 561 = g_74 := runGapDp18_step (by decide) g_70_eq gstep_74
theorem g_78_eq : runGapDp18 (bins18For 8) 78 561 = g_78 := runGapDp18_step (by decide) g_74_eq gstep_78
theorem g_79_eq : runGapDp18 (bins18For 8) 79 561 = g_79 := runGapDp18_step (by decide) g_78_eq gstep_79
theorem g_80_eq : runGapDp18 (bins18For 8) 80 561 = g_80 := runGapDp18_step (by decide) g_79_eq gstep_80
theorem g_81_eq : runGapDp18 (bins18For 8) 81 561 = g_81 := runGapDp18_step (by decide) g_80_eq gstep_81
theorem g_82_eq : runGapDp18 (bins18For 8) 82 561 = g_82 := runGapDp18_step (by decide) g_81_eq gstep_82
theorem g_83_eq : runGapDp18 (bins18For 8) 83 561 = g_83 := runGapDp18_step (by decide) g_82_eq gstep_83
theorem g_84_eq : runGapDp18 (bins18For 8) 84 561 = g_84 := runGapDp18_step (by decide) g_83_eq gstep_84
theorem g_85_eq : runGapDp18 (bins18For 8) 85 561 = g_85 := runGapDp18_step (by decide) g_84_eq gstep_85
theorem g_86_eq : runGapDp18 (bins18For 8) 86 561 = g_86 := runGapDp18_step (by decide) g_85_eq gstep_86
theorem g_87_eq : runGapDp18 (bins18For 8) 87 561 = g_87 := runGapDp18_step (by decide) g_86_eq gstep_87
theorem g_88_eq : runGapDp18 (bins18For 8) 88 561 = g_88 := runGapDp18_step (by decide) g_87_eq gstep_88
theorem g_89_eq : runGapDp18 (bins18For 8) 89 561 = g_89 := runGapDp18_step (by decide) g_88_eq gstep_89
theorem g_90_eq : runGapDp18 (bins18For 8) 90 561 = g_90 := runGapDp18_step (by decide) g_89_eq gstep_90
theorem g_91_eq : runGapDp18 (bins18For 8) 91 561 = g_91 := runGapDp18_step (by decide) g_90_eq gstep_91
theorem g_92_eq : runGapDp18 (bins18For 8) 92 561 = g_92 := runGapDp18_step (by decide) g_91_eq gstep_92
theorem g_93_eq : runGapDp18 (bins18For 8) 93 561 = g_93 := runGapDp18_step (by decide) g_92_eq gstep_93
theorem g_94_eq : runGapDp18 (bins18For 8) 94 561 = g_94 := runGapDp18_step (by decide) g_93_eq gstep_94
theorem g_95_eq : runGapDp18 (bins18For 8) 95 561 = g_95 := runGapDp18_step (by decide) g_94_eq gstep_95
theorem g_96_eq : runGapDp18 (bins18For 8) 96 561 = g_96 := runGapDp18_step (by decide) g_95_eq gstep_96
theorem g_97_eq : runGapDp18 (bins18For 8) 97 561 = g_97 := runGapDp18_step (by decide) g_96_eq gstep_97

end TrajT8LF
end BuchstabSwitchingK2.FiniteSlabs
