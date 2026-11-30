import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_S14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8LF_19_0

theorem f_24_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 24 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_24 := by
  simp [runFoldedDp18_eq_go, f_24, ordFoldBlock]
  rfl
theorem f_35_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 35 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_35 := runFoldedDp18_step (by decide) (by decide) f_24_eq fstep_35
theorem f_40_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 40 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_40 := runFoldedDp18_step (by decide) (by decide) f_35_eq fstep_40
theorem f_43_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 43 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_43 := runFoldedDp18_step (by decide) (by decide) f_40_eq fstep_43
theorem f_46_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 46 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_46 := runFoldedDp18_step (by decide) (by decide) f_43_eq fstep_46
theorem f_49_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 49 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_49 := runFoldedDp18_step (by decide) (by decide) f_46_eq fstep_49
theorem f_52_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 52 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_52 := runFoldedDp18_step (by decide) (by decide) f_49_eq fstep_52
theorem f_55_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 55 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_55 := runFoldedDp18_step (by decide) (by decide) f_52_eq fstep_55
theorem f_58_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 58 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_58 := runFoldedDp18_step (by decide) (by decide) f_55_eq fstep_58
theorem f_62_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 62 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_62 := runFoldedDp18_step (by decide) (by decide) f_58_eq fstep_62
theorem f_66_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 66 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_66 := runFoldedDp18_step (by decide) (by decide) f_62_eq fstep_66
theorem f_71_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 71 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_71 := runFoldedDp18_step (by decide) (by decide) f_66_eq fstep_71
theorem f_76_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 76 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_76 := runFoldedDp18_step (by decide) (by decide) f_71_eq fstep_76
theorem f_79_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 79 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_79 := runFoldedDp18_step (by decide) (by decide) f_76_eq fstep_79
theorem f_80_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 80 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_80 := runFoldedDp18_step (by decide) (by decide) f_79_eq fstep_80
theorem f_81_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 81 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_81 := runFoldedDp18_step (by decide) (by decide) f_80_eq fstep_81
theorem f_82_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 82 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_82 := runFoldedDp18_step (by decide) (by decide) f_81_eq fstep_82
theorem f_83_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 83 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_83 := runFoldedDp18_step (by decide) (by decide) f_82_eq fstep_83
theorem f_84_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 84 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_84 := runFoldedDp18_step (by decide) (by decide) f_83_eq fstep_84
theorem f_85_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 85 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_85 := runFoldedDp18_step (by decide) (by decide) f_84_eq fstep_85
theorem f_86_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 86 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_86 := runFoldedDp18_step (by decide) (by decide) f_85_eq fstep_86
theorem f_87_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 87 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_87 := runFoldedDp18_step (by decide) (by decide) f_86_eq fstep_87
theorem f_88_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 88 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_88 := runFoldedDp18_step (by decide) (by decide) f_87_eq fstep_88
theorem f_89_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 89 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_89 := runFoldedDp18_step (by decide) (by decide) f_88_eq fstep_89
theorem f_90_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 90 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_90 := runFoldedDp18_step (by decide) (by decide) f_89_eq fstep_90
theorem f_91_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 91 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_91 := runFoldedDp18_step (by decide) (by decide) f_90_eq fstep_91
theorem f_92_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 92 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_92 := runFoldedDp18_step (by decide) (by decide) f_91_eq fstep_92
theorem f_93_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 93 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_93 := runFoldedDp18_step (by decide) (by decide) f_92_eq fstep_93
theorem f_94_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 94 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_94 := runFoldedDp18_step (by decide) (by decide) f_93_eq fstep_94
theorem f_95_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 95 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_95 := runFoldedDp18_step (by decide) (by decide) f_94_eq fstep_95
theorem f_96_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 96 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_96 := runFoldedDp18_step (by decide) (by decide) f_95_eq fstep_96
theorem f_97_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 97 561 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) false = f_97 := runFoldedDp18_step (by decide) (by decide) f_96_eq fstep_97

end TrajF8LF_19_0
end BuchstabSwitchingK2.FiniteSlabs
