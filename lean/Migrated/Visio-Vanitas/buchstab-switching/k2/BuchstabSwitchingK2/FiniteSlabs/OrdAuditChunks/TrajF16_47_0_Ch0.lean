import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_0_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_0_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_0_S1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF16_47_0

theorem f_62_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 62 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_62 := by
  simp [runFoldedDp18_eq_go, f_62, ordFoldBlock]
  rfl
theorem f_65_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 65 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_65 := runFoldedDp18_step (by decide) (by decide) f_62_eq fstep_65
theorem f_66_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 66 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_66 := runFoldedDp18_step (by decide) (by decide) f_65_eq fstep_66
theorem f_67_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 67 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_67 := runFoldedDp18_step (by decide) (by decide) f_66_eq fstep_67
theorem f_68_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 68 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_68 := runFoldedDp18_step (by decide) (by decide) f_67_eq fstep_68
theorem f_69_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 69 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_69 := runFoldedDp18_step (by decide) (by decide) f_68_eq fstep_69
theorem f_70_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 70 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_70 := runFoldedDp18_step (by decide) (by decide) f_69_eq fstep_70
theorem f_71_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 71 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_71 := runFoldedDp18_step (by decide) (by decide) f_70_eq fstep_71
theorem f_72_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 72 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_72 := runFoldedDp18_step (by decide) (by decide) f_71_eq fstep_72
theorem f_73_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 73 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_73 := runFoldedDp18_step (by decide) (by decide) f_72_eq fstep_73
theorem f_74_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 74 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_74 := runFoldedDp18_step (by decide) (by decide) f_73_eq fstep_74
theorem f_75_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 75 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_75 := runFoldedDp18_step (by decide) (by decide) f_74_eq fstep_75
theorem f_76_eq : runFoldedDp18 (bins18For 16) (ordFoldBlock 16 47).1 76 461 (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2 (-18) true = f_76 := runFoldedDp18_step (by decide) (by decide) f_75_eq fstep_76

end TrajF16_47_0
end BuchstabSwitchingK2.FiniteSlabs
