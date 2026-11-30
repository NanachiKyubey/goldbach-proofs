import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_S16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_19_0

theorem f_24_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 24 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_24 := by
  simp [runFoldedDp18_eq_go, f_24, ordFoldBlock]
  rfl
theorem f_32_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 32 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_32 := runFoldedDp18_step (by decide) (by decide) f_24_eq fstep_32
theorem f_36_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 36 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_36 := runFoldedDp18_step (by decide) (by decide) f_32_eq fstep_36
theorem f_40_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 40 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_40 := runFoldedDp18_step (by decide) (by decide) f_36_eq fstep_40
theorem f_42_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 42 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_42 := runFoldedDp18_step (by decide) (by decide) f_40_eq fstep_42
theorem f_44_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 44 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_44 := runFoldedDp18_step (by decide) (by decide) f_42_eq fstep_44
theorem f_46_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 46 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_46 := runFoldedDp18_step (by decide) (by decide) f_44_eq fstep_46
theorem f_48_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 48 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_48 := runFoldedDp18_step (by decide) (by decide) f_46_eq fstep_48
theorem f_50_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 50 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_50 := runFoldedDp18_step (by decide) (by decide) f_48_eq fstep_50
theorem f_52_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 52 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_52 := runFoldedDp18_step (by decide) (by decide) f_50_eq fstep_52
theorem f_55_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 55 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_55 := runFoldedDp18_step (by decide) (by decide) f_52_eq fstep_55
theorem f_58_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 58 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_58 := runFoldedDp18_step (by decide) (by decide) f_55_eq fstep_58
theorem f_61_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 61 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_61 := runFoldedDp18_step (by decide) (by decide) f_58_eq fstep_61
theorem f_64_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 64 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_64 := runFoldedDp18_step (by decide) (by decide) f_61_eq fstep_64
theorem f_68_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 68 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_68 := runFoldedDp18_step (by decide) (by decide) f_64_eq fstep_68
theorem f_69_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 69 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_69 := runFoldedDp18_step (by decide) (by decide) f_68_eq fstep_69
theorem f_70_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 70 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_70 := runFoldedDp18_step (by decide) (by decide) f_69_eq fstep_70
theorem f_71_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 71 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_71 := runFoldedDp18_step (by decide) (by decide) f_70_eq fstep_71
theorem f_72_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 72 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_72 := runFoldedDp18_step (by decide) (by decide) f_71_eq fstep_72
theorem f_73_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 73 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_73 := runFoldedDp18_step (by decide) (by decide) f_72_eq fstep_73
theorem f_74_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 74 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_74 := runFoldedDp18_step (by decide) (by decide) f_73_eq fstep_74
theorem f_75_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 75 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_75 := runFoldedDp18_step (by decide) (by decide) f_74_eq fstep_75
theorem f_76_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 76 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_76 := runFoldedDp18_step (by decide) (by decide) f_75_eq fstep_76
theorem f_77_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 77 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_77 := runFoldedDp18_step (by decide) (by decide) f_76_eq fstep_77
theorem f_78_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 78 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_78 := runFoldedDp18_step (by decide) (by decide) f_77_eq fstep_78
theorem f_79_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 19).1 79 457 (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2 (-18) true = f_79 := runFoldedDp18_step (by decide) (by decide) f_78_eq fstep_79

end TrajF8Q_19_0
end BuchstabSwitchingK2.FiniteSlabs
