import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_S12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajF8Q_47_0

theorem f_31_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 31 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_31 := by
  simp [runFoldedDp18_eq_go, f_31, ordFoldBlock]
  rfl
theorem f_36_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 36 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_36 := runFoldedDp18_step (by decide) (by decide) f_31_eq fstep_36
theorem f_37_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 37 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_37 := runFoldedDp18_step (by decide) (by decide) f_36_eq fstep_37
theorem f_38_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 38 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_38 := runFoldedDp18_step (by decide) (by decide) f_37_eq fstep_38
theorem f_39_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 39 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_39 := runFoldedDp18_step (by decide) (by decide) f_38_eq fstep_39
theorem f_40_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 40 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_40 := runFoldedDp18_step (by decide) (by decide) f_39_eq fstep_40
theorem f_41_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 41 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_41 := runFoldedDp18_step (by decide) (by decide) f_40_eq fstep_41
theorem f_42_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 42 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_42 := runFoldedDp18_step (by decide) (by decide) f_41_eq fstep_42
theorem f_43_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 43 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_43 := runFoldedDp18_step (by decide) (by decide) f_42_eq fstep_43
theorem f_44_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 44 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_44 := runFoldedDp18_step (by decide) (by decide) f_43_eq fstep_44
theorem f_45_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 45 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_45 := runFoldedDp18_step (by decide) (by decide) f_44_eq fstep_45
theorem f_46_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 46 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_46 := runFoldedDp18_step (by decide) (by decide) f_45_eq fstep_46
theorem f_47_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 47 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_47 := runFoldedDp18_step (by decide) (by decide) f_46_eq fstep_47
theorem f_48_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 48 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_48 := runFoldedDp18_step (by decide) (by decide) f_47_eq fstep_48
theorem f_49_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 49 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_49 := runFoldedDp18_step (by decide) (by decide) f_48_eq fstep_49
theorem f_50_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 50 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_50 := runFoldedDp18_step (by decide) (by decide) f_49_eq fstep_50
theorem f_51_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 51 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_51 := runFoldedDp18_step (by decide) (by decide) f_50_eq fstep_51
theorem f_52_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 52 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_52 := runFoldedDp18_step (by decide) (by decide) f_51_eq fstep_52
theorem f_53_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 53 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_53 := runFoldedDp18_step (by decide) (by decide) f_52_eq fstep_53
theorem f_54_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 54 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_54 := runFoldedDp18_step (by decide) (by decide) f_53_eq fstep_54
theorem f_55_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 55 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_55 := runFoldedDp18_step (by decide) (by decide) f_54_eq fstep_55
theorem f_56_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 56 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_56 := runFoldedDp18_step (by decide) (by decide) f_55_eq fstep_56
theorem f_57_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 57 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_57 := runFoldedDp18_step (by decide) (by decide) f_56_eq fstep_57
theorem f_58_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 58 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_58 := runFoldedDp18_step (by decide) (by decide) f_57_eq fstep_58
theorem f_59_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 59 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_59 := runFoldedDp18_step (by decide) (by decide) f_58_eq fstep_59
theorem f_60_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 60 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_60 := runFoldedDp18_step (by decide) (by decide) f_59_eq fstep_60
theorem f_61_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 61 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_61 := runFoldedDp18_step (by decide) (by decide) f_60_eq fstep_61
theorem f_62_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 62 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_62 := runFoldedDp18_step (by decide) (by decide) f_61_eq fstep_62
theorem f_63_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 63 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_63 := runFoldedDp18_step (by decide) (by decide) f_62_eq fstep_63
theorem f_64_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 64 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_64 := runFoldedDp18_step (by decide) (by decide) f_63_eq fstep_64
theorem f_65_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 65 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_65 := runFoldedDp18_step (by decide) (by decide) f_64_eq fstep_65
theorem f_66_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 66 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_66 := runFoldedDp18_step (by decide) (by decide) f_65_eq fstep_66
theorem f_67_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 67 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_67 := runFoldedDp18_step (by decide) (by decide) f_66_eq fstep_67
theorem f_68_eq : runFoldedDp18 (bins18For 8) (ordFoldBlock 8 47).1 68 457 (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2 (-18) true = f_68 := runFoldedDp18_step (by decide) (by decide) f_67_eq fstep_68

end TrajF8Q_47_0
end BuchstabSwitchingK2.FiniteSlabs
