import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_8_47_s1_250 : checkWinDual (step8Dual true false) 250 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s1_257 : checkWinDual (step8Dual true false) 257 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s1_264 : checkWinDual (step8Dual true false) 264 7
    hd_8_47_T_0_r1.toList hd_8_47_T_1_r1.toList hd_8_47_T_2_r1.toList hd_8_47_T_3_r1.toList hd_8_47_T_4_r1.toList
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s1_271 : checkWin5 (step8F true false) 271 8
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList
    hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s1_279 : checkWin5 (step8F true false) 279 8
    hd_8_47_F_0_r1.toList hd_8_47_F_1_r1.toList hd_8_47_F_2_r1.toList
    hd_8_47_F_3_r1.toList hd_8_47_F_4_r1.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
