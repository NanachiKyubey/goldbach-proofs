import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_8_47_s0_0 : checkWinDual (step8Dual false true) 0 25
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_25 : checkWinDual (step8Dual false true) 25 25
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_50 : checkWinDual (step8Dual false true) 50 17
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_67 : checkWinDual (step8Dual false true) 67 17
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_84 : checkWinDual (step8Dual false true) 84 16
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
