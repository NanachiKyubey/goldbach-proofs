import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option Elab.async false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_8_47_s0_250 : checkWinDual (step8Dual false true) 250 7
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_257 : checkWinDual (step8Dual false true) 257 7
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_264 : checkWinDual (step8Dual false true) 264 7
    hd_8_47_T_0_r0.toList hd_8_47_T_1_r0.toList hd_8_47_T_2_r0.toList hd_8_47_T_3_r0.toList hd_8_47_T_4_r0.toList
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList
    hd_8_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_271 : checkWin5 (step8F false true) 271 8
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList
    hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

theorem check_8_47_s0_279 : checkWin5 (step8F false true) 279 8
    hd_8_47_F_0_r0.toList hd_8_47_F_1_r0.toList hd_8_47_F_2_r0.toList
    hd_8_47_F_3_r0.toList hd_8_47_F_4_r0.toList hd_8_47_F_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
