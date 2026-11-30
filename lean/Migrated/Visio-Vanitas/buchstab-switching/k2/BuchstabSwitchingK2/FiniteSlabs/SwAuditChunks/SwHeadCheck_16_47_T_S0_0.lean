import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_16_47_T_s0_0 : checkWin5 (step16T false true) 0 50
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_50 : checkWin5 (step16T false true) 50 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_75 : checkWin5 (step16T false true) 75 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_100 : checkWin5 (step16T false true) 100 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_125 : checkWin5 (step16T false true) 125 25
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
