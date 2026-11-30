import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_16_47_T_s0_150 : checkWin5 (step16T false true) 150 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_166 : checkWin5 (step16T false true) 166 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_182 : checkWin5 (step16T false true) 182 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_198 : checkWin5 (step16T false true) 198 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s0_214 : checkWin5 (step16T false true) 214 16
    hd_16_47_T_0_r0.toList hd_16_47_T_1_r0.toList hd_16_47_T_2_r0.toList
    hd_16_47_T_3_r0.toList hd_16_47_T_4_r0.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
