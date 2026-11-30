import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_16_47_T_s1_150 : checkWin5 (step16T true false) 150 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_166 : checkWin5 (step16T true false) 166 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_182 : checkWin5 (step16T true false) 182 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_198 : checkWin5 (step16T true false) 198 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_214 : checkWin5 (step16T true false) 214 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
