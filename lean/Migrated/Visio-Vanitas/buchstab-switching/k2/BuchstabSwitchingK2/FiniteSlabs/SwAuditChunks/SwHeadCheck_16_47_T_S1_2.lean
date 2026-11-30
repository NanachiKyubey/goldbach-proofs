import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_16_47_T_s1_230 : checkWin5 (step16T true false) 230 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_245 : checkWin5 (step16T true false) 245 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_260 : checkWin5 (step16T true false) 260 15
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_275 : checkWin5 (step16T true false) 275 16
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
