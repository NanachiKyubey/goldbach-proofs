import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_16_47_T_s1_0 : checkWin5 (step16T true false) 0 50
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_50 : checkWin5 (step16T true false) 50 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_75 : checkWin5 (step16T true false) 75 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_100 : checkWin5 (step16T true false) 100 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

theorem check_16_47_T_s1_125 : checkWin5 (step16T true false) 125 25
    hd_16_47_T_0_r1.toList hd_16_47_T_1_r1.toList hd_16_47_T_2_r1.toList
    hd_16_47_T_3_r1.toList hd_16_47_T_4_r1.toList hd_16_47_T_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
