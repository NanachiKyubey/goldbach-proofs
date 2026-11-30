import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckWeights
import BuchstabSwitchingK2.FiniteSlabs.SwAuditData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

theorem check_8_19_F_s0_a : checkWin5 (step19F false true) 0 73
    hd_8_19_F_0_r0.toList hd_8_19_F_1_r0.toList hd_8_19_F_2_r0.toList
    hd_8_19_F_3_r0.toList hd_8_19_F_4_r0.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

theorem check_8_19_F_s0_b : checkWin5 (step19F false true) 73 73
    hd_8_19_F_0_r0.toList hd_8_19_F_1_r0.toList hd_8_19_F_2_r0.toList
    hd_8_19_F_3_r0.toList hd_8_19_F_4_r0.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

theorem check_8_19_F_s1_a : checkWin5 (step19F true false) 0 73
    hd_8_19_F_0_r1.toList hd_8_19_F_1_r1.toList hd_8_19_F_2_r1.toList
    hd_8_19_F_3_r1.toList hd_8_19_F_4_r1.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

theorem check_8_19_F_s1_b : checkWin5 (step19F true false) 73 72
    hd_8_19_F_0_r1.toList hd_8_19_F_1_r1.toList hd_8_19_F_2_r1.toList
    hd_8_19_F_3_r1.toList hd_8_19_F_4_r1.toList hd_8_19_F_0_pr.toList = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
