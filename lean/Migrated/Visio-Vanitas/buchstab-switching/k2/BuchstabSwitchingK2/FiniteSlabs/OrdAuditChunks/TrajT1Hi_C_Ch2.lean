import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S91
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S92
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S93
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S94
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S95
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S96
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S97
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S98
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S99
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S100
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S101
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S102
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S103
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S104
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S105
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S106
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S107
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S108
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S109
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S110
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S111
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S112
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S113
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S114
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S115
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S116
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S117
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S118
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S119
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S120
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S121
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S122
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S123
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S124

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem cr_9_0_eq : addCountBin18.loopR c_8 9 1 cpref_9_0 c_8 = cr_9_0 := crstep_9_0
theorem cr_9_1_eq : addCountBin18.loopR c_8 9 1 cpref_9_1 c_8 = cr_9_1 := cnt_loopR_step cr_9_0_eq crstep_9_1
theorem cr_9_2_eq : addCountBin18.loopR c_8 9 1 cpref_9_2 c_8 = cr_9_2 := cnt_loopR_step cr_9_1_eq crstep_9_2
theorem cr_9_3_eq : addCountBin18.loopR c_8 9 1 cpref_9_3 c_8 = cr_9_3 := cnt_loopR_step cr_9_2_eq crstep_9_3
theorem cr_9_4_eq : addCountBin18.loopR c_8 9 1 cpref_9_4 c_8 = cr_9_4 := cnt_loopR_step cr_9_3_eq crstep_9_4
theorem cr_9_5_eq : addCountBin18.loopR c_8 9 1 cpref_9_5 c_8 = cr_9_5 := cnt_loopR_step cr_9_4_eq crstep_9_5
theorem cr_9_6_eq : addCountBin18.loopR c_8 9 1 cpref_9_6 c_8 = cr_9_6 := cnt_loopR_step cr_9_5_eq crstep_9_6
theorem cr_9_7_eq : addCountBin18.loopR c_8 9 1 cpref_9_7 c_8 = cr_9_7 := cnt_loopR_step cr_9_6_eq crstep_9_7
theorem cr_9_8_eq : addCountBin18.loopR c_8 9 1 cpref_9_8 c_8 = cr_9_8 := cnt_loopR_step cr_9_7_eq crstep_9_8
theorem cr_9_9_eq : addCountBin18.loopR c_8 9 1 cpref_9_9 c_8 = cr_9_9 := cnt_loopR_step cr_9_8_eq crstep_9_9
theorem cr_9_10_eq : addCountBin18.loopR c_8 9 1 cpref_9_10 c_8 = cr_9_10 := cnt_loopR_step cr_9_9_eq crstep_9_10
theorem cr_9_11_eq : addCountBin18.loopR c_8 9 1 cpref_9_11 c_8 = cr_9_11 := cnt_loopR_step cr_9_10_eq crstep_9_11
theorem cr_9_12_eq : addCountBin18.loopR c_8 9 1 cpref_9_12 c_8 = cr_9_12 := cnt_loopR_step cr_9_11_eq crstep_9_12
theorem cr_9_13_eq : addCountBin18.loopR c_8 9 1 cpref_9_13 c_8 = cr_9_13 := cnt_loopR_step cr_9_12_eq crstep_9_13
theorem cr_9_14_eq : addCountBin18.loopR c_8 9 1 cpref_9_14 c_8 = cr_9_14 := cnt_loopR_step cr_9_13_eq crstep_9_14
theorem cr_9_15_eq : addCountBin18.loopR c_8 9 1 cpref_9_15 c_8 = cr_9_15 := cnt_loopR_step cr_9_14_eq crstep_9_15
theorem cr_9_16_eq : addCountBin18.loopR c_8 9 1 cpref_9_16 c_8 = cr_9_16 := cnt_loopR_step cr_9_15_eq crstep_9_16
theorem cr_9_17_eq : addCountBin18.loopR c_8 9 1 cpref_9_17 c_8 = cr_9_17 := cnt_loopR_step cr_9_16_eq crstep_9_17
theorem cr_9_18_eq : addCountBin18.loopR c_8 9 1 cpref_9_18 c_8 = cr_9_18 := cnt_loopR_step cr_9_17_eq crstep_9_18
theorem cr_9_19_eq : addCountBin18.loopR c_8 9 1 cpref_9_19 c_8 = cr_9_19 := cnt_loopR_step cr_9_18_eq crstep_9_19
theorem cr_9_20_eq : addCountBin18.loopR c_8 9 1 cpref_9_20 c_8 = cr_9_20 := cnt_loopR_step cr_9_19_eq crstep_9_20
theorem cr_9_21_eq : addCountBin18.loopR c_8 9 1 cpref_9_21 c_8 = cr_9_21 := cnt_loopR_step cr_9_20_eq crstep_9_21
theorem cr_9_22_eq : addCountBin18.loopR c_8 9 1 cpref_9_22 c_8 = cr_9_22 := cnt_loopR_step cr_9_21_eq crstep_9_22
theorem cr_9_23_eq : addCountBin18.loopR c_8 9 1 cpref_9_23 c_8 = cr_9_23 := cnt_loopR_step cr_9_22_eq crstep_9_23
theorem cr_9_24_eq : addCountBin18.loopR c_8 9 1 cpref_9_24 c_8 = cr_9_24 := cnt_loopR_step cr_9_23_eq crstep_9_24
theorem cr_9_25_eq : addCountBin18.loopR c_8 9 1 cpref_9_25 c_8 = cr_9_25 := cnt_loopR_step cr_9_24_eq crstep_9_25
theorem cr_9_26_eq : addCountBin18.loopR c_8 9 1 cpref_9_26 c_8 = cr_9_26 := cnt_loopR_step cr_9_25_eq crstep_9_26
theorem cr_9_27_eq : addCountBin18.loopR c_8 9 1 cpref_9_27 c_8 = cr_9_27 := cnt_loopR_step cr_9_26_eq crstep_9_27
theorem cr_9_28_eq : addCountBin18.loopR c_8 9 1 cpref_9_28 c_8 = cr_9_28 := cnt_loopR_step cr_9_27_eq crstep_9_28
theorem cr_9_29_eq : addCountBin18.loopR c_8 9 1 cpref_9_29 c_8 = cr_9_29 := cnt_loopR_step cr_9_28_eq crstep_9_29
theorem cr_9_30_eq : addCountBin18.loopR c_8 9 1 cpref_9_30 c_8 = cr_9_30 := cnt_loopR_step cr_9_29_eq crstep_9_30
theorem cr_9_31_eq : addCountBin18.loopR c_8 9 1 cpref_9_31 c_8 = cr_9_31 := cnt_loopR_step cr_9_30_eq crstep_9_31
theorem cr_9_32_eq : addCountBin18.loopR c_8 9 1 cpref_9_32 c_8 = cr_9_32 := cnt_loopR_step cr_9_31_eq crstep_9_32
theorem cr_9_33_eq : addCountBin18.loopR c_8 9 1 cpref_9_33 c_8 = c_9 := cnt_loopR_step cr_9_32_eq crstep_9_33
theorem c_9_eq : runCountDp18 (bins18For 1) 9 1962 = c_9 := runCountDp18_oneBin_of_loopR c_8_eq cnonempty_9 crmax_9 ccoeffs_9 cr_9_33_eq

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
