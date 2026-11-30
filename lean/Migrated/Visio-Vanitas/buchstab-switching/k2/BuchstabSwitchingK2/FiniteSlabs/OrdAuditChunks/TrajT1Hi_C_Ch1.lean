import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S53
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S54
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S55
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S56
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S57
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S58
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S59
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S60
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S61
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S62
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S63
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S64
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S65
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S66
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S67
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S68
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S69
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S70
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S71
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S72
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S73
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S74
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S75
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S76
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S77
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S78
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S79
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S80
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S81
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S82
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S83
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S84
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S85
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S86
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S87
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S88
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S89
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S90

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem cr_8_0_eq : addCountBin18.loopR c_7 8 1 cpref_8_0 c_7 = cr_8_0 := crstep_8_0
theorem cr_8_1_eq : addCountBin18.loopR c_7 8 1 cpref_8_1 c_7 = cr_8_1 := cnt_loopR_step cr_8_0_eq crstep_8_1
theorem cr_8_2_eq : addCountBin18.loopR c_7 8 1 cpref_8_2 c_7 = cr_8_2 := cnt_loopR_step cr_8_1_eq crstep_8_2
theorem cr_8_3_eq : addCountBin18.loopR c_7 8 1 cpref_8_3 c_7 = cr_8_3 := cnt_loopR_step cr_8_2_eq crstep_8_3
theorem cr_8_4_eq : addCountBin18.loopR c_7 8 1 cpref_8_4 c_7 = cr_8_4 := cnt_loopR_step cr_8_3_eq crstep_8_4
theorem cr_8_5_eq : addCountBin18.loopR c_7 8 1 cpref_8_5 c_7 = cr_8_5 := cnt_loopR_step cr_8_4_eq crstep_8_5
theorem cr_8_6_eq : addCountBin18.loopR c_7 8 1 cpref_8_6 c_7 = cr_8_6 := cnt_loopR_step cr_8_5_eq crstep_8_6
theorem cr_8_7_eq : addCountBin18.loopR c_7 8 1 cpref_8_7 c_7 = cr_8_7 := cnt_loopR_step cr_8_6_eq crstep_8_7
theorem cr_8_8_eq : addCountBin18.loopR c_7 8 1 cpref_8_8 c_7 = cr_8_8 := cnt_loopR_step cr_8_7_eq crstep_8_8
theorem cr_8_9_eq : addCountBin18.loopR c_7 8 1 cpref_8_9 c_7 = cr_8_9 := cnt_loopR_step cr_8_8_eq crstep_8_9
theorem cr_8_10_eq : addCountBin18.loopR c_7 8 1 cpref_8_10 c_7 = cr_8_10 := cnt_loopR_step cr_8_9_eq crstep_8_10
theorem cr_8_11_eq : addCountBin18.loopR c_7 8 1 cpref_8_11 c_7 = cr_8_11 := cnt_loopR_step cr_8_10_eq crstep_8_11
theorem cr_8_12_eq : addCountBin18.loopR c_7 8 1 cpref_8_12 c_7 = cr_8_12 := cnt_loopR_step cr_8_11_eq crstep_8_12
theorem cr_8_13_eq : addCountBin18.loopR c_7 8 1 cpref_8_13 c_7 = cr_8_13 := cnt_loopR_step cr_8_12_eq crstep_8_13
theorem cr_8_14_eq : addCountBin18.loopR c_7 8 1 cpref_8_14 c_7 = cr_8_14 := cnt_loopR_step cr_8_13_eq crstep_8_14
theorem cr_8_15_eq : addCountBin18.loopR c_7 8 1 cpref_8_15 c_7 = cr_8_15 := cnt_loopR_step cr_8_14_eq crstep_8_15
theorem cr_8_16_eq : addCountBin18.loopR c_7 8 1 cpref_8_16 c_7 = cr_8_16 := cnt_loopR_step cr_8_15_eq crstep_8_16
theorem cr_8_17_eq : addCountBin18.loopR c_7 8 1 cpref_8_17 c_7 = cr_8_17 := cnt_loopR_step cr_8_16_eq crstep_8_17
theorem cr_8_18_eq : addCountBin18.loopR c_7 8 1 cpref_8_18 c_7 = cr_8_18 := cnt_loopR_step cr_8_17_eq crstep_8_18
theorem cr_8_19_eq : addCountBin18.loopR c_7 8 1 cpref_8_19 c_7 = cr_8_19 := cnt_loopR_step cr_8_18_eq crstep_8_19
theorem cr_8_20_eq : addCountBin18.loopR c_7 8 1 cpref_8_20 c_7 = cr_8_20 := cnt_loopR_step cr_8_19_eq crstep_8_20
theorem cr_8_21_eq : addCountBin18.loopR c_7 8 1 cpref_8_21 c_7 = cr_8_21 := cnt_loopR_step cr_8_20_eq crstep_8_21
theorem cr_8_22_eq : addCountBin18.loopR c_7 8 1 cpref_8_22 c_7 = cr_8_22 := cnt_loopR_step cr_8_21_eq crstep_8_22
theorem cr_8_23_eq : addCountBin18.loopR c_7 8 1 cpref_8_23 c_7 = cr_8_23 := cnt_loopR_step cr_8_22_eq crstep_8_23
theorem cr_8_24_eq : addCountBin18.loopR c_7 8 1 cpref_8_24 c_7 = cr_8_24 := cnt_loopR_step cr_8_23_eq crstep_8_24
theorem cr_8_25_eq : addCountBin18.loopR c_7 8 1 cpref_8_25 c_7 = cr_8_25 := cnt_loopR_step cr_8_24_eq crstep_8_25
theorem cr_8_26_eq : addCountBin18.loopR c_7 8 1 cpref_8_26 c_7 = cr_8_26 := cnt_loopR_step cr_8_25_eq crstep_8_26
theorem cr_8_27_eq : addCountBin18.loopR c_7 8 1 cpref_8_27 c_7 = cr_8_27 := cnt_loopR_step cr_8_26_eq crstep_8_27
theorem cr_8_28_eq : addCountBin18.loopR c_7 8 1 cpref_8_28 c_7 = cr_8_28 := cnt_loopR_step cr_8_27_eq crstep_8_28
theorem cr_8_29_eq : addCountBin18.loopR c_7 8 1 cpref_8_29 c_7 = cr_8_29 := cnt_loopR_step cr_8_28_eq crstep_8_29
theorem cr_8_30_eq : addCountBin18.loopR c_7 8 1 cpref_8_30 c_7 = cr_8_30 := cnt_loopR_step cr_8_29_eq crstep_8_30
theorem cr_8_31_eq : addCountBin18.loopR c_7 8 1 cpref_8_31 c_7 = cr_8_31 := cnt_loopR_step cr_8_30_eq crstep_8_31
theorem cr_8_32_eq : addCountBin18.loopR c_7 8 1 cpref_8_32 c_7 = cr_8_32 := cnt_loopR_step cr_8_31_eq crstep_8_32
theorem cr_8_33_eq : addCountBin18.loopR c_7 8 1 cpref_8_33 c_7 = cr_8_33 := cnt_loopR_step cr_8_32_eq crstep_8_33
theorem cr_8_34_eq : addCountBin18.loopR c_7 8 1 cpref_8_34 c_7 = cr_8_34 := cnt_loopR_step cr_8_33_eq crstep_8_34
theorem cr_8_35_eq : addCountBin18.loopR c_7 8 1 cpref_8_35 c_7 = cr_8_35 := cnt_loopR_step cr_8_34_eq crstep_8_35
theorem cr_8_36_eq : addCountBin18.loopR c_7 8 1 cpref_8_36 c_7 = cr_8_36 := cnt_loopR_step cr_8_35_eq crstep_8_36
theorem cr_8_37_eq : addCountBin18.loopR c_7 8 1 cpref_8_37 c_7 = c_8 := cnt_loopR_step cr_8_36_eq crstep_8_37
theorem c_8_eq : runCountDp18 (bins18For 1) 8 1962 = c_8 := runCountDp18_oneBin_of_loopR c_7_eq cnonempty_8 crmax_8 ccoeffs_8 cr_8_37_eq

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
