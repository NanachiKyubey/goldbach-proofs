import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S183
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S184
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S185
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S186
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S187
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S188
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S189
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S190
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S191
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S192
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S193
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S194
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S195
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S196
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S197
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S198
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S199
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S200
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S201
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S202
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S203
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S204
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S205
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S206
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S207
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S208
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S209
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S210
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S211
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S212
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S213
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S214
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S215
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S216
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S217
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S218
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S219
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S220
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S221
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S222
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S223
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S224
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S225
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S226
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S227
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S228
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S229
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S230

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem cr_12_0_eq : addCountBin18.loopR c_11 12 1 cpref_12_0 c_11 = cr_12_0 := crstep_12_0
theorem cr_12_1_eq : addCountBin18.loopR c_11 12 1 cpref_12_1 c_11 = cr_12_1 := cnt_loopR_step cr_12_0_eq crstep_12_1
theorem cr_12_2_eq : addCountBin18.loopR c_11 12 1 cpref_12_2 c_11 = cr_12_2 := cnt_loopR_step cr_12_1_eq crstep_12_2
theorem cr_12_3_eq : addCountBin18.loopR c_11 12 1 cpref_12_3 c_11 = cr_12_3 := cnt_loopR_step cr_12_2_eq crstep_12_3
theorem cr_12_4_eq : addCountBin18.loopR c_11 12 1 cpref_12_4 c_11 = cr_12_4 := cnt_loopR_step cr_12_3_eq crstep_12_4
theorem cr_12_5_eq : addCountBin18.loopR c_11 12 1 cpref_12_5 c_11 = cr_12_5 := cnt_loopR_step cr_12_4_eq crstep_12_5
theorem cr_12_6_eq : addCountBin18.loopR c_11 12 1 cpref_12_6 c_11 = cr_12_6 := cnt_loopR_step cr_12_5_eq crstep_12_6
theorem cr_12_7_eq : addCountBin18.loopR c_11 12 1 cpref_12_7 c_11 = cr_12_7 := cnt_loopR_step cr_12_6_eq crstep_12_7
theorem cr_12_8_eq : addCountBin18.loopR c_11 12 1 cpref_12_8 c_11 = cr_12_8 := cnt_loopR_step cr_12_7_eq crstep_12_8
theorem cr_12_9_eq : addCountBin18.loopR c_11 12 1 cpref_12_9 c_11 = cr_12_9 := cnt_loopR_step cr_12_8_eq crstep_12_9
theorem cr_12_10_eq : addCountBin18.loopR c_11 12 1 cpref_12_10 c_11 = cr_12_10 := cnt_loopR_step cr_12_9_eq crstep_12_10
theorem cr_12_11_eq : addCountBin18.loopR c_11 12 1 cpref_12_11 c_11 = cr_12_11 := cnt_loopR_step cr_12_10_eq crstep_12_11
theorem cr_12_12_eq : addCountBin18.loopR c_11 12 1 cpref_12_12 c_11 = cr_12_12 := cnt_loopR_step cr_12_11_eq crstep_12_12
theorem cr_12_13_eq : addCountBin18.loopR c_11 12 1 cpref_12_13 c_11 = cr_12_13 := cnt_loopR_step cr_12_12_eq crstep_12_13
theorem cr_12_14_eq : addCountBin18.loopR c_11 12 1 cpref_12_14 c_11 = cr_12_14 := cnt_loopR_step cr_12_13_eq crstep_12_14
theorem cr_12_15_eq : addCountBin18.loopR c_11 12 1 cpref_12_15 c_11 = cr_12_15 := cnt_loopR_step cr_12_14_eq crstep_12_15
theorem cr_12_16_eq : addCountBin18.loopR c_11 12 1 cpref_12_16 c_11 = cr_12_16 := cnt_loopR_step cr_12_15_eq crstep_12_16
theorem cr_12_17_eq : addCountBin18.loopR c_11 12 1 cpref_12_17 c_11 = cr_12_17 := cnt_loopR_step cr_12_16_eq crstep_12_17
theorem cr_12_18_eq : addCountBin18.loopR c_11 12 1 cpref_12_18 c_11 = cr_12_18 := cnt_loopR_step cr_12_17_eq crstep_12_18
theorem cr_12_19_eq : addCountBin18.loopR c_11 12 1 cpref_12_19 c_11 = cr_12_19 := cnt_loopR_step cr_12_18_eq crstep_12_19
theorem cr_12_20_eq : addCountBin18.loopR c_11 12 1 cpref_12_20 c_11 = cr_12_20 := cnt_loopR_step cr_12_19_eq crstep_12_20
theorem cr_12_21_eq : addCountBin18.loopR c_11 12 1 cpref_12_21 c_11 = cr_12_21 := cnt_loopR_step cr_12_20_eq crstep_12_21
theorem cr_12_22_eq : addCountBin18.loopR c_11 12 1 cpref_12_22 c_11 = cr_12_22 := cnt_loopR_step cr_12_21_eq crstep_12_22
theorem cr_12_23_eq : addCountBin18.loopR c_11 12 1 cpref_12_23 c_11 = cr_12_23 := cnt_loopR_step cr_12_22_eq crstep_12_23
theorem cr_12_24_eq : addCountBin18.loopR c_11 12 1 cpref_12_24 c_11 = c_12 := cnt_loopR_step cr_12_23_eq crstep_12_24
theorem c_12_eq : runCountDp18 (bins18For 1) 12 1962 = c_12 := runCountDp18_oneBin_of_loopR c_11_eq cnonempty_12 crmax_12 ccoeffs_12 cr_12_24_eq
theorem cr_13_0_eq : addCountBin18.loopR c_12 13 1 cpref_13_0 c_12 = cr_13_0 := crstep_13_0
theorem cr_13_1_eq : addCountBin18.loopR c_12 13 1 cpref_13_1 c_12 = cr_13_1 := cnt_loopR_step cr_13_0_eq crstep_13_1
theorem cr_13_2_eq : addCountBin18.loopR c_12 13 1 cpref_13_2 c_12 = cr_13_2 := cnt_loopR_step cr_13_1_eq crstep_13_2
theorem cr_13_3_eq : addCountBin18.loopR c_12 13 1 cpref_13_3 c_12 = cr_13_3 := cnt_loopR_step cr_13_2_eq crstep_13_3
theorem cr_13_4_eq : addCountBin18.loopR c_12 13 1 cpref_13_4 c_12 = cr_13_4 := cnt_loopR_step cr_13_3_eq crstep_13_4
theorem cr_13_5_eq : addCountBin18.loopR c_12 13 1 cpref_13_5 c_12 = cr_13_5 := cnt_loopR_step cr_13_4_eq crstep_13_5
theorem cr_13_6_eq : addCountBin18.loopR c_12 13 1 cpref_13_6 c_12 = cr_13_6 := cnt_loopR_step cr_13_5_eq crstep_13_6
theorem cr_13_7_eq : addCountBin18.loopR c_12 13 1 cpref_13_7 c_12 = cr_13_7 := cnt_loopR_step cr_13_6_eq crstep_13_7
theorem cr_13_8_eq : addCountBin18.loopR c_12 13 1 cpref_13_8 c_12 = cr_13_8 := cnt_loopR_step cr_13_7_eq crstep_13_8
theorem cr_13_9_eq : addCountBin18.loopR c_12 13 1 cpref_13_9 c_12 = cr_13_9 := cnt_loopR_step cr_13_8_eq crstep_13_9
theorem cr_13_10_eq : addCountBin18.loopR c_12 13 1 cpref_13_10 c_12 = cr_13_10 := cnt_loopR_step cr_13_9_eq crstep_13_10
theorem cr_13_11_eq : addCountBin18.loopR c_12 13 1 cpref_13_11 c_12 = cr_13_11 := cnt_loopR_step cr_13_10_eq crstep_13_11
theorem cr_13_12_eq : addCountBin18.loopR c_12 13 1 cpref_13_12 c_12 = cr_13_12 := cnt_loopR_step cr_13_11_eq crstep_13_12
theorem cr_13_13_eq : addCountBin18.loopR c_12 13 1 cpref_13_13 c_12 = cr_13_13 := cnt_loopR_step cr_13_12_eq crstep_13_13
theorem cr_13_14_eq : addCountBin18.loopR c_12 13 1 cpref_13_14 c_12 = cr_13_14 := cnt_loopR_step cr_13_13_eq crstep_13_14
theorem cr_13_15_eq : addCountBin18.loopR c_12 13 1 cpref_13_15 c_12 = cr_13_15 := cnt_loopR_step cr_13_14_eq crstep_13_15
theorem cr_13_16_eq : addCountBin18.loopR c_12 13 1 cpref_13_16 c_12 = cr_13_16 := cnt_loopR_step cr_13_15_eq crstep_13_16
theorem cr_13_17_eq : addCountBin18.loopR c_12 13 1 cpref_13_17 c_12 = cr_13_17 := cnt_loopR_step cr_13_16_eq crstep_13_17
theorem cr_13_18_eq : addCountBin18.loopR c_12 13 1 cpref_13_18 c_12 = cr_13_18 := cnt_loopR_step cr_13_17_eq crstep_13_18
theorem cr_13_19_eq : addCountBin18.loopR c_12 13 1 cpref_13_19 c_12 = cr_13_19 := cnt_loopR_step cr_13_18_eq crstep_13_19
theorem cr_13_20_eq : addCountBin18.loopR c_12 13 1 cpref_13_20 c_12 = cr_13_20 := cnt_loopR_step cr_13_19_eq crstep_13_20
theorem cr_13_21_eq : addCountBin18.loopR c_12 13 1 cpref_13_21 c_12 = cr_13_21 := cnt_loopR_step cr_13_20_eq crstep_13_21
theorem cr_13_22_eq : addCountBin18.loopR c_12 13 1 cpref_13_22 c_12 = c_13 := cnt_loopR_step cr_13_21_eq crstep_13_22
theorem c_13_eq : runCountDp18 (bins18For 1) 13 1962 = c_13 := runCountDp18_oneBin_of_loopR c_12_eq cnonempty_13 crmax_13 ccoeffs_13 cr_13_22_eq

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
