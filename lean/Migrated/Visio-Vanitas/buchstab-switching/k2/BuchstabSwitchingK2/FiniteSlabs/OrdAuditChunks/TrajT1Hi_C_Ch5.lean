import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S231
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S232
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S233
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S234
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S235
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S236
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S237
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S238
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S239
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S240
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S241
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S242
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S243
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S244
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S245
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S246
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S247
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S248
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S249
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S250
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S251
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S252
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S253
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S254
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S255
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S256
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S257
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S258
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S259
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S260
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S261
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S262
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S263
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S264
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S265
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S266
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S267
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S268
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S269
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S270
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S271
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_S272

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem cr_14_0_eq : addCountBin18.loopR c_13 14 1 cpref_14_0 c_13 = cr_14_0 := crstep_14_0
theorem cr_14_1_eq : addCountBin18.loopR c_13 14 1 cpref_14_1 c_13 = cr_14_1 := cnt_loopR_step cr_14_0_eq crstep_14_1
theorem cr_14_2_eq : addCountBin18.loopR c_13 14 1 cpref_14_2 c_13 = cr_14_2 := cnt_loopR_step cr_14_1_eq crstep_14_2
theorem cr_14_3_eq : addCountBin18.loopR c_13 14 1 cpref_14_3 c_13 = cr_14_3 := cnt_loopR_step cr_14_2_eq crstep_14_3
theorem cr_14_4_eq : addCountBin18.loopR c_13 14 1 cpref_14_4 c_13 = cr_14_4 := cnt_loopR_step cr_14_3_eq crstep_14_4
theorem cr_14_5_eq : addCountBin18.loopR c_13 14 1 cpref_14_5 c_13 = cr_14_5 := cnt_loopR_step cr_14_4_eq crstep_14_5
theorem cr_14_6_eq : addCountBin18.loopR c_13 14 1 cpref_14_6 c_13 = cr_14_6 := cnt_loopR_step cr_14_5_eq crstep_14_6
theorem cr_14_7_eq : addCountBin18.loopR c_13 14 1 cpref_14_7 c_13 = cr_14_7 := cnt_loopR_step cr_14_6_eq crstep_14_7
theorem cr_14_8_eq : addCountBin18.loopR c_13 14 1 cpref_14_8 c_13 = cr_14_8 := cnt_loopR_step cr_14_7_eq crstep_14_8
theorem cr_14_9_eq : addCountBin18.loopR c_13 14 1 cpref_14_9 c_13 = cr_14_9 := cnt_loopR_step cr_14_8_eq crstep_14_9
theorem cr_14_10_eq : addCountBin18.loopR c_13 14 1 cpref_14_10 c_13 = cr_14_10 := cnt_loopR_step cr_14_9_eq crstep_14_10
theorem cr_14_11_eq : addCountBin18.loopR c_13 14 1 cpref_14_11 c_13 = cr_14_11 := cnt_loopR_step cr_14_10_eq crstep_14_11
theorem cr_14_12_eq : addCountBin18.loopR c_13 14 1 cpref_14_12 c_13 = cr_14_12 := cnt_loopR_step cr_14_11_eq crstep_14_12
theorem cr_14_13_eq : addCountBin18.loopR c_13 14 1 cpref_14_13 c_13 = cr_14_13 := cnt_loopR_step cr_14_12_eq crstep_14_13
theorem cr_14_14_eq : addCountBin18.loopR c_13 14 1 cpref_14_14 c_13 = cr_14_14 := cnt_loopR_step cr_14_13_eq crstep_14_14
theorem cr_14_15_eq : addCountBin18.loopR c_13 14 1 cpref_14_15 c_13 = cr_14_15 := cnt_loopR_step cr_14_14_eq crstep_14_15
theorem cr_14_16_eq : addCountBin18.loopR c_13 14 1 cpref_14_16 c_13 = cr_14_16 := cnt_loopR_step cr_14_15_eq crstep_14_16
theorem cr_14_17_eq : addCountBin18.loopR c_13 14 1 cpref_14_17 c_13 = cr_14_17 := cnt_loopR_step cr_14_16_eq crstep_14_17
theorem cr_14_18_eq : addCountBin18.loopR c_13 14 1 cpref_14_18 c_13 = cr_14_18 := cnt_loopR_step cr_14_17_eq crstep_14_18
theorem cr_14_19_eq : addCountBin18.loopR c_13 14 1 cpref_14_19 c_13 = cr_14_19 := cnt_loopR_step cr_14_18_eq crstep_14_19
theorem cr_14_20_eq : addCountBin18.loopR c_13 14 1 cpref_14_20 c_13 = cr_14_20 := cnt_loopR_step cr_14_19_eq crstep_14_20
theorem cr_14_21_eq : addCountBin18.loopR c_13 14 1 cpref_14_21 c_13 = c_14 := cnt_loopR_step cr_14_20_eq crstep_14_21
theorem c_14_eq : runCountDp18 (bins18For 1) 14 1962 = c_14 := runCountDp18_oneBin_of_loopR c_13_eq cnonempty_14 crmax_14 ccoeffs_14 cr_14_21_eq
theorem cr_15_0_eq : addCountBin18.loopR c_14 15 1 cpref_15_0 c_14 = cr_15_0 := crstep_15_0
theorem cr_15_1_eq : addCountBin18.loopR c_14 15 1 cpref_15_1 c_14 = cr_15_1 := cnt_loopR_step cr_15_0_eq crstep_15_1
theorem cr_15_2_eq : addCountBin18.loopR c_14 15 1 cpref_15_2 c_14 = cr_15_2 := cnt_loopR_step cr_15_1_eq crstep_15_2
theorem cr_15_3_eq : addCountBin18.loopR c_14 15 1 cpref_15_3 c_14 = cr_15_3 := cnt_loopR_step cr_15_2_eq crstep_15_3
theorem cr_15_4_eq : addCountBin18.loopR c_14 15 1 cpref_15_4 c_14 = cr_15_4 := cnt_loopR_step cr_15_3_eq crstep_15_4
theorem cr_15_5_eq : addCountBin18.loopR c_14 15 1 cpref_15_5 c_14 = cr_15_5 := cnt_loopR_step cr_15_4_eq crstep_15_5
theorem cr_15_6_eq : addCountBin18.loopR c_14 15 1 cpref_15_6 c_14 = cr_15_6 := cnt_loopR_step cr_15_5_eq crstep_15_6
theorem cr_15_7_eq : addCountBin18.loopR c_14 15 1 cpref_15_7 c_14 = cr_15_7 := cnt_loopR_step cr_15_6_eq crstep_15_7
theorem cr_15_8_eq : addCountBin18.loopR c_14 15 1 cpref_15_8 c_14 = cr_15_8 := cnt_loopR_step cr_15_7_eq crstep_15_8
theorem cr_15_9_eq : addCountBin18.loopR c_14 15 1 cpref_15_9 c_14 = cr_15_9 := cnt_loopR_step cr_15_8_eq crstep_15_9
theorem cr_15_10_eq : addCountBin18.loopR c_14 15 1 cpref_15_10 c_14 = cr_15_10 := cnt_loopR_step cr_15_9_eq crstep_15_10
theorem cr_15_11_eq : addCountBin18.loopR c_14 15 1 cpref_15_11 c_14 = cr_15_11 := cnt_loopR_step cr_15_10_eq crstep_15_11
theorem cr_15_12_eq : addCountBin18.loopR c_14 15 1 cpref_15_12 c_14 = cr_15_12 := cnt_loopR_step cr_15_11_eq crstep_15_12
theorem cr_15_13_eq : addCountBin18.loopR c_14 15 1 cpref_15_13 c_14 = cr_15_13 := cnt_loopR_step cr_15_12_eq crstep_15_13
theorem cr_15_14_eq : addCountBin18.loopR c_14 15 1 cpref_15_14 c_14 = cr_15_14 := cnt_loopR_step cr_15_13_eq crstep_15_14
theorem cr_15_15_eq : addCountBin18.loopR c_14 15 1 cpref_15_15 c_14 = cr_15_15 := cnt_loopR_step cr_15_14_eq crstep_15_15
theorem cr_15_16_eq : addCountBin18.loopR c_14 15 1 cpref_15_16 c_14 = cr_15_16 := cnt_loopR_step cr_15_15_eq crstep_15_16
theorem cr_15_17_eq : addCountBin18.loopR c_14 15 1 cpref_15_17 c_14 = cr_15_17 := cnt_loopR_step cr_15_16_eq crstep_15_17
theorem cr_15_18_eq : addCountBin18.loopR c_14 15 1 cpref_15_18 c_14 = cr_15_18 := cnt_loopR_step cr_15_17_eq crstep_15_18
theorem cr_15_19_eq : addCountBin18.loopR c_14 15 1 cpref_15_19 c_14 = c_15 := cnt_loopR_step cr_15_18_eq crstep_15_19
theorem c_15_eq : runCountDp18 (bins18For 1) 15 1962 = c_15 := runCountDp18_oneBin_of_loopR c_14_eq cnonempty_15 crmax_15 ccoeffs_15 cr_15_19_eq

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
