import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S233
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S234
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S235
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S236
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S237
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S238
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S239
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S240
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S241
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S242
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S243
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S244
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S245
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S246
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S247
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S248
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S249
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S250
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S251
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S252
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S253
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S254
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S255
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S256
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S257
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S258
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S259
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S260
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S261
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S262
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S263
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S264
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S265
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S266
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S267
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S268
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S269
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S270
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S271
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S272
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S273

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_11_0_eq : addGapBin18.loopR g_10 11 1 gpref_11_0 g_10 = gr_11_0 := grstep_11_0
theorem gr_11_1_eq : addGapBin18.loopR g_10 11 1 gpref_11_1 g_10 = gr_11_1 := gap_loopR_step gr_11_0_eq grstep_11_1
theorem gr_11_2_eq : addGapBin18.loopR g_10 11 1 gpref_11_2 g_10 = gr_11_2 := gap_loopR_step gr_11_1_eq grstep_11_2
theorem gr_11_3_eq : addGapBin18.loopR g_10 11 1 gpref_11_3 g_10 = gr_11_3 := gap_loopR_step gr_11_2_eq grstep_11_3
theorem gr_11_4_eq : addGapBin18.loopR g_10 11 1 gpref_11_4 g_10 = gr_11_4 := gap_loopR_step gr_11_3_eq grstep_11_4
theorem gr_11_5_eq : addGapBin18.loopR g_10 11 1 gpref_11_5 g_10 = gr_11_5 := gap_loopR_step gr_11_4_eq grstep_11_5
theorem gr_11_6_eq : addGapBin18.loopR g_10 11 1 gpref_11_6 g_10 = gr_11_6 := gap_loopR_step gr_11_5_eq grstep_11_6
theorem gr_11_7_eq : addGapBin18.loopR g_10 11 1 gpref_11_7 g_10 = gr_11_7 := gap_loopR_step gr_11_6_eq grstep_11_7
theorem gr_11_8_eq : addGapBin18.loopR g_10 11 1 gpref_11_8 g_10 = gr_11_8 := gap_loopR_step gr_11_7_eq grstep_11_8
theorem gr_11_9_eq : addGapBin18.loopR g_10 11 1 gpref_11_9 g_10 = gr_11_9 := gap_loopR_step gr_11_8_eq grstep_11_9
theorem gr_11_10_eq : addGapBin18.loopR g_10 11 1 gpref_11_10 g_10 = gr_11_10 := gap_loopR_step gr_11_9_eq grstep_11_10
theorem gr_11_11_eq : addGapBin18.loopR g_10 11 1 gpref_11_11 g_10 = gr_11_11 := gap_loopR_step gr_11_10_eq grstep_11_11
theorem gr_11_12_eq : addGapBin18.loopR g_10 11 1 gpref_11_12 g_10 = gr_11_12 := gap_loopR_step gr_11_11_eq grstep_11_12
theorem gr_11_13_eq : addGapBin18.loopR g_10 11 1 gpref_11_13 g_10 = gr_11_13 := gap_loopR_step gr_11_12_eq grstep_11_13
theorem gr_11_14_eq : addGapBin18.loopR g_10 11 1 gpref_11_14 g_10 = gr_11_14 := gap_loopR_step gr_11_13_eq grstep_11_14
theorem gr_11_15_eq : addGapBin18.loopR g_10 11 1 gpref_11_15 g_10 = gr_11_15 := gap_loopR_step gr_11_14_eq grstep_11_15
theorem gr_11_16_eq : addGapBin18.loopR g_10 11 1 gpref_11_16 g_10 = gr_11_16 := gap_loopR_step gr_11_15_eq grstep_11_16
theorem gr_11_17_eq : addGapBin18.loopR g_10 11 1 gpref_11_17 g_10 = gr_11_17 := gap_loopR_step gr_11_16_eq grstep_11_17
theorem gr_11_18_eq : addGapBin18.loopR g_10 11 1 gpref_11_18 g_10 = gr_11_18 := gap_loopR_step gr_11_17_eq grstep_11_18
theorem gr_11_19_eq : addGapBin18.loopR g_10 11 1 gpref_11_19 g_10 = gr_11_19 := gap_loopR_step gr_11_18_eq grstep_11_19
theorem gr_11_20_eq : addGapBin18.loopR g_10 11 1 gpref_11_20 g_10 = gr_11_20 := gap_loopR_step gr_11_19_eq grstep_11_20
theorem gr_11_21_eq : addGapBin18.loopR g_10 11 1 gpref_11_21 g_10 = gr_11_21 := gap_loopR_step gr_11_20_eq grstep_11_21
theorem gr_11_22_eq : addGapBin18.loopR g_10 11 1 gpref_11_22 g_10 = gr_11_22 := gap_loopR_step gr_11_21_eq grstep_11_22
theorem gr_11_23_eq : addGapBin18.loopR g_10 11 1 gpref_11_23 g_10 = gr_11_23 := gap_loopR_step gr_11_22_eq grstep_11_23
theorem gr_11_24_eq : addGapBin18.loopR g_10 11 1 gpref_11_24 g_10 = gr_11_24 := gap_loopR_step gr_11_23_eq grstep_11_24
theorem gr_11_25_eq : addGapBin18.loopR g_10 11 1 gpref_11_25 g_10 = gr_11_25 := gap_loopR_step gr_11_24_eq grstep_11_25
theorem gr_11_26_eq : addGapBin18.loopR g_10 11 1 gpref_11_26 g_10 = gr_11_26 := gap_loopR_step gr_11_25_eq grstep_11_26
theorem gr_11_27_eq : addGapBin18.loopR g_10 11 1 gpref_11_27 g_10 = gr_11_27 := gap_loopR_step gr_11_26_eq grstep_11_27
theorem gr_11_28_eq : addGapBin18.loopR g_10 11 1 gpref_11_28 g_10 = gr_11_28 := gap_loopR_step gr_11_27_eq grstep_11_28
theorem gr_11_29_eq : addGapBin18.loopR g_10 11 1 gpref_11_29 g_10 = gr_11_29 := gap_loopR_step gr_11_28_eq grstep_11_29
theorem gr_11_30_eq : addGapBin18.loopR g_10 11 1 gpref_11_30 g_10 = gr_11_30 := gap_loopR_step gr_11_29_eq grstep_11_30
theorem gr_11_31_eq : addGapBin18.loopR g_10 11 1 gpref_11_31 g_10 = gr_11_31 := gap_loopR_step gr_11_30_eq grstep_11_31
theorem gr_11_32_eq : addGapBin18.loopR g_10 11 1 gpref_11_32 g_10 = gr_11_32 := gap_loopR_step gr_11_31_eq grstep_11_32
theorem gr_11_33_eq : addGapBin18.loopR g_10 11 1 gpref_11_33 g_10 = gr_11_33 := gap_loopR_step gr_11_32_eq grstep_11_33
theorem gr_11_34_eq : addGapBin18.loopR g_10 11 1 gpref_11_34 g_10 = gr_11_34 := gap_loopR_step gr_11_33_eq grstep_11_34
theorem gr_11_35_eq : addGapBin18.loopR g_10 11 1 gpref_11_35 g_10 = gr_11_35 := gap_loopR_step gr_11_34_eq grstep_11_35
theorem gr_11_36_eq : addGapBin18.loopR g_10 11 1 gpref_11_36 g_10 = gr_11_36 := gap_loopR_step gr_11_35_eq grstep_11_36
theorem gr_11_37_eq : addGapBin18.loopR g_10 11 1 gpref_11_37 g_10 = gr_11_37 := gap_loopR_step gr_11_36_eq grstep_11_37
theorem gr_11_38_eq : addGapBin18.loopR g_10 11 1 gpref_11_38 g_10 = gr_11_38 := gap_loopR_step gr_11_37_eq grstep_11_38
theorem gr_11_39_eq : addGapBin18.loopR g_10 11 1 gpref_11_39 g_10 = gr_11_39 := gap_loopR_step gr_11_38_eq grstep_11_39
theorem gr_11_40_eq : addGapBin18.loopR g_10 11 1 gpref_11_40 g_10 = gr_11_40 := gap_loopR_step gr_11_39_eq grstep_11_40
theorem g_11_eq : runGapDp18 (bins18For 1) 11 1962 = g_11 := runGapDp18_oneBin_of_loopR g_10_eq gnonempty_11 gactive_11 gsurv_11 gcoeffs_11 gr_11_40_eq gfin_11

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
