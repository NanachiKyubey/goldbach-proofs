import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S188
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S189
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S190
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S191
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S192
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S193
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S194
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S195
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S196
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S197
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S198
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S199
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S200
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S201
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S202
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S203
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S204
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S205
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S206
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S207
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S208
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S209
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S210
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S211
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S212
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S213
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S214
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S215
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S216
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S217
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S218
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S219
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S220
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S221
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S222
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S223
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S224
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S225
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S226
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S227
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S228
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S229
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S230
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S231
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S232

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_10_0_eq : addGapBin18.loopR g_9 10 1 gpref_10_0 g_9 = gr_10_0 := grstep_10_0
theorem gr_10_1_eq : addGapBin18.loopR g_9 10 1 gpref_10_1 g_9 = gr_10_1 := gap_loopR_step gr_10_0_eq grstep_10_1
theorem gr_10_2_eq : addGapBin18.loopR g_9 10 1 gpref_10_2 g_9 = gr_10_2 := gap_loopR_step gr_10_1_eq grstep_10_2
theorem gr_10_3_eq : addGapBin18.loopR g_9 10 1 gpref_10_3 g_9 = gr_10_3 := gap_loopR_step gr_10_2_eq grstep_10_3
theorem gr_10_4_eq : addGapBin18.loopR g_9 10 1 gpref_10_4 g_9 = gr_10_4 := gap_loopR_step gr_10_3_eq grstep_10_4
theorem gr_10_5_eq : addGapBin18.loopR g_9 10 1 gpref_10_5 g_9 = gr_10_5 := gap_loopR_step gr_10_4_eq grstep_10_5
theorem gr_10_6_eq : addGapBin18.loopR g_9 10 1 gpref_10_6 g_9 = gr_10_6 := gap_loopR_step gr_10_5_eq grstep_10_6
theorem gr_10_7_eq : addGapBin18.loopR g_9 10 1 gpref_10_7 g_9 = gr_10_7 := gap_loopR_step gr_10_6_eq grstep_10_7
theorem gr_10_8_eq : addGapBin18.loopR g_9 10 1 gpref_10_8 g_9 = gr_10_8 := gap_loopR_step gr_10_7_eq grstep_10_8
theorem gr_10_9_eq : addGapBin18.loopR g_9 10 1 gpref_10_9 g_9 = gr_10_9 := gap_loopR_step gr_10_8_eq grstep_10_9
theorem gr_10_10_eq : addGapBin18.loopR g_9 10 1 gpref_10_10 g_9 = gr_10_10 := gap_loopR_step gr_10_9_eq grstep_10_10
theorem gr_10_11_eq : addGapBin18.loopR g_9 10 1 gpref_10_11 g_9 = gr_10_11 := gap_loopR_step gr_10_10_eq grstep_10_11
theorem gr_10_12_eq : addGapBin18.loopR g_9 10 1 gpref_10_12 g_9 = gr_10_12 := gap_loopR_step gr_10_11_eq grstep_10_12
theorem gr_10_13_eq : addGapBin18.loopR g_9 10 1 gpref_10_13 g_9 = gr_10_13 := gap_loopR_step gr_10_12_eq grstep_10_13
theorem gr_10_14_eq : addGapBin18.loopR g_9 10 1 gpref_10_14 g_9 = gr_10_14 := gap_loopR_step gr_10_13_eq grstep_10_14
theorem gr_10_15_eq : addGapBin18.loopR g_9 10 1 gpref_10_15 g_9 = gr_10_15 := gap_loopR_step gr_10_14_eq grstep_10_15
theorem gr_10_16_eq : addGapBin18.loopR g_9 10 1 gpref_10_16 g_9 = gr_10_16 := gap_loopR_step gr_10_15_eq grstep_10_16
theorem gr_10_17_eq : addGapBin18.loopR g_9 10 1 gpref_10_17 g_9 = gr_10_17 := gap_loopR_step gr_10_16_eq grstep_10_17
theorem gr_10_18_eq : addGapBin18.loopR g_9 10 1 gpref_10_18 g_9 = gr_10_18 := gap_loopR_step gr_10_17_eq grstep_10_18
theorem gr_10_19_eq : addGapBin18.loopR g_9 10 1 gpref_10_19 g_9 = gr_10_19 := gap_loopR_step gr_10_18_eq grstep_10_19
theorem gr_10_20_eq : addGapBin18.loopR g_9 10 1 gpref_10_20 g_9 = gr_10_20 := gap_loopR_step gr_10_19_eq grstep_10_20
theorem gr_10_21_eq : addGapBin18.loopR g_9 10 1 gpref_10_21 g_9 = gr_10_21 := gap_loopR_step gr_10_20_eq grstep_10_21
theorem gr_10_22_eq : addGapBin18.loopR g_9 10 1 gpref_10_22 g_9 = gr_10_22 := gap_loopR_step gr_10_21_eq grstep_10_22
theorem gr_10_23_eq : addGapBin18.loopR g_9 10 1 gpref_10_23 g_9 = gr_10_23 := gap_loopR_step gr_10_22_eq grstep_10_23
theorem gr_10_24_eq : addGapBin18.loopR g_9 10 1 gpref_10_24 g_9 = gr_10_24 := gap_loopR_step gr_10_23_eq grstep_10_24
theorem gr_10_25_eq : addGapBin18.loopR g_9 10 1 gpref_10_25 g_9 = gr_10_25 := gap_loopR_step gr_10_24_eq grstep_10_25
theorem gr_10_26_eq : addGapBin18.loopR g_9 10 1 gpref_10_26 g_9 = gr_10_26 := gap_loopR_step gr_10_25_eq grstep_10_26
theorem gr_10_27_eq : addGapBin18.loopR g_9 10 1 gpref_10_27 g_9 = gr_10_27 := gap_loopR_step gr_10_26_eq grstep_10_27
theorem gr_10_28_eq : addGapBin18.loopR g_9 10 1 gpref_10_28 g_9 = gr_10_28 := gap_loopR_step gr_10_27_eq grstep_10_28
theorem gr_10_29_eq : addGapBin18.loopR g_9 10 1 gpref_10_29 g_9 = gr_10_29 := gap_loopR_step gr_10_28_eq grstep_10_29
theorem gr_10_30_eq : addGapBin18.loopR g_9 10 1 gpref_10_30 g_9 = gr_10_30 := gap_loopR_step gr_10_29_eq grstep_10_30
theorem gr_10_31_eq : addGapBin18.loopR g_9 10 1 gpref_10_31 g_9 = gr_10_31 := gap_loopR_step gr_10_30_eq grstep_10_31
theorem gr_10_32_eq : addGapBin18.loopR g_9 10 1 gpref_10_32 g_9 = gr_10_32 := gap_loopR_step gr_10_31_eq grstep_10_32
theorem gr_10_33_eq : addGapBin18.loopR g_9 10 1 gpref_10_33 g_9 = gr_10_33 := gap_loopR_step gr_10_32_eq grstep_10_33
theorem gr_10_34_eq : addGapBin18.loopR g_9 10 1 gpref_10_34 g_9 = gr_10_34 := gap_loopR_step gr_10_33_eq grstep_10_34
theorem gr_10_35_eq : addGapBin18.loopR g_9 10 1 gpref_10_35 g_9 = gr_10_35 := gap_loopR_step gr_10_34_eq grstep_10_35
theorem gr_10_36_eq : addGapBin18.loopR g_9 10 1 gpref_10_36 g_9 = gr_10_36 := gap_loopR_step gr_10_35_eq grstep_10_36
theorem gr_10_37_eq : addGapBin18.loopR g_9 10 1 gpref_10_37 g_9 = gr_10_37 := gap_loopR_step gr_10_36_eq grstep_10_37
theorem gr_10_38_eq : addGapBin18.loopR g_9 10 1 gpref_10_38 g_9 = gr_10_38 := gap_loopR_step gr_10_37_eq grstep_10_38
theorem gr_10_39_eq : addGapBin18.loopR g_9 10 1 gpref_10_39 g_9 = gr_10_39 := gap_loopR_step gr_10_38_eq grstep_10_39
theorem gr_10_40_eq : addGapBin18.loopR g_9 10 1 gpref_10_40 g_9 = gr_10_40 := gap_loopR_step gr_10_39_eq grstep_10_40
theorem gr_10_41_eq : addGapBin18.loopR g_9 10 1 gpref_10_41 g_9 = gr_10_41 := gap_loopR_step gr_10_40_eq grstep_10_41
theorem gr_10_42_eq : addGapBin18.loopR g_9 10 1 gpref_10_42 g_9 = gr_10_42 := gap_loopR_step gr_10_41_eq grstep_10_42
theorem gr_10_43_eq : addGapBin18.loopR g_9 10 1 gpref_10_43 g_9 = gr_10_43 := gap_loopR_step gr_10_42_eq grstep_10_43
theorem gr_10_44_eq : addGapBin18.loopR g_9 10 1 gpref_10_44 g_9 = gr_10_44 := gap_loopR_step gr_10_43_eq grstep_10_44
theorem g_10_eq : runGapDp18 (bins18For 1) 10 1962 = g_10 := runGapDp18_oneBin_of_loopR g_9_eq gnonempty_10 gactive_10 gsurv_10 gcoeffs_10 gr_10_44_eq gfin_10

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
