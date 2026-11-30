import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S274
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S275
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S276
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S277
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S278
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S279
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S280
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S281
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S282
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S283
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S284
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S285
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S286
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S287
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S288
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S289
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S290
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S291
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S292
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S293
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S294
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S295
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S296
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S297
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S298
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S299
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S300
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S301
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S302
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S303
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S304
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S305
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S306
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S307
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S308
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S309
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S310

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_12_0_eq : addGapBin18.loopR g_11 12 1 gpref_12_0 g_11 = gr_12_0 := grstep_12_0
theorem gr_12_1_eq : addGapBin18.loopR g_11 12 1 gpref_12_1 g_11 = gr_12_1 := gap_loopR_step gr_12_0_eq grstep_12_1
theorem gr_12_2_eq : addGapBin18.loopR g_11 12 1 gpref_12_2 g_11 = gr_12_2 := gap_loopR_step gr_12_1_eq grstep_12_2
theorem gr_12_3_eq : addGapBin18.loopR g_11 12 1 gpref_12_3 g_11 = gr_12_3 := gap_loopR_step gr_12_2_eq grstep_12_3
theorem gr_12_4_eq : addGapBin18.loopR g_11 12 1 gpref_12_4 g_11 = gr_12_4 := gap_loopR_step gr_12_3_eq grstep_12_4
theorem gr_12_5_eq : addGapBin18.loopR g_11 12 1 gpref_12_5 g_11 = gr_12_5 := gap_loopR_step gr_12_4_eq grstep_12_5
theorem gr_12_6_eq : addGapBin18.loopR g_11 12 1 gpref_12_6 g_11 = gr_12_6 := gap_loopR_step gr_12_5_eq grstep_12_6
theorem gr_12_7_eq : addGapBin18.loopR g_11 12 1 gpref_12_7 g_11 = gr_12_7 := gap_loopR_step gr_12_6_eq grstep_12_7
theorem gr_12_8_eq : addGapBin18.loopR g_11 12 1 gpref_12_8 g_11 = gr_12_8 := gap_loopR_step gr_12_7_eq grstep_12_8
theorem gr_12_9_eq : addGapBin18.loopR g_11 12 1 gpref_12_9 g_11 = gr_12_9 := gap_loopR_step gr_12_8_eq grstep_12_9
theorem gr_12_10_eq : addGapBin18.loopR g_11 12 1 gpref_12_10 g_11 = gr_12_10 := gap_loopR_step gr_12_9_eq grstep_12_10
theorem gr_12_11_eq : addGapBin18.loopR g_11 12 1 gpref_12_11 g_11 = gr_12_11 := gap_loopR_step gr_12_10_eq grstep_12_11
theorem gr_12_12_eq : addGapBin18.loopR g_11 12 1 gpref_12_12 g_11 = gr_12_12 := gap_loopR_step gr_12_11_eq grstep_12_12
theorem gr_12_13_eq : addGapBin18.loopR g_11 12 1 gpref_12_13 g_11 = gr_12_13 := gap_loopR_step gr_12_12_eq grstep_12_13
theorem gr_12_14_eq : addGapBin18.loopR g_11 12 1 gpref_12_14 g_11 = gr_12_14 := gap_loopR_step gr_12_13_eq grstep_12_14
theorem gr_12_15_eq : addGapBin18.loopR g_11 12 1 gpref_12_15 g_11 = gr_12_15 := gap_loopR_step gr_12_14_eq grstep_12_15
theorem gr_12_16_eq : addGapBin18.loopR g_11 12 1 gpref_12_16 g_11 = gr_12_16 := gap_loopR_step gr_12_15_eq grstep_12_16
theorem gr_12_17_eq : addGapBin18.loopR g_11 12 1 gpref_12_17 g_11 = gr_12_17 := gap_loopR_step gr_12_16_eq grstep_12_17
theorem gr_12_18_eq : addGapBin18.loopR g_11 12 1 gpref_12_18 g_11 = gr_12_18 := gap_loopR_step gr_12_17_eq grstep_12_18
theorem gr_12_19_eq : addGapBin18.loopR g_11 12 1 gpref_12_19 g_11 = gr_12_19 := gap_loopR_step gr_12_18_eq grstep_12_19
theorem gr_12_20_eq : addGapBin18.loopR g_11 12 1 gpref_12_20 g_11 = gr_12_20 := gap_loopR_step gr_12_19_eq grstep_12_20
theorem gr_12_21_eq : addGapBin18.loopR g_11 12 1 gpref_12_21 g_11 = gr_12_21 := gap_loopR_step gr_12_20_eq grstep_12_21
theorem gr_12_22_eq : addGapBin18.loopR g_11 12 1 gpref_12_22 g_11 = gr_12_22 := gap_loopR_step gr_12_21_eq grstep_12_22
theorem gr_12_23_eq : addGapBin18.loopR g_11 12 1 gpref_12_23 g_11 = gr_12_23 := gap_loopR_step gr_12_22_eq grstep_12_23
theorem gr_12_24_eq : addGapBin18.loopR g_11 12 1 gpref_12_24 g_11 = gr_12_24 := gap_loopR_step gr_12_23_eq grstep_12_24
theorem gr_12_25_eq : addGapBin18.loopR g_11 12 1 gpref_12_25 g_11 = gr_12_25 := gap_loopR_step gr_12_24_eq grstep_12_25
theorem gr_12_26_eq : addGapBin18.loopR g_11 12 1 gpref_12_26 g_11 = gr_12_26 := gap_loopR_step gr_12_25_eq grstep_12_26
theorem gr_12_27_eq : addGapBin18.loopR g_11 12 1 gpref_12_27 g_11 = gr_12_27 := gap_loopR_step gr_12_26_eq grstep_12_27
theorem gr_12_28_eq : addGapBin18.loopR g_11 12 1 gpref_12_28 g_11 = gr_12_28 := gap_loopR_step gr_12_27_eq grstep_12_28
theorem gr_12_29_eq : addGapBin18.loopR g_11 12 1 gpref_12_29 g_11 = gr_12_29 := gap_loopR_step gr_12_28_eq grstep_12_29
theorem gr_12_30_eq : addGapBin18.loopR g_11 12 1 gpref_12_30 g_11 = gr_12_30 := gap_loopR_step gr_12_29_eq grstep_12_30
theorem gr_12_31_eq : addGapBin18.loopR g_11 12 1 gpref_12_31 g_11 = gr_12_31 := gap_loopR_step gr_12_30_eq grstep_12_31
theorem gr_12_32_eq : addGapBin18.loopR g_11 12 1 gpref_12_32 g_11 = gr_12_32 := gap_loopR_step gr_12_31_eq grstep_12_32
theorem gr_12_33_eq : addGapBin18.loopR g_11 12 1 gpref_12_33 g_11 = gr_12_33 := gap_loopR_step gr_12_32_eq grstep_12_33
theorem gr_12_34_eq : addGapBin18.loopR g_11 12 1 gpref_12_34 g_11 = gr_12_34 := gap_loopR_step gr_12_33_eq grstep_12_34
theorem gr_12_35_eq : addGapBin18.loopR g_11 12 1 gpref_12_35 g_11 = gr_12_35 := gap_loopR_step gr_12_34_eq grstep_12_35
theorem gr_12_36_eq : addGapBin18.loopR g_11 12 1 gpref_12_36 g_11 = gr_12_36 := gap_loopR_step gr_12_35_eq grstep_12_36
theorem g_12_eq : runGapDp18 (bins18For 1) 12 1962 = g_12 := runGapDp18_oneBin_of_loopR g_11_eq gnonempty_12 gactive_12 gsurv_12 gcoeffs_12 gr_12_36_eq gfin_12

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
