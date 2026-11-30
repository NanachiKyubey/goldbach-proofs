import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S311
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S312
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S313
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S314
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S315
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S316
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S317
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S318
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S319
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S320
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S321
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S322
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S323
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S324
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S325
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S326
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S327
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S328
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S329
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S330
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S331
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S332
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S333
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S334
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S335
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S336
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S337
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S338
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S339
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S340
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S341
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S342
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S343
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S344

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_13_0_eq : addGapBin18.loopR g_12 13 1 gpref_13_0 g_12 = gr_13_0 := grstep_13_0
theorem gr_13_1_eq : addGapBin18.loopR g_12 13 1 gpref_13_1 g_12 = gr_13_1 := gap_loopR_step gr_13_0_eq grstep_13_1
theorem gr_13_2_eq : addGapBin18.loopR g_12 13 1 gpref_13_2 g_12 = gr_13_2 := gap_loopR_step gr_13_1_eq grstep_13_2
theorem gr_13_3_eq : addGapBin18.loopR g_12 13 1 gpref_13_3 g_12 = gr_13_3 := gap_loopR_step gr_13_2_eq grstep_13_3
theorem gr_13_4_eq : addGapBin18.loopR g_12 13 1 gpref_13_4 g_12 = gr_13_4 := gap_loopR_step gr_13_3_eq grstep_13_4
theorem gr_13_5_eq : addGapBin18.loopR g_12 13 1 gpref_13_5 g_12 = gr_13_5 := gap_loopR_step gr_13_4_eq grstep_13_5
theorem gr_13_6_eq : addGapBin18.loopR g_12 13 1 gpref_13_6 g_12 = gr_13_6 := gap_loopR_step gr_13_5_eq grstep_13_6
theorem gr_13_7_eq : addGapBin18.loopR g_12 13 1 gpref_13_7 g_12 = gr_13_7 := gap_loopR_step gr_13_6_eq grstep_13_7
theorem gr_13_8_eq : addGapBin18.loopR g_12 13 1 gpref_13_8 g_12 = gr_13_8 := gap_loopR_step gr_13_7_eq grstep_13_8
theorem gr_13_9_eq : addGapBin18.loopR g_12 13 1 gpref_13_9 g_12 = gr_13_9 := gap_loopR_step gr_13_8_eq grstep_13_9
theorem gr_13_10_eq : addGapBin18.loopR g_12 13 1 gpref_13_10 g_12 = gr_13_10 := gap_loopR_step gr_13_9_eq grstep_13_10
theorem gr_13_11_eq : addGapBin18.loopR g_12 13 1 gpref_13_11 g_12 = gr_13_11 := gap_loopR_step gr_13_10_eq grstep_13_11
theorem gr_13_12_eq : addGapBin18.loopR g_12 13 1 gpref_13_12 g_12 = gr_13_12 := gap_loopR_step gr_13_11_eq grstep_13_12
theorem gr_13_13_eq : addGapBin18.loopR g_12 13 1 gpref_13_13 g_12 = gr_13_13 := gap_loopR_step gr_13_12_eq grstep_13_13
theorem gr_13_14_eq : addGapBin18.loopR g_12 13 1 gpref_13_14 g_12 = gr_13_14 := gap_loopR_step gr_13_13_eq grstep_13_14
theorem gr_13_15_eq : addGapBin18.loopR g_12 13 1 gpref_13_15 g_12 = gr_13_15 := gap_loopR_step gr_13_14_eq grstep_13_15
theorem gr_13_16_eq : addGapBin18.loopR g_12 13 1 gpref_13_16 g_12 = gr_13_16 := gap_loopR_step gr_13_15_eq grstep_13_16
theorem gr_13_17_eq : addGapBin18.loopR g_12 13 1 gpref_13_17 g_12 = gr_13_17 := gap_loopR_step gr_13_16_eq grstep_13_17
theorem gr_13_18_eq : addGapBin18.loopR g_12 13 1 gpref_13_18 g_12 = gr_13_18 := gap_loopR_step gr_13_17_eq grstep_13_18
theorem gr_13_19_eq : addGapBin18.loopR g_12 13 1 gpref_13_19 g_12 = gr_13_19 := gap_loopR_step gr_13_18_eq grstep_13_19
theorem gr_13_20_eq : addGapBin18.loopR g_12 13 1 gpref_13_20 g_12 = gr_13_20 := gap_loopR_step gr_13_19_eq grstep_13_20
theorem gr_13_21_eq : addGapBin18.loopR g_12 13 1 gpref_13_21 g_12 = gr_13_21 := gap_loopR_step gr_13_20_eq grstep_13_21
theorem gr_13_22_eq : addGapBin18.loopR g_12 13 1 gpref_13_22 g_12 = gr_13_22 := gap_loopR_step gr_13_21_eq grstep_13_22
theorem gr_13_23_eq : addGapBin18.loopR g_12 13 1 gpref_13_23 g_12 = gr_13_23 := gap_loopR_step gr_13_22_eq grstep_13_23
theorem gr_13_24_eq : addGapBin18.loopR g_12 13 1 gpref_13_24 g_12 = gr_13_24 := gap_loopR_step gr_13_23_eq grstep_13_24
theorem gr_13_25_eq : addGapBin18.loopR g_12 13 1 gpref_13_25 g_12 = gr_13_25 := gap_loopR_step gr_13_24_eq grstep_13_25
theorem gr_13_26_eq : addGapBin18.loopR g_12 13 1 gpref_13_26 g_12 = gr_13_26 := gap_loopR_step gr_13_25_eq grstep_13_26
theorem gr_13_27_eq : addGapBin18.loopR g_12 13 1 gpref_13_27 g_12 = gr_13_27 := gap_loopR_step gr_13_26_eq grstep_13_27
theorem gr_13_28_eq : addGapBin18.loopR g_12 13 1 gpref_13_28 g_12 = gr_13_28 := gap_loopR_step gr_13_27_eq grstep_13_28
theorem gr_13_29_eq : addGapBin18.loopR g_12 13 1 gpref_13_29 g_12 = gr_13_29 := gap_loopR_step gr_13_28_eq grstep_13_29
theorem gr_13_30_eq : addGapBin18.loopR g_12 13 1 gpref_13_30 g_12 = gr_13_30 := gap_loopR_step gr_13_29_eq grstep_13_30
theorem gr_13_31_eq : addGapBin18.loopR g_12 13 1 gpref_13_31 g_12 = gr_13_31 := gap_loopR_step gr_13_30_eq grstep_13_31
theorem gr_13_32_eq : addGapBin18.loopR g_12 13 1 gpref_13_32 g_12 = gr_13_32 := gap_loopR_step gr_13_31_eq grstep_13_32
theorem gr_13_33_eq : addGapBin18.loopR g_12 13 1 gpref_13_33 g_12 = gr_13_33 := gap_loopR_step gr_13_32_eq grstep_13_33
theorem g_13_eq : runGapDp18 (bins18For 1) 13 1962 = g_13 := runGapDp18_oneBin_of_loopR g_12_eq gnonempty_13 gactive_13 gsurv_13 gcoeffs_13 gr_13_33_eq gfin_13

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
