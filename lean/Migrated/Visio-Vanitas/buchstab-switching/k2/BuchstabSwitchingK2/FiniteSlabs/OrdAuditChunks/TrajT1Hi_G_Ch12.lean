import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S509
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S510
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S511
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S512
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S513
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S514
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S515
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S516
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S517
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S518
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S519
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S520
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S521
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S522
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S523
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S524
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S525
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S526
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S527
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S528
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S529
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S530
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S531
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S532
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S533
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S534
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S535
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S536
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S537
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S538
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S539
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S540
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S541
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S542
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S543
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S544
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S545
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S546
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S547
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S548
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S549
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S550
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S551

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_20_0_eq : addGapBin18.loopR g_19 20 1 gpref_20_0 g_19 = gr_20_0 := grstep_20_0
theorem gr_20_1_eq : addGapBin18.loopR g_19 20 1 gpref_20_1 g_19 = gr_20_1 := gap_loopR_step gr_20_0_eq grstep_20_1
theorem gr_20_2_eq : addGapBin18.loopR g_19 20 1 gpref_20_2 g_19 = gr_20_2 := gap_loopR_step gr_20_1_eq grstep_20_2
theorem gr_20_3_eq : addGapBin18.loopR g_19 20 1 gpref_20_3 g_19 = gr_20_3 := gap_loopR_step gr_20_2_eq grstep_20_3
theorem gr_20_4_eq : addGapBin18.loopR g_19 20 1 gpref_20_4 g_19 = gr_20_4 := gap_loopR_step gr_20_3_eq grstep_20_4
theorem gr_20_5_eq : addGapBin18.loopR g_19 20 1 gpref_20_5 g_19 = gr_20_5 := gap_loopR_step gr_20_4_eq grstep_20_5
theorem gr_20_6_eq : addGapBin18.loopR g_19 20 1 gpref_20_6 g_19 = gr_20_6 := gap_loopR_step gr_20_5_eq grstep_20_6
theorem gr_20_7_eq : addGapBin18.loopR g_19 20 1 gpref_20_7 g_19 = gr_20_7 := gap_loopR_step gr_20_6_eq grstep_20_7
theorem gr_20_8_eq : addGapBin18.loopR g_19 20 1 gpref_20_8 g_19 = gr_20_8 := gap_loopR_step gr_20_7_eq grstep_20_8
theorem gr_20_9_eq : addGapBin18.loopR g_19 20 1 gpref_20_9 g_19 = gr_20_9 := gap_loopR_step gr_20_8_eq grstep_20_9
theorem gr_20_10_eq : addGapBin18.loopR g_19 20 1 gpref_20_10 g_19 = gr_20_10 := gap_loopR_step gr_20_9_eq grstep_20_10
theorem gr_20_11_eq : addGapBin18.loopR g_19 20 1 gpref_20_11 g_19 = gr_20_11 := gap_loopR_step gr_20_10_eq grstep_20_11
theorem gr_20_12_eq : addGapBin18.loopR g_19 20 1 gpref_20_12 g_19 = gr_20_12 := gap_loopR_step gr_20_11_eq grstep_20_12
theorem gr_20_13_eq : addGapBin18.loopR g_19 20 1 gpref_20_13 g_19 = gr_20_13 := gap_loopR_step gr_20_12_eq grstep_20_13
theorem gr_20_14_eq : addGapBin18.loopR g_19 20 1 gpref_20_14 g_19 = gr_20_14 := gap_loopR_step gr_20_13_eq grstep_20_14
theorem gr_20_15_eq : addGapBin18.loopR g_19 20 1 gpref_20_15 g_19 = gr_20_15 := gap_loopR_step gr_20_14_eq grstep_20_15
theorem gr_20_16_eq : addGapBin18.loopR g_19 20 1 gpref_20_16 g_19 = gr_20_16 := gap_loopR_step gr_20_15_eq grstep_20_16
theorem gr_20_17_eq : addGapBin18.loopR g_19 20 1 gpref_20_17 g_19 = gr_20_17 := gap_loopR_step gr_20_16_eq grstep_20_17
theorem gr_20_18_eq : addGapBin18.loopR g_19 20 1 gpref_20_18 g_19 = gr_20_18 := gap_loopR_step gr_20_17_eq grstep_20_18
theorem gr_20_19_eq : addGapBin18.loopR g_19 20 1 gpref_20_19 g_19 = gr_20_19 := gap_loopR_step gr_20_18_eq grstep_20_19
theorem gr_20_20_eq : addGapBin18.loopR g_19 20 1 gpref_20_20 g_19 = gr_20_20 := gap_loopR_step gr_20_19_eq grstep_20_20
theorem gr_20_21_eq : addGapBin18.loopR g_19 20 1 gpref_20_21 g_19 = gr_20_21 := gap_loopR_step gr_20_20_eq grstep_20_21
theorem g_20_eq : runGapDp18 (bins18For 1) 20 1962 = g_20 := runGapDp18_oneBin_of_loopR g_19_eq gnonempty_20 gactive_20 gsurv_20 gcoeffs_20 gr_20_21_eq gfin_20
theorem gr_21_0_eq : addGapBin18.loopR g_20 21 1 gpref_21_0 g_20 = gr_21_0 := grstep_21_0
theorem gr_21_1_eq : addGapBin18.loopR g_20 21 1 gpref_21_1 g_20 = gr_21_1 := gap_loopR_step gr_21_0_eq grstep_21_1
theorem gr_21_2_eq : addGapBin18.loopR g_20 21 1 gpref_21_2 g_20 = gr_21_2 := gap_loopR_step gr_21_1_eq grstep_21_2
theorem gr_21_3_eq : addGapBin18.loopR g_20 21 1 gpref_21_3 g_20 = gr_21_3 := gap_loopR_step gr_21_2_eq grstep_21_3
theorem gr_21_4_eq : addGapBin18.loopR g_20 21 1 gpref_21_4 g_20 = gr_21_4 := gap_loopR_step gr_21_3_eq grstep_21_4
theorem gr_21_5_eq : addGapBin18.loopR g_20 21 1 gpref_21_5 g_20 = gr_21_5 := gap_loopR_step gr_21_4_eq grstep_21_5
theorem gr_21_6_eq : addGapBin18.loopR g_20 21 1 gpref_21_6 g_20 = gr_21_6 := gap_loopR_step gr_21_5_eq grstep_21_6
theorem gr_21_7_eq : addGapBin18.loopR g_20 21 1 gpref_21_7 g_20 = gr_21_7 := gap_loopR_step gr_21_6_eq grstep_21_7
theorem gr_21_8_eq : addGapBin18.loopR g_20 21 1 gpref_21_8 g_20 = gr_21_8 := gap_loopR_step gr_21_7_eq grstep_21_8
theorem gr_21_9_eq : addGapBin18.loopR g_20 21 1 gpref_21_9 g_20 = gr_21_9 := gap_loopR_step gr_21_8_eq grstep_21_9
theorem gr_21_10_eq : addGapBin18.loopR g_20 21 1 gpref_21_10 g_20 = gr_21_10 := gap_loopR_step gr_21_9_eq grstep_21_10
theorem gr_21_11_eq : addGapBin18.loopR g_20 21 1 gpref_21_11 g_20 = gr_21_11 := gap_loopR_step gr_21_10_eq grstep_21_11
theorem gr_21_12_eq : addGapBin18.loopR g_20 21 1 gpref_21_12 g_20 = gr_21_12 := gap_loopR_step gr_21_11_eq grstep_21_12
theorem gr_21_13_eq : addGapBin18.loopR g_20 21 1 gpref_21_13 g_20 = gr_21_13 := gap_loopR_step gr_21_12_eq grstep_21_13
theorem gr_21_14_eq : addGapBin18.loopR g_20 21 1 gpref_21_14 g_20 = gr_21_14 := gap_loopR_step gr_21_13_eq grstep_21_14
theorem gr_21_15_eq : addGapBin18.loopR g_20 21 1 gpref_21_15 g_20 = gr_21_15 := gap_loopR_step gr_21_14_eq grstep_21_15
theorem gr_21_16_eq : addGapBin18.loopR g_20 21 1 gpref_21_16 g_20 = gr_21_16 := gap_loopR_step gr_21_15_eq grstep_21_16
theorem gr_21_17_eq : addGapBin18.loopR g_20 21 1 gpref_21_17 g_20 = gr_21_17 := gap_loopR_step gr_21_16_eq grstep_21_17
theorem gr_21_18_eq : addGapBin18.loopR g_20 21 1 gpref_21_18 g_20 = gr_21_18 := gap_loopR_step gr_21_17_eq grstep_21_18
theorem gr_21_19_eq : addGapBin18.loopR g_20 21 1 gpref_21_19 g_20 = gr_21_19 := gap_loopR_step gr_21_18_eq grstep_21_19
theorem gr_21_20_eq : addGapBin18.loopR g_20 21 1 gpref_21_20 g_20 = gr_21_20 := gap_loopR_step gr_21_19_eq grstep_21_20
theorem g_21_eq : runGapDp18 (bins18For 1) 21 1962 = g_21 := runGapDp18_oneBin_of_loopR g_20_eq gnonempty_21 gactive_21 gsurv_21 gcoeffs_21 gr_21_20_eq gfin_21

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
