import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S552
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S553
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S554
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S555
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S556
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S557
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S558
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S559
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S560
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S561
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S562
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S563
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S564
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S565
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S566
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S567
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S568
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S569
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S570
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S571
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S572
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S573
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S574
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S575
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S576
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S577
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S578
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S579
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S580
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S581
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S582
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S583
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S584
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S585
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S586
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S587
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S588
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S589
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S590

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_22_0_eq : addGapBin18.loopR g_21 22 1 gpref_22_0 g_21 = gr_22_0 := grstep_22_0
theorem gr_22_1_eq : addGapBin18.loopR g_21 22 1 gpref_22_1 g_21 = gr_22_1 := gap_loopR_step gr_22_0_eq grstep_22_1
theorem gr_22_2_eq : addGapBin18.loopR g_21 22 1 gpref_22_2 g_21 = gr_22_2 := gap_loopR_step gr_22_1_eq grstep_22_2
theorem gr_22_3_eq : addGapBin18.loopR g_21 22 1 gpref_22_3 g_21 = gr_22_3 := gap_loopR_step gr_22_2_eq grstep_22_3
theorem gr_22_4_eq : addGapBin18.loopR g_21 22 1 gpref_22_4 g_21 = gr_22_4 := gap_loopR_step gr_22_3_eq grstep_22_4
theorem gr_22_5_eq : addGapBin18.loopR g_21 22 1 gpref_22_5 g_21 = gr_22_5 := gap_loopR_step gr_22_4_eq grstep_22_5
theorem gr_22_6_eq : addGapBin18.loopR g_21 22 1 gpref_22_6 g_21 = gr_22_6 := gap_loopR_step gr_22_5_eq grstep_22_6
theorem gr_22_7_eq : addGapBin18.loopR g_21 22 1 gpref_22_7 g_21 = gr_22_7 := gap_loopR_step gr_22_6_eq grstep_22_7
theorem gr_22_8_eq : addGapBin18.loopR g_21 22 1 gpref_22_8 g_21 = gr_22_8 := gap_loopR_step gr_22_7_eq grstep_22_8
theorem gr_22_9_eq : addGapBin18.loopR g_21 22 1 gpref_22_9 g_21 = gr_22_9 := gap_loopR_step gr_22_8_eq grstep_22_9
theorem gr_22_10_eq : addGapBin18.loopR g_21 22 1 gpref_22_10 g_21 = gr_22_10 := gap_loopR_step gr_22_9_eq grstep_22_10
theorem gr_22_11_eq : addGapBin18.loopR g_21 22 1 gpref_22_11 g_21 = gr_22_11 := gap_loopR_step gr_22_10_eq grstep_22_11
theorem gr_22_12_eq : addGapBin18.loopR g_21 22 1 gpref_22_12 g_21 = gr_22_12 := gap_loopR_step gr_22_11_eq grstep_22_12
theorem gr_22_13_eq : addGapBin18.loopR g_21 22 1 gpref_22_13 g_21 = gr_22_13 := gap_loopR_step gr_22_12_eq grstep_22_13
theorem gr_22_14_eq : addGapBin18.loopR g_21 22 1 gpref_22_14 g_21 = gr_22_14 := gap_loopR_step gr_22_13_eq grstep_22_14
theorem gr_22_15_eq : addGapBin18.loopR g_21 22 1 gpref_22_15 g_21 = gr_22_15 := gap_loopR_step gr_22_14_eq grstep_22_15
theorem gr_22_16_eq : addGapBin18.loopR g_21 22 1 gpref_22_16 g_21 = gr_22_16 := gap_loopR_step gr_22_15_eq grstep_22_16
theorem gr_22_17_eq : addGapBin18.loopR g_21 22 1 gpref_22_17 g_21 = gr_22_17 := gap_loopR_step gr_22_16_eq grstep_22_17
theorem gr_22_18_eq : addGapBin18.loopR g_21 22 1 gpref_22_18 g_21 = gr_22_18 := gap_loopR_step gr_22_17_eq grstep_22_18
theorem gr_22_19_eq : addGapBin18.loopR g_21 22 1 gpref_22_19 g_21 = gr_22_19 := gap_loopR_step gr_22_18_eq grstep_22_19
theorem g_22_eq : runGapDp18 (bins18For 1) 22 1962 = g_22 := runGapDp18_oneBin_of_loopR g_21_eq gnonempty_22 gactive_22 gsurv_22 gcoeffs_22 gr_22_19_eq gfin_22
theorem gr_23_0_eq : addGapBin18.loopR g_22 23 1 gpref_23_0 g_22 = gr_23_0 := grstep_23_0
theorem gr_23_1_eq : addGapBin18.loopR g_22 23 1 gpref_23_1 g_22 = gr_23_1 := gap_loopR_step gr_23_0_eq grstep_23_1
theorem gr_23_2_eq : addGapBin18.loopR g_22 23 1 gpref_23_2 g_22 = gr_23_2 := gap_loopR_step gr_23_1_eq grstep_23_2
theorem gr_23_3_eq : addGapBin18.loopR g_22 23 1 gpref_23_3 g_22 = gr_23_3 := gap_loopR_step gr_23_2_eq grstep_23_3
theorem gr_23_4_eq : addGapBin18.loopR g_22 23 1 gpref_23_4 g_22 = gr_23_4 := gap_loopR_step gr_23_3_eq grstep_23_4
theorem gr_23_5_eq : addGapBin18.loopR g_22 23 1 gpref_23_5 g_22 = gr_23_5 := gap_loopR_step gr_23_4_eq grstep_23_5
theorem gr_23_6_eq : addGapBin18.loopR g_22 23 1 gpref_23_6 g_22 = gr_23_6 := gap_loopR_step gr_23_5_eq grstep_23_6
theorem gr_23_7_eq : addGapBin18.loopR g_22 23 1 gpref_23_7 g_22 = gr_23_7 := gap_loopR_step gr_23_6_eq grstep_23_7
theorem gr_23_8_eq : addGapBin18.loopR g_22 23 1 gpref_23_8 g_22 = gr_23_8 := gap_loopR_step gr_23_7_eq grstep_23_8
theorem gr_23_9_eq : addGapBin18.loopR g_22 23 1 gpref_23_9 g_22 = gr_23_9 := gap_loopR_step gr_23_8_eq grstep_23_9
theorem gr_23_10_eq : addGapBin18.loopR g_22 23 1 gpref_23_10 g_22 = gr_23_10 := gap_loopR_step gr_23_9_eq grstep_23_10
theorem gr_23_11_eq : addGapBin18.loopR g_22 23 1 gpref_23_11 g_22 = gr_23_11 := gap_loopR_step gr_23_10_eq grstep_23_11
theorem gr_23_12_eq : addGapBin18.loopR g_22 23 1 gpref_23_12 g_22 = gr_23_12 := gap_loopR_step gr_23_11_eq grstep_23_12
theorem gr_23_13_eq : addGapBin18.loopR g_22 23 1 gpref_23_13 g_22 = gr_23_13 := gap_loopR_step gr_23_12_eq grstep_23_13
theorem gr_23_14_eq : addGapBin18.loopR g_22 23 1 gpref_23_14 g_22 = gr_23_14 := gap_loopR_step gr_23_13_eq grstep_23_14
theorem gr_23_15_eq : addGapBin18.loopR g_22 23 1 gpref_23_15 g_22 = gr_23_15 := gap_loopR_step gr_23_14_eq grstep_23_15
theorem gr_23_16_eq : addGapBin18.loopR g_22 23 1 gpref_23_16 g_22 = gr_23_16 := gap_loopR_step gr_23_15_eq grstep_23_16
theorem gr_23_17_eq : addGapBin18.loopR g_22 23 1 gpref_23_17 g_22 = gr_23_17 := gap_loopR_step gr_23_16_eq grstep_23_17
theorem gr_23_18_eq : addGapBin18.loopR g_22 23 1 gpref_23_18 g_22 = gr_23_18 := gap_loopR_step gr_23_17_eq grstep_23_18
theorem g_23_eq : runGapDp18 (bins18For 1) 23 1962 = g_23 := runGapDp18_oneBin_of_loopR g_22_eq gnonempty_23 gactive_23 gsurv_23 gcoeffs_23 gr_23_18_eq gfin_23

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
