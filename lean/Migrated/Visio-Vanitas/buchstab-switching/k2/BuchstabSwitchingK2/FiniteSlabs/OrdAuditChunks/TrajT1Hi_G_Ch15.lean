import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S644
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S645
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S646
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S647
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S648
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S649
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S650
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S651
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S652
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S653
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S654
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S655
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S656
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S657
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S658
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S659
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S660
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S661
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S662
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S663
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S664
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S665
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S666
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S667
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S668
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S669
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S670
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S671
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S672
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S673
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S674
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S675
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S676
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S677
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S678
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S679
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S680
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S681
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S682
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S683
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S684
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S685
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S686
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S687
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S688
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S689

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_27_0_eq : addGapBin18.loopR g_26 27 1 gpref_27_0 g_26 = gr_27_0 := grstep_27_0
theorem gr_27_1_eq : addGapBin18.loopR g_26 27 1 gpref_27_1 g_26 = gr_27_1 := gap_loopR_step gr_27_0_eq grstep_27_1
theorem gr_27_2_eq : addGapBin18.loopR g_26 27 1 gpref_27_2 g_26 = gr_27_2 := gap_loopR_step gr_27_1_eq grstep_27_2
theorem gr_27_3_eq : addGapBin18.loopR g_26 27 1 gpref_27_3 g_26 = gr_27_3 := gap_loopR_step gr_27_2_eq grstep_27_3
theorem gr_27_4_eq : addGapBin18.loopR g_26 27 1 gpref_27_4 g_26 = gr_27_4 := gap_loopR_step gr_27_3_eq grstep_27_4
theorem gr_27_5_eq : addGapBin18.loopR g_26 27 1 gpref_27_5 g_26 = gr_27_5 := gap_loopR_step gr_27_4_eq grstep_27_5
theorem gr_27_6_eq : addGapBin18.loopR g_26 27 1 gpref_27_6 g_26 = gr_27_6 := gap_loopR_step gr_27_5_eq grstep_27_6
theorem gr_27_7_eq : addGapBin18.loopR g_26 27 1 gpref_27_7 g_26 = gr_27_7 := gap_loopR_step gr_27_6_eq grstep_27_7
theorem gr_27_8_eq : addGapBin18.loopR g_26 27 1 gpref_27_8 g_26 = gr_27_8 := gap_loopR_step gr_27_7_eq grstep_27_8
theorem gr_27_9_eq : addGapBin18.loopR g_26 27 1 gpref_27_9 g_26 = gr_27_9 := gap_loopR_step gr_27_8_eq grstep_27_9
theorem gr_27_10_eq : addGapBin18.loopR g_26 27 1 gpref_27_10 g_26 = gr_27_10 := gap_loopR_step gr_27_9_eq grstep_27_10
theorem gr_27_11_eq : addGapBin18.loopR g_26 27 1 gpref_27_11 g_26 = gr_27_11 := gap_loopR_step gr_27_10_eq grstep_27_11
theorem gr_27_12_eq : addGapBin18.loopR g_26 27 1 gpref_27_12 g_26 = gr_27_12 := gap_loopR_step gr_27_11_eq grstep_27_12
theorem gr_27_13_eq : addGapBin18.loopR g_26 27 1 gpref_27_13 g_26 = gr_27_13 := gap_loopR_step gr_27_12_eq grstep_27_13
theorem gr_27_14_eq : addGapBin18.loopR g_26 27 1 gpref_27_14 g_26 = gr_27_14 := gap_loopR_step gr_27_13_eq grstep_27_14
theorem gr_27_15_eq : addGapBin18.loopR g_26 27 1 gpref_27_15 g_26 = gr_27_15 := gap_loopR_step gr_27_14_eq grstep_27_15
theorem g_27_eq : runGapDp18 (bins18For 1) 27 1962 = g_27 := runGapDp18_oneBin_of_loopR g_26_eq gnonempty_27 gactive_27 gsurv_27 gcoeffs_27 gr_27_15_eq gfin_27
theorem gr_28_0_eq : addGapBin18.loopR g_27 28 1 gpref_28_0 g_27 = gr_28_0 := grstep_28_0
theorem gr_28_1_eq : addGapBin18.loopR g_27 28 1 gpref_28_1 g_27 = gr_28_1 := gap_loopR_step gr_28_0_eq grstep_28_1
theorem gr_28_2_eq : addGapBin18.loopR g_27 28 1 gpref_28_2 g_27 = gr_28_2 := gap_loopR_step gr_28_1_eq grstep_28_2
theorem gr_28_3_eq : addGapBin18.loopR g_27 28 1 gpref_28_3 g_27 = gr_28_3 := gap_loopR_step gr_28_2_eq grstep_28_3
theorem gr_28_4_eq : addGapBin18.loopR g_27 28 1 gpref_28_4 g_27 = gr_28_4 := gap_loopR_step gr_28_3_eq grstep_28_4
theorem gr_28_5_eq : addGapBin18.loopR g_27 28 1 gpref_28_5 g_27 = gr_28_5 := gap_loopR_step gr_28_4_eq grstep_28_5
theorem gr_28_6_eq : addGapBin18.loopR g_27 28 1 gpref_28_6 g_27 = gr_28_6 := gap_loopR_step gr_28_5_eq grstep_28_6
theorem gr_28_7_eq : addGapBin18.loopR g_27 28 1 gpref_28_7 g_27 = gr_28_7 := gap_loopR_step gr_28_6_eq grstep_28_7
theorem gr_28_8_eq : addGapBin18.loopR g_27 28 1 gpref_28_8 g_27 = gr_28_8 := gap_loopR_step gr_28_7_eq grstep_28_8
theorem gr_28_9_eq : addGapBin18.loopR g_27 28 1 gpref_28_9 g_27 = gr_28_9 := gap_loopR_step gr_28_8_eq grstep_28_9
theorem gr_28_10_eq : addGapBin18.loopR g_27 28 1 gpref_28_10 g_27 = gr_28_10 := gap_loopR_step gr_28_9_eq grstep_28_10
theorem gr_28_11_eq : addGapBin18.loopR g_27 28 1 gpref_28_11 g_27 = gr_28_11 := gap_loopR_step gr_28_10_eq grstep_28_11
theorem gr_28_12_eq : addGapBin18.loopR g_27 28 1 gpref_28_12 g_27 = gr_28_12 := gap_loopR_step gr_28_11_eq grstep_28_12
theorem gr_28_13_eq : addGapBin18.loopR g_27 28 1 gpref_28_13 g_27 = gr_28_13 := gap_loopR_step gr_28_12_eq grstep_28_13
theorem gr_28_14_eq : addGapBin18.loopR g_27 28 1 gpref_28_14 g_27 = gr_28_14 := gap_loopR_step gr_28_13_eq grstep_28_14
theorem g_28_eq : runGapDp18 (bins18For 1) 28 1962 = g_28 := runGapDp18_oneBin_of_loopR g_27_eq gnonempty_28 gactive_28 gsurv_28 gcoeffs_28 gr_28_14_eq gfin_28
theorem gr_29_0_eq : addGapBin18.loopR g_28 29 1 gpref_29_0 g_28 = gr_29_0 := grstep_29_0
theorem gr_29_1_eq : addGapBin18.loopR g_28 29 1 gpref_29_1 g_28 = gr_29_1 := gap_loopR_step gr_29_0_eq grstep_29_1
theorem gr_29_2_eq : addGapBin18.loopR g_28 29 1 gpref_29_2 g_28 = gr_29_2 := gap_loopR_step gr_29_1_eq grstep_29_2
theorem gr_29_3_eq : addGapBin18.loopR g_28 29 1 gpref_29_3 g_28 = gr_29_3 := gap_loopR_step gr_29_2_eq grstep_29_3
theorem gr_29_4_eq : addGapBin18.loopR g_28 29 1 gpref_29_4 g_28 = gr_29_4 := gap_loopR_step gr_29_3_eq grstep_29_4
theorem gr_29_5_eq : addGapBin18.loopR g_28 29 1 gpref_29_5 g_28 = gr_29_5 := gap_loopR_step gr_29_4_eq grstep_29_5
theorem gr_29_6_eq : addGapBin18.loopR g_28 29 1 gpref_29_6 g_28 = gr_29_6 := gap_loopR_step gr_29_5_eq grstep_29_6
theorem gr_29_7_eq : addGapBin18.loopR g_28 29 1 gpref_29_7 g_28 = gr_29_7 := gap_loopR_step gr_29_6_eq grstep_29_7
theorem gr_29_8_eq : addGapBin18.loopR g_28 29 1 gpref_29_8 g_28 = gr_29_8 := gap_loopR_step gr_29_7_eq grstep_29_8
theorem gr_29_9_eq : addGapBin18.loopR g_28 29 1 gpref_29_9 g_28 = gr_29_9 := gap_loopR_step gr_29_8_eq grstep_29_9
theorem gr_29_10_eq : addGapBin18.loopR g_28 29 1 gpref_29_10 g_28 = gr_29_10 := gap_loopR_step gr_29_9_eq grstep_29_10
theorem gr_29_11_eq : addGapBin18.loopR g_28 29 1 gpref_29_11 g_28 = gr_29_11 := gap_loopR_step gr_29_10_eq grstep_29_11
theorem gr_29_12_eq : addGapBin18.loopR g_28 29 1 gpref_29_12 g_28 = gr_29_12 := gap_loopR_step gr_29_11_eq grstep_29_12
theorem gr_29_13_eq : addGapBin18.loopR g_28 29 1 gpref_29_13 g_28 = gr_29_13 := gap_loopR_step gr_29_12_eq grstep_29_13
theorem gr_29_14_eq : addGapBin18.loopR g_28 29 1 gpref_29_14 g_28 = gr_29_14 := gap_loopR_step gr_29_13_eq grstep_29_14
theorem g_29_eq : runGapDp18 (bins18For 1) 29 1962 = g_29 := runGapDp18_oneBin_of_loopR g_28_eq gnonempty_29 gactive_29 gsurv_29 gcoeffs_29 gr_29_14_eq gfin_29

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
