import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S5
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S6
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S9
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S16
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S18
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S19
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S21
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S22
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S23
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S24
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S25
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S26
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S27
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S28
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S29
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S30
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S31
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S32
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S33
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S34
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S35
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S36
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S37
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S38
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S39
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S40

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem g_0_eq : runGapDp18 (bins18For 1) 0 1962 = g_0 := rfl

theorem g_1_eq : runGapDp18 (bins18For 1) 1 1962 = g_1 := runGapDp18_step (by decide) g_0_eq gstep_1
theorem gr_2_0_eq : addGapBin18.loopR g_1 2 1 gpref_2_0 g_1 = gr_2_0 := grstep_2_0
theorem gr_2_1_eq : addGapBin18.loopR g_1 2 1 gpref_2_1 g_1 = gr_2_1 := gap_loopR_step gr_2_0_eq grstep_2_1
theorem g_2_eq : runGapDp18 (bins18For 1) 2 1962 = g_2 := runGapDp18_oneBin_of_loopR g_1_eq gnonempty_2 gactive_2 gsurv_2 gcoeffs_2 gr_2_1_eq gfin_2
theorem gr_3_0_eq : addGapBin18.loopR g_2 3 1 gpref_3_0 g_2 = gr_3_0 := grstep_3_0
theorem gr_3_1_eq : addGapBin18.loopR g_2 3 1 gpref_3_1 g_2 = gr_3_1 := gap_loopR_step gr_3_0_eq grstep_3_1
theorem g_3_eq : runGapDp18 (bins18For 1) 3 1962 = g_3 := runGapDp18_oneBin_of_loopR g_2_eq gnonempty_3 gactive_3 gsurv_3 gcoeffs_3 gr_3_1_eq gfin_3
theorem gr_4_0_eq : addGapBin18.loopR g_3 4 1 gpref_4_0 g_3 = gr_4_0 := grstep_4_0
theorem gr_4_1_eq : addGapBin18.loopR g_3 4 1 gpref_4_1 g_3 = gr_4_1 := gap_loopR_step gr_4_0_eq grstep_4_1
theorem gr_4_2_eq : addGapBin18.loopR g_3 4 1 gpref_4_2 g_3 = gr_4_2 := gap_loopR_step gr_4_1_eq grstep_4_2
theorem gr_4_3_eq : addGapBin18.loopR g_3 4 1 gpref_4_3 g_3 = gr_4_3 := gap_loopR_step gr_4_2_eq grstep_4_3
theorem g_4_eq : runGapDp18 (bins18For 1) 4 1962 = g_4 := runGapDp18_oneBin_of_loopR g_3_eq gnonempty_4 gactive_4 gsurv_4 gcoeffs_4 gr_4_3_eq gfin_4
theorem gr_5_0_eq : addGapBin18.loopR g_4 5 1 gpref_5_0 g_4 = gr_5_0 := grstep_5_0
theorem gr_5_1_eq : addGapBin18.loopR g_4 5 1 gpref_5_1 g_4 = gr_5_1 := gap_loopR_step gr_5_0_eq grstep_5_1
theorem gr_5_2_eq : addGapBin18.loopR g_4 5 1 gpref_5_2 g_4 = gr_5_2 := gap_loopR_step gr_5_1_eq grstep_5_2
theorem gr_5_3_eq : addGapBin18.loopR g_4 5 1 gpref_5_3 g_4 = gr_5_3 := gap_loopR_step gr_5_2_eq grstep_5_3
theorem gr_5_4_eq : addGapBin18.loopR g_4 5 1 gpref_5_4 g_4 = gr_5_4 := gap_loopR_step gr_5_3_eq grstep_5_4
theorem gr_5_5_eq : addGapBin18.loopR g_4 5 1 gpref_5_5 g_4 = gr_5_5 := gap_loopR_step gr_5_4_eq grstep_5_5
theorem gr_5_6_eq : addGapBin18.loopR g_4 5 1 gpref_5_6 g_4 = gr_5_6 := gap_loopR_step gr_5_5_eq grstep_5_6
theorem gr_5_7_eq : addGapBin18.loopR g_4 5 1 gpref_5_7 g_4 = gr_5_7 := gap_loopR_step gr_5_6_eq grstep_5_7
theorem gr_5_8_eq : addGapBin18.loopR g_4 5 1 gpref_5_8 g_4 = gr_5_8 := gap_loopR_step gr_5_7_eq grstep_5_8
theorem g_5_eq : runGapDp18 (bins18For 1) 5 1962 = g_5 := runGapDp18_oneBin_of_loopR g_4_eq gnonempty_5 gactive_5 gsurv_5 gcoeffs_5 gr_5_8_eq gfin_5
theorem gr_6_0_eq : addGapBin18.loopR g_5 6 1 gpref_6_0 g_5 = gr_6_0 := grstep_6_0
theorem gr_6_1_eq : addGapBin18.loopR g_5 6 1 gpref_6_1 g_5 = gr_6_1 := gap_loopR_step gr_6_0_eq grstep_6_1
theorem gr_6_2_eq : addGapBin18.loopR g_5 6 1 gpref_6_2 g_5 = gr_6_2 := gap_loopR_step gr_6_1_eq grstep_6_2
theorem gr_6_3_eq : addGapBin18.loopR g_5 6 1 gpref_6_3 g_5 = gr_6_3 := gap_loopR_step gr_6_2_eq grstep_6_3
theorem gr_6_4_eq : addGapBin18.loopR g_5 6 1 gpref_6_4 g_5 = gr_6_4 := gap_loopR_step gr_6_3_eq grstep_6_4
theorem gr_6_5_eq : addGapBin18.loopR g_5 6 1 gpref_6_5 g_5 = gr_6_5 := gap_loopR_step gr_6_4_eq grstep_6_5
theorem gr_6_6_eq : addGapBin18.loopR g_5 6 1 gpref_6_6 g_5 = gr_6_6 := gap_loopR_step gr_6_5_eq grstep_6_6
theorem gr_6_7_eq : addGapBin18.loopR g_5 6 1 gpref_6_7 g_5 = gr_6_7 := gap_loopR_step gr_6_6_eq grstep_6_7
theorem gr_6_8_eq : addGapBin18.loopR g_5 6 1 gpref_6_8 g_5 = gr_6_8 := gap_loopR_step gr_6_7_eq grstep_6_8
theorem gr_6_9_eq : addGapBin18.loopR g_5 6 1 gpref_6_9 g_5 = gr_6_9 := gap_loopR_step gr_6_8_eq grstep_6_9
theorem gr_6_10_eq : addGapBin18.loopR g_5 6 1 gpref_6_10 g_5 = gr_6_10 := gap_loopR_step gr_6_9_eq grstep_6_10
theorem gr_6_11_eq : addGapBin18.loopR g_5 6 1 gpref_6_11 g_5 = gr_6_11 := gap_loopR_step gr_6_10_eq grstep_6_11
theorem gr_6_12_eq : addGapBin18.loopR g_5 6 1 gpref_6_12 g_5 = gr_6_12 := gap_loopR_step gr_6_11_eq grstep_6_12
theorem gr_6_13_eq : addGapBin18.loopR g_5 6 1 gpref_6_13 g_5 = gr_6_13 := gap_loopR_step gr_6_12_eq grstep_6_13
theorem gr_6_14_eq : addGapBin18.loopR g_5 6 1 gpref_6_14 g_5 = gr_6_14 := gap_loopR_step gr_6_13_eq grstep_6_14
theorem gr_6_15_eq : addGapBin18.loopR g_5 6 1 gpref_6_15 g_5 = gr_6_15 := gap_loopR_step gr_6_14_eq grstep_6_15
theorem gr_6_16_eq : addGapBin18.loopR g_5 6 1 gpref_6_16 g_5 = gr_6_16 := gap_loopR_step gr_6_15_eq grstep_6_16
theorem gr_6_17_eq : addGapBin18.loopR g_5 6 1 gpref_6_17 g_5 = gr_6_17 := gap_loopR_step gr_6_16_eq grstep_6_17
theorem gr_6_18_eq : addGapBin18.loopR g_5 6 1 gpref_6_18 g_5 = gr_6_18 := gap_loopR_step gr_6_17_eq grstep_6_18
theorem gr_6_19_eq : addGapBin18.loopR g_5 6 1 gpref_6_19 g_5 = gr_6_19 := gap_loopR_step gr_6_18_eq grstep_6_19
theorem gr_6_20_eq : addGapBin18.loopR g_5 6 1 gpref_6_20 g_5 = gr_6_20 := gap_loopR_step gr_6_19_eq grstep_6_20
theorem gr_6_21_eq : addGapBin18.loopR g_5 6 1 gpref_6_21 g_5 = gr_6_21 := gap_loopR_step gr_6_20_eq grstep_6_21
theorem gr_6_22_eq : addGapBin18.loopR g_5 6 1 gpref_6_22 g_5 = gr_6_22 := gap_loopR_step gr_6_21_eq grstep_6_22
theorem g_6_eq : runGapDp18 (bins18For 1) 6 1962 = g_6 := runGapDp18_oneBin_of_loopR g_5_eq gnonempty_6 gactive_6 gsurv_6 gcoeffs_6 gr_6_22_eq gfin_6

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
