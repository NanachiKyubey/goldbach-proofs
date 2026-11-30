import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch8
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S377
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S378
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S379
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S380
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S381
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S382
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S383
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S384
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S385
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S386
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S387
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S388
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S389
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S390
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S391
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S392
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S393
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S394
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S395
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S396
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S397
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S398
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S399
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S400
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S401
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S402
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S403
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S404
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S405
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S406

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_15_0_eq : addGapBin18.loopR g_14 15 1 gpref_15_0 g_14 = gr_15_0 := grstep_15_0
theorem gr_15_1_eq : addGapBin18.loopR g_14 15 1 gpref_15_1 g_14 = gr_15_1 := gap_loopR_step gr_15_0_eq grstep_15_1
theorem gr_15_2_eq : addGapBin18.loopR g_14 15 1 gpref_15_2 g_14 = gr_15_2 := gap_loopR_step gr_15_1_eq grstep_15_2
theorem gr_15_3_eq : addGapBin18.loopR g_14 15 1 gpref_15_3 g_14 = gr_15_3 := gap_loopR_step gr_15_2_eq grstep_15_3
theorem gr_15_4_eq : addGapBin18.loopR g_14 15 1 gpref_15_4 g_14 = gr_15_4 := gap_loopR_step gr_15_3_eq grstep_15_4
theorem gr_15_5_eq : addGapBin18.loopR g_14 15 1 gpref_15_5 g_14 = gr_15_5 := gap_loopR_step gr_15_4_eq grstep_15_5
theorem gr_15_6_eq : addGapBin18.loopR g_14 15 1 gpref_15_6 g_14 = gr_15_6 := gap_loopR_step gr_15_5_eq grstep_15_6
theorem gr_15_7_eq : addGapBin18.loopR g_14 15 1 gpref_15_7 g_14 = gr_15_7 := gap_loopR_step gr_15_6_eq grstep_15_7
theorem gr_15_8_eq : addGapBin18.loopR g_14 15 1 gpref_15_8 g_14 = gr_15_8 := gap_loopR_step gr_15_7_eq grstep_15_8
theorem gr_15_9_eq : addGapBin18.loopR g_14 15 1 gpref_15_9 g_14 = gr_15_9 := gap_loopR_step gr_15_8_eq grstep_15_9
theorem gr_15_10_eq : addGapBin18.loopR g_14 15 1 gpref_15_10 g_14 = gr_15_10 := gap_loopR_step gr_15_9_eq grstep_15_10
theorem gr_15_11_eq : addGapBin18.loopR g_14 15 1 gpref_15_11 g_14 = gr_15_11 := gap_loopR_step gr_15_10_eq grstep_15_11
theorem gr_15_12_eq : addGapBin18.loopR g_14 15 1 gpref_15_12 g_14 = gr_15_12 := gap_loopR_step gr_15_11_eq grstep_15_12
theorem gr_15_13_eq : addGapBin18.loopR g_14 15 1 gpref_15_13 g_14 = gr_15_13 := gap_loopR_step gr_15_12_eq grstep_15_13
theorem gr_15_14_eq : addGapBin18.loopR g_14 15 1 gpref_15_14 g_14 = gr_15_14 := gap_loopR_step gr_15_13_eq grstep_15_14
theorem gr_15_15_eq : addGapBin18.loopR g_14 15 1 gpref_15_15 g_14 = gr_15_15 := gap_loopR_step gr_15_14_eq grstep_15_15
theorem gr_15_16_eq : addGapBin18.loopR g_14 15 1 gpref_15_16 g_14 = gr_15_16 := gap_loopR_step gr_15_15_eq grstep_15_16
theorem gr_15_17_eq : addGapBin18.loopR g_14 15 1 gpref_15_17 g_14 = gr_15_17 := gap_loopR_step gr_15_16_eq grstep_15_17
theorem gr_15_18_eq : addGapBin18.loopR g_14 15 1 gpref_15_18 g_14 = gr_15_18 := gap_loopR_step gr_15_17_eq grstep_15_18
theorem gr_15_19_eq : addGapBin18.loopR g_14 15 1 gpref_15_19 g_14 = gr_15_19 := gap_loopR_step gr_15_18_eq grstep_15_19
theorem gr_15_20_eq : addGapBin18.loopR g_14 15 1 gpref_15_20 g_14 = gr_15_20 := gap_loopR_step gr_15_19_eq grstep_15_20
theorem gr_15_21_eq : addGapBin18.loopR g_14 15 1 gpref_15_21 g_14 = gr_15_21 := gap_loopR_step gr_15_20_eq grstep_15_21
theorem gr_15_22_eq : addGapBin18.loopR g_14 15 1 gpref_15_22 g_14 = gr_15_22 := gap_loopR_step gr_15_21_eq grstep_15_22
theorem gr_15_23_eq : addGapBin18.loopR g_14 15 1 gpref_15_23 g_14 = gr_15_23 := gap_loopR_step gr_15_22_eq grstep_15_23
theorem gr_15_24_eq : addGapBin18.loopR g_14 15 1 gpref_15_24 g_14 = gr_15_24 := gap_loopR_step gr_15_23_eq grstep_15_24
theorem gr_15_25_eq : addGapBin18.loopR g_14 15 1 gpref_15_25 g_14 = gr_15_25 := gap_loopR_step gr_15_24_eq grstep_15_25
theorem gr_15_26_eq : addGapBin18.loopR g_14 15 1 gpref_15_26 g_14 = gr_15_26 := gap_loopR_step gr_15_25_eq grstep_15_26
theorem gr_15_27_eq : addGapBin18.loopR g_14 15 1 gpref_15_27 g_14 = gr_15_27 := gap_loopR_step gr_15_26_eq grstep_15_27
theorem gr_15_28_eq : addGapBin18.loopR g_14 15 1 gpref_15_28 g_14 = gr_15_28 := gap_loopR_step gr_15_27_eq grstep_15_28
theorem gr_15_29_eq : addGapBin18.loopR g_14 15 1 gpref_15_29 g_14 = gr_15_29 := gap_loopR_step gr_15_28_eq grstep_15_29
theorem g_15_eq : runGapDp18 (bins18For 1) 15 1962 = g_15 := runGapDp18_oneBin_of_loopR g_14_eq gnonempty_15 gactive_15 gsurv_15 gcoeffs_15 gr_15_29_eq gfin_15

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
