import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S461
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S462
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S463
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S464
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S465
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S466
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S467
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S468
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S469
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S470
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S471
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S472
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S473
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S474
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S475
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S476
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S477
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S478
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S479
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S480
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S481
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S482
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S483
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S484
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S485
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S486
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S487
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S488
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S489
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S490
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S491
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S492
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S493
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S494
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S495
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S496
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S497
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S498
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S499
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S500
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S501
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S502
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S503
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S504
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S505
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S506
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S507
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S508

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_18_0_eq : addGapBin18.loopR g_17 18 1 gpref_18_0 g_17 = gr_18_0 := grstep_18_0
theorem gr_18_1_eq : addGapBin18.loopR g_17 18 1 gpref_18_1 g_17 = gr_18_1 := gap_loopR_step gr_18_0_eq grstep_18_1
theorem gr_18_2_eq : addGapBin18.loopR g_17 18 1 gpref_18_2 g_17 = gr_18_2 := gap_loopR_step gr_18_1_eq grstep_18_2
theorem gr_18_3_eq : addGapBin18.loopR g_17 18 1 gpref_18_3 g_17 = gr_18_3 := gap_loopR_step gr_18_2_eq grstep_18_3
theorem gr_18_4_eq : addGapBin18.loopR g_17 18 1 gpref_18_4 g_17 = gr_18_4 := gap_loopR_step gr_18_3_eq grstep_18_4
theorem gr_18_5_eq : addGapBin18.loopR g_17 18 1 gpref_18_5 g_17 = gr_18_5 := gap_loopR_step gr_18_4_eq grstep_18_5
theorem gr_18_6_eq : addGapBin18.loopR g_17 18 1 gpref_18_6 g_17 = gr_18_6 := gap_loopR_step gr_18_5_eq grstep_18_6
theorem gr_18_7_eq : addGapBin18.loopR g_17 18 1 gpref_18_7 g_17 = gr_18_7 := gap_loopR_step gr_18_6_eq grstep_18_7
theorem gr_18_8_eq : addGapBin18.loopR g_17 18 1 gpref_18_8 g_17 = gr_18_8 := gap_loopR_step gr_18_7_eq grstep_18_8
theorem gr_18_9_eq : addGapBin18.loopR g_17 18 1 gpref_18_9 g_17 = gr_18_9 := gap_loopR_step gr_18_8_eq grstep_18_9
theorem gr_18_10_eq : addGapBin18.loopR g_17 18 1 gpref_18_10 g_17 = gr_18_10 := gap_loopR_step gr_18_9_eq grstep_18_10
theorem gr_18_11_eq : addGapBin18.loopR g_17 18 1 gpref_18_11 g_17 = gr_18_11 := gap_loopR_step gr_18_10_eq grstep_18_11
theorem gr_18_12_eq : addGapBin18.loopR g_17 18 1 gpref_18_12 g_17 = gr_18_12 := gap_loopR_step gr_18_11_eq grstep_18_12
theorem gr_18_13_eq : addGapBin18.loopR g_17 18 1 gpref_18_13 g_17 = gr_18_13 := gap_loopR_step gr_18_12_eq grstep_18_13
theorem gr_18_14_eq : addGapBin18.loopR g_17 18 1 gpref_18_14 g_17 = gr_18_14 := gap_loopR_step gr_18_13_eq grstep_18_14
theorem gr_18_15_eq : addGapBin18.loopR g_17 18 1 gpref_18_15 g_17 = gr_18_15 := gap_loopR_step gr_18_14_eq grstep_18_15
theorem gr_18_16_eq : addGapBin18.loopR g_17 18 1 gpref_18_16 g_17 = gr_18_16 := gap_loopR_step gr_18_15_eq grstep_18_16
theorem gr_18_17_eq : addGapBin18.loopR g_17 18 1 gpref_18_17 g_17 = gr_18_17 := gap_loopR_step gr_18_16_eq grstep_18_17
theorem gr_18_18_eq : addGapBin18.loopR g_17 18 1 gpref_18_18 g_17 = gr_18_18 := gap_loopR_step gr_18_17_eq grstep_18_18
theorem gr_18_19_eq : addGapBin18.loopR g_17 18 1 gpref_18_19 g_17 = gr_18_19 := gap_loopR_step gr_18_18_eq grstep_18_19
theorem gr_18_20_eq : addGapBin18.loopR g_17 18 1 gpref_18_20 g_17 = gr_18_20 := gap_loopR_step gr_18_19_eq grstep_18_20
theorem gr_18_21_eq : addGapBin18.loopR g_17 18 1 gpref_18_21 g_17 = gr_18_21 := gap_loopR_step gr_18_20_eq grstep_18_21
theorem gr_18_22_eq : addGapBin18.loopR g_17 18 1 gpref_18_22 g_17 = gr_18_22 := gap_loopR_step gr_18_21_eq grstep_18_22
theorem gr_18_23_eq : addGapBin18.loopR g_17 18 1 gpref_18_23 g_17 = gr_18_23 := gap_loopR_step gr_18_22_eq grstep_18_23
theorem gr_18_24_eq : addGapBin18.loopR g_17 18 1 gpref_18_24 g_17 = gr_18_24 := gap_loopR_step gr_18_23_eq grstep_18_24
theorem g_18_eq : runGapDp18 (bins18For 1) 18 1962 = g_18 := runGapDp18_oneBin_of_loopR g_17_eq gnonempty_18 gactive_18 gsurv_18 gcoeffs_18 gr_18_24_eq gfin_18
theorem gr_19_0_eq : addGapBin18.loopR g_18 19 1 gpref_19_0 g_18 = gr_19_0 := grstep_19_0
theorem gr_19_1_eq : addGapBin18.loopR g_18 19 1 gpref_19_1 g_18 = gr_19_1 := gap_loopR_step gr_19_0_eq grstep_19_1
theorem gr_19_2_eq : addGapBin18.loopR g_18 19 1 gpref_19_2 g_18 = gr_19_2 := gap_loopR_step gr_19_1_eq grstep_19_2
theorem gr_19_3_eq : addGapBin18.loopR g_18 19 1 gpref_19_3 g_18 = gr_19_3 := gap_loopR_step gr_19_2_eq grstep_19_3
theorem gr_19_4_eq : addGapBin18.loopR g_18 19 1 gpref_19_4 g_18 = gr_19_4 := gap_loopR_step gr_19_3_eq grstep_19_4
theorem gr_19_5_eq : addGapBin18.loopR g_18 19 1 gpref_19_5 g_18 = gr_19_5 := gap_loopR_step gr_19_4_eq grstep_19_5
theorem gr_19_6_eq : addGapBin18.loopR g_18 19 1 gpref_19_6 g_18 = gr_19_6 := gap_loopR_step gr_19_5_eq grstep_19_6
theorem gr_19_7_eq : addGapBin18.loopR g_18 19 1 gpref_19_7 g_18 = gr_19_7 := gap_loopR_step gr_19_6_eq grstep_19_7
theorem gr_19_8_eq : addGapBin18.loopR g_18 19 1 gpref_19_8 g_18 = gr_19_8 := gap_loopR_step gr_19_7_eq grstep_19_8
theorem gr_19_9_eq : addGapBin18.loopR g_18 19 1 gpref_19_9 g_18 = gr_19_9 := gap_loopR_step gr_19_8_eq grstep_19_9
theorem gr_19_10_eq : addGapBin18.loopR g_18 19 1 gpref_19_10 g_18 = gr_19_10 := gap_loopR_step gr_19_9_eq grstep_19_10
theorem gr_19_11_eq : addGapBin18.loopR g_18 19 1 gpref_19_11 g_18 = gr_19_11 := gap_loopR_step gr_19_10_eq grstep_19_11
theorem gr_19_12_eq : addGapBin18.loopR g_18 19 1 gpref_19_12 g_18 = gr_19_12 := gap_loopR_step gr_19_11_eq grstep_19_12
theorem gr_19_13_eq : addGapBin18.loopR g_18 19 1 gpref_19_13 g_18 = gr_19_13 := gap_loopR_step gr_19_12_eq grstep_19_13
theorem gr_19_14_eq : addGapBin18.loopR g_18 19 1 gpref_19_14 g_18 = gr_19_14 := gap_loopR_step gr_19_13_eq grstep_19_14
theorem gr_19_15_eq : addGapBin18.loopR g_18 19 1 gpref_19_15 g_18 = gr_19_15 := gap_loopR_step gr_19_14_eq grstep_19_15
theorem gr_19_16_eq : addGapBin18.loopR g_18 19 1 gpref_19_16 g_18 = gr_19_16 := gap_loopR_step gr_19_15_eq grstep_19_16
theorem gr_19_17_eq : addGapBin18.loopR g_18 19 1 gpref_19_17 g_18 = gr_19_17 := gap_loopR_step gr_19_16_eq grstep_19_17
theorem gr_19_18_eq : addGapBin18.loopR g_18 19 1 gpref_19_18 g_18 = gr_19_18 := gap_loopR_step gr_19_17_eq grstep_19_18
theorem gr_19_19_eq : addGapBin18.loopR g_18 19 1 gpref_19_19 g_18 = gr_19_19 := gap_loopR_step gr_19_18_eq grstep_19_19
theorem gr_19_20_eq : addGapBin18.loopR g_18 19 1 gpref_19_20 g_18 = gr_19_20 := gap_loopR_step gr_19_19_eq grstep_19_20
theorem gr_19_21_eq : addGapBin18.loopR g_18 19 1 gpref_19_21 g_18 = gr_19_21 := gap_loopR_step gr_19_20_eq grstep_19_21
theorem gr_19_22_eq : addGapBin18.loopR g_18 19 1 gpref_19_22 g_18 = gr_19_22 := gap_loopR_step gr_19_21_eq grstep_19_22
theorem g_19_eq : runGapDp18 (bins18For 1) 19 1962 = g_19 := runGapDp18_oneBin_of_loopR g_18_eq gnonempty_19 gactive_19 gsurv_19 gcoeffs_19 gr_19_22_eq gfin_19

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
