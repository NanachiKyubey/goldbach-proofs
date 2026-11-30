import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch7
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S345
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S346
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S347
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S348
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S349
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S350
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S351
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S352
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S353
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S354
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S355
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S356
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S357
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S358
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S359
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S360
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S361
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S362
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S363
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S364
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S365
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S366
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S367
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S368
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S369
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S370
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S371
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S372
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S373
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S374
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S375
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S376

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_14_0_eq : addGapBin18.loopR g_13 14 1 gpref_14_0 g_13 = gr_14_0 := grstep_14_0
theorem gr_14_1_eq : addGapBin18.loopR g_13 14 1 gpref_14_1 g_13 = gr_14_1 := gap_loopR_step gr_14_0_eq grstep_14_1
theorem gr_14_2_eq : addGapBin18.loopR g_13 14 1 gpref_14_2 g_13 = gr_14_2 := gap_loopR_step gr_14_1_eq grstep_14_2
theorem gr_14_3_eq : addGapBin18.loopR g_13 14 1 gpref_14_3 g_13 = gr_14_3 := gap_loopR_step gr_14_2_eq grstep_14_3
theorem gr_14_4_eq : addGapBin18.loopR g_13 14 1 gpref_14_4 g_13 = gr_14_4 := gap_loopR_step gr_14_3_eq grstep_14_4
theorem gr_14_5_eq : addGapBin18.loopR g_13 14 1 gpref_14_5 g_13 = gr_14_5 := gap_loopR_step gr_14_4_eq grstep_14_5
theorem gr_14_6_eq : addGapBin18.loopR g_13 14 1 gpref_14_6 g_13 = gr_14_6 := gap_loopR_step gr_14_5_eq grstep_14_6
theorem gr_14_7_eq : addGapBin18.loopR g_13 14 1 gpref_14_7 g_13 = gr_14_7 := gap_loopR_step gr_14_6_eq grstep_14_7
theorem gr_14_8_eq : addGapBin18.loopR g_13 14 1 gpref_14_8 g_13 = gr_14_8 := gap_loopR_step gr_14_7_eq grstep_14_8
theorem gr_14_9_eq : addGapBin18.loopR g_13 14 1 gpref_14_9 g_13 = gr_14_9 := gap_loopR_step gr_14_8_eq grstep_14_9
theorem gr_14_10_eq : addGapBin18.loopR g_13 14 1 gpref_14_10 g_13 = gr_14_10 := gap_loopR_step gr_14_9_eq grstep_14_10
theorem gr_14_11_eq : addGapBin18.loopR g_13 14 1 gpref_14_11 g_13 = gr_14_11 := gap_loopR_step gr_14_10_eq grstep_14_11
theorem gr_14_12_eq : addGapBin18.loopR g_13 14 1 gpref_14_12 g_13 = gr_14_12 := gap_loopR_step gr_14_11_eq grstep_14_12
theorem gr_14_13_eq : addGapBin18.loopR g_13 14 1 gpref_14_13 g_13 = gr_14_13 := gap_loopR_step gr_14_12_eq grstep_14_13
theorem gr_14_14_eq : addGapBin18.loopR g_13 14 1 gpref_14_14 g_13 = gr_14_14 := gap_loopR_step gr_14_13_eq grstep_14_14
theorem gr_14_15_eq : addGapBin18.loopR g_13 14 1 gpref_14_15 g_13 = gr_14_15 := gap_loopR_step gr_14_14_eq grstep_14_15
theorem gr_14_16_eq : addGapBin18.loopR g_13 14 1 gpref_14_16 g_13 = gr_14_16 := gap_loopR_step gr_14_15_eq grstep_14_16
theorem gr_14_17_eq : addGapBin18.loopR g_13 14 1 gpref_14_17 g_13 = gr_14_17 := gap_loopR_step gr_14_16_eq grstep_14_17
theorem gr_14_18_eq : addGapBin18.loopR g_13 14 1 gpref_14_18 g_13 = gr_14_18 := gap_loopR_step gr_14_17_eq grstep_14_18
theorem gr_14_19_eq : addGapBin18.loopR g_13 14 1 gpref_14_19 g_13 = gr_14_19 := gap_loopR_step gr_14_18_eq grstep_14_19
theorem gr_14_20_eq : addGapBin18.loopR g_13 14 1 gpref_14_20 g_13 = gr_14_20 := gap_loopR_step gr_14_19_eq grstep_14_20
theorem gr_14_21_eq : addGapBin18.loopR g_13 14 1 gpref_14_21 g_13 = gr_14_21 := gap_loopR_step gr_14_20_eq grstep_14_21
theorem gr_14_22_eq : addGapBin18.loopR g_13 14 1 gpref_14_22 g_13 = gr_14_22 := gap_loopR_step gr_14_21_eq grstep_14_22
theorem gr_14_23_eq : addGapBin18.loopR g_13 14 1 gpref_14_23 g_13 = gr_14_23 := gap_loopR_step gr_14_22_eq grstep_14_23
theorem gr_14_24_eq : addGapBin18.loopR g_13 14 1 gpref_14_24 g_13 = gr_14_24 := gap_loopR_step gr_14_23_eq grstep_14_24
theorem gr_14_25_eq : addGapBin18.loopR g_13 14 1 gpref_14_25 g_13 = gr_14_25 := gap_loopR_step gr_14_24_eq grstep_14_25
theorem gr_14_26_eq : addGapBin18.loopR g_13 14 1 gpref_14_26 g_13 = gr_14_26 := gap_loopR_step gr_14_25_eq grstep_14_26
theorem gr_14_27_eq : addGapBin18.loopR g_13 14 1 gpref_14_27 g_13 = gr_14_27 := gap_loopR_step gr_14_26_eq grstep_14_27
theorem gr_14_28_eq : addGapBin18.loopR g_13 14 1 gpref_14_28 g_13 = gr_14_28 := gap_loopR_step gr_14_27_eq grstep_14_28
theorem gr_14_29_eq : addGapBin18.loopR g_13 14 1 gpref_14_29 g_13 = gr_14_29 := gap_loopR_step gr_14_28_eq grstep_14_29
theorem gr_14_30_eq : addGapBin18.loopR g_13 14 1 gpref_14_30 g_13 = gr_14_30 := gap_loopR_step gr_14_29_eq grstep_14_30
theorem gr_14_31_eq : addGapBin18.loopR g_13 14 1 gpref_14_31 g_13 = gr_14_31 := gap_loopR_step gr_14_30_eq grstep_14_31
theorem g_14_eq : runGapDp18 (bins18For 1) 14 1962 = g_14 := runGapDp18_oneBin_of_loopR g_13_eq gnonempty_14 gactive_14 gsurv_14 gcoeffs_14 gr_14_31_eq gfin_14

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
