import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S41
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S42
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S43
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S44
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S45
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S46
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S47
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S48
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S49
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S50
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S51
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S52
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S53
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S54
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S55
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S56
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S57
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S58
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S59
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S60
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S61
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S62
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S63
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S64
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S65
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S66
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S67
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S68
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S69
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S70
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S71
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S72
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S73
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S74
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S75
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S76
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S77
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S78
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S79
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S80
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_S81

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem gr_7_0_eq : addGapBin18.loopR g_6 7 1 gpref_7_0 g_6 = gr_7_0 := grstep_7_0
theorem gr_7_1_eq : addGapBin18.loopR g_6 7 1 gpref_7_1 g_6 = gr_7_1 := gap_loopR_step gr_7_0_eq grstep_7_1
theorem gr_7_2_eq : addGapBin18.loopR g_6 7 1 gpref_7_2 g_6 = gr_7_2 := gap_loopR_step gr_7_1_eq grstep_7_2
theorem gr_7_3_eq : addGapBin18.loopR g_6 7 1 gpref_7_3 g_6 = gr_7_3 := gap_loopR_step gr_7_2_eq grstep_7_3
theorem gr_7_4_eq : addGapBin18.loopR g_6 7 1 gpref_7_4 g_6 = gr_7_4 := gap_loopR_step gr_7_3_eq grstep_7_4
theorem gr_7_5_eq : addGapBin18.loopR g_6 7 1 gpref_7_5 g_6 = gr_7_5 := gap_loopR_step gr_7_4_eq grstep_7_5
theorem gr_7_6_eq : addGapBin18.loopR g_6 7 1 gpref_7_6 g_6 = gr_7_6 := gap_loopR_step gr_7_5_eq grstep_7_6
theorem gr_7_7_eq : addGapBin18.loopR g_6 7 1 gpref_7_7 g_6 = gr_7_7 := gap_loopR_step gr_7_6_eq grstep_7_7
theorem gr_7_8_eq : addGapBin18.loopR g_6 7 1 gpref_7_8 g_6 = gr_7_8 := gap_loopR_step gr_7_7_eq grstep_7_8
theorem gr_7_9_eq : addGapBin18.loopR g_6 7 1 gpref_7_9 g_6 = gr_7_9 := gap_loopR_step gr_7_8_eq grstep_7_9
theorem gr_7_10_eq : addGapBin18.loopR g_6 7 1 gpref_7_10 g_6 = gr_7_10 := gap_loopR_step gr_7_9_eq grstep_7_10
theorem gr_7_11_eq : addGapBin18.loopR g_6 7 1 gpref_7_11 g_6 = gr_7_11 := gap_loopR_step gr_7_10_eq grstep_7_11
theorem gr_7_12_eq : addGapBin18.loopR g_6 7 1 gpref_7_12 g_6 = gr_7_12 := gap_loopR_step gr_7_11_eq grstep_7_12
theorem gr_7_13_eq : addGapBin18.loopR g_6 7 1 gpref_7_13 g_6 = gr_7_13 := gap_loopR_step gr_7_12_eq grstep_7_13
theorem gr_7_14_eq : addGapBin18.loopR g_6 7 1 gpref_7_14 g_6 = gr_7_14 := gap_loopR_step gr_7_13_eq grstep_7_14
theorem gr_7_15_eq : addGapBin18.loopR g_6 7 1 gpref_7_15 g_6 = gr_7_15 := gap_loopR_step gr_7_14_eq grstep_7_15
theorem gr_7_16_eq : addGapBin18.loopR g_6 7 1 gpref_7_16 g_6 = gr_7_16 := gap_loopR_step gr_7_15_eq grstep_7_16
theorem gr_7_17_eq : addGapBin18.loopR g_6 7 1 gpref_7_17 g_6 = gr_7_17 := gap_loopR_step gr_7_16_eq grstep_7_17
theorem gr_7_18_eq : addGapBin18.loopR g_6 7 1 gpref_7_18 g_6 = gr_7_18 := gap_loopR_step gr_7_17_eq grstep_7_18
theorem gr_7_19_eq : addGapBin18.loopR g_6 7 1 gpref_7_19 g_6 = gr_7_19 := gap_loopR_step gr_7_18_eq grstep_7_19
theorem gr_7_20_eq : addGapBin18.loopR g_6 7 1 gpref_7_20 g_6 = gr_7_20 := gap_loopR_step gr_7_19_eq grstep_7_20
theorem gr_7_21_eq : addGapBin18.loopR g_6 7 1 gpref_7_21 g_6 = gr_7_21 := gap_loopR_step gr_7_20_eq grstep_7_21
theorem gr_7_22_eq : addGapBin18.loopR g_6 7 1 gpref_7_22 g_6 = gr_7_22 := gap_loopR_step gr_7_21_eq grstep_7_22
theorem gr_7_23_eq : addGapBin18.loopR g_6 7 1 gpref_7_23 g_6 = gr_7_23 := gap_loopR_step gr_7_22_eq grstep_7_23
theorem gr_7_24_eq : addGapBin18.loopR g_6 7 1 gpref_7_24 g_6 = gr_7_24 := gap_loopR_step gr_7_23_eq grstep_7_24
theorem gr_7_25_eq : addGapBin18.loopR g_6 7 1 gpref_7_25 g_6 = gr_7_25 := gap_loopR_step gr_7_24_eq grstep_7_25
theorem gr_7_26_eq : addGapBin18.loopR g_6 7 1 gpref_7_26 g_6 = gr_7_26 := gap_loopR_step gr_7_25_eq grstep_7_26
theorem gr_7_27_eq : addGapBin18.loopR g_6 7 1 gpref_7_27 g_6 = gr_7_27 := gap_loopR_step gr_7_26_eq grstep_7_27
theorem gr_7_28_eq : addGapBin18.loopR g_6 7 1 gpref_7_28 g_6 = gr_7_28 := gap_loopR_step gr_7_27_eq grstep_7_28
theorem gr_7_29_eq : addGapBin18.loopR g_6 7 1 gpref_7_29 g_6 = gr_7_29 := gap_loopR_step gr_7_28_eq grstep_7_29
theorem gr_7_30_eq : addGapBin18.loopR g_6 7 1 gpref_7_30 g_6 = gr_7_30 := gap_loopR_step gr_7_29_eq grstep_7_30
theorem gr_7_31_eq : addGapBin18.loopR g_6 7 1 gpref_7_31 g_6 = gr_7_31 := gap_loopR_step gr_7_30_eq grstep_7_31
theorem gr_7_32_eq : addGapBin18.loopR g_6 7 1 gpref_7_32 g_6 = gr_7_32 := gap_loopR_step gr_7_31_eq grstep_7_32
theorem gr_7_33_eq : addGapBin18.loopR g_6 7 1 gpref_7_33 g_6 = gr_7_33 := gap_loopR_step gr_7_32_eq grstep_7_33
theorem gr_7_34_eq : addGapBin18.loopR g_6 7 1 gpref_7_34 g_6 = gr_7_34 := gap_loopR_step gr_7_33_eq grstep_7_34
theorem gr_7_35_eq : addGapBin18.loopR g_6 7 1 gpref_7_35 g_6 = gr_7_35 := gap_loopR_step gr_7_34_eq grstep_7_35
theorem gr_7_36_eq : addGapBin18.loopR g_6 7 1 gpref_7_36 g_6 = gr_7_36 := gap_loopR_step gr_7_35_eq grstep_7_36
theorem gr_7_37_eq : addGapBin18.loopR g_6 7 1 gpref_7_37 g_6 = gr_7_37 := gap_loopR_step gr_7_36_eq grstep_7_37
theorem gr_7_38_eq : addGapBin18.loopR g_6 7 1 gpref_7_38 g_6 = gr_7_38 := gap_loopR_step gr_7_37_eq grstep_7_38
theorem gr_7_39_eq : addGapBin18.loopR g_6 7 1 gpref_7_39 g_6 = gr_7_39 := gap_loopR_step gr_7_38_eq grstep_7_39
theorem gr_7_40_eq : addGapBin18.loopR g_6 7 1 gpref_7_40 g_6 = gr_7_40 := gap_loopR_step gr_7_39_eq grstep_7_40
theorem g_7_eq : runGapDp18 (bins18For 1) 7 1962 = g_7 := runGapDp18_oneBin_of_loopR g_6_eq gnonempty_7 gactive_7 gsurv_7 gcoeffs_7 gr_7_40_eq gfin_7

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
