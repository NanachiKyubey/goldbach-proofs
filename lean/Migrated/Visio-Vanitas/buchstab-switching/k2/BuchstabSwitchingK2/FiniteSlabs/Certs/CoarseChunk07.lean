import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk07P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc7_eb_0_len : cc7_eb_0.length = 64 := by decide
private theorem cc7_eb_1_len : cc7_eb_1.length = 64 := by decide
private theorem cc7_eb_2_len : cc7_eb_2.length = 64 := by decide
private theorem cc7_eb_3_len : cc7_eb_3.length = 64 := by decide
private theorem cc7_eb_4_len : cc7_eb_4.length = 64 := by decide
private theorem cc7_eb_5_len : cc7_eb_5.length = 64 := by decide
private theorem cc7_eb_6_len : cc7_eb_6.length = 64 := by decide
private theorem cc7_eb_7_len : cc7_eb_7.length = 64 := by decide
private theorem cc7_eb_8_len : cc7_eb_8.length = 32 := by decide
private theorem cc7_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eb_0_len, List.length_append]) cc7_eb_0_ok cc7_eb_1_ok
private theorem cc7_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eb_0_len, cc7_eb_1_len, List.length_append]) cc7_eall_1_ok cc7_eb_2_ok
private theorem cc7_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, List.length_append]) cc7_eall_2_ok cc7_eb_3_ok
private theorem cc7_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, List.length_append]) cc7_eall_3_ok cc7_eb_4_ok
private theorem cc7_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eall_4, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, cc7_eb_4_len, List.length_append]) cc7_eall_4_ok cc7_eb_5_ok
private theorem cc7_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eall_4, cc7_eall_5, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, cc7_eb_4_len, cc7_eb_5_len, List.length_append]) cc7_eall_5_ok cc7_eb_6_ok
private theorem cc7_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eall_4, cc7_eall_5, cc7_eall_6, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, cc7_eb_4_len, cc7_eb_5_len, cc7_eb_6_len, List.length_append]) cc7_eall_6_ok cc7_eb_7_ok
private theorem cc7_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc7_eall_1, cc7_eall_2, cc7_eall_3, cc7_eall_4, cc7_eall_5, cc7_eall_6, cc7_eall_7, cc7_eb_0_len, cc7_eb_1_len, cc7_eb_2_len, cc7_eb_3_len, cc7_eb_4_len, cc7_eb_5_len, cc7_eb_6_len, cc7_eb_7_len, List.length_append]) cc7_eall_7_ok cc7_eb_8_ok
theorem cc7_envs_ok : checkCoarseEnvList coarseSharedGrids cc7_envTab 0 cc7_envs = true := cc7_eall_8_ok
private def cc7_join_1 : List CoarseCellCertDP := cc7_p00_cells ++ cc7_p01_cells
private theorem cc7_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 41984 cc7_join_1 = true := checkCoarseListDP_append cc7_p00_ok cc7_p01_ok
private def cc7_join_2 : List CoarseCellCertDP := cc7_join_1 ++ cc7_p02_cells
private theorem cc7_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 42560 cc7_join_2 = true := checkCoarseListDP_append cc7_join_1_ok cc7_p02_ok
private def cc7_join_3 : List CoarseCellCertDP := cc7_join_2 ++ cc7_p03_cells
private theorem cc7_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 43264 cc7_join_3 = true := checkCoarseListDP_append cc7_join_2_ok cc7_p03_ok
private def cc7_join_4 : List CoarseCellCertDP := cc7_join_3 ++ cc7_p04_cells
private theorem cc7_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 44032 cc7_join_4 = true := checkCoarseListDP_append cc7_join_3_ok cc7_p04_ok
private def cc7_join_5 : List CoarseCellCertDP := cc7_join_4 ++ cc7_p05_cells
private theorem cc7_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 44800 cc7_join_5 = true := checkCoarseListDP_append cc7_join_4_ok cc7_p05_ok
private def cc7_join_6 : List CoarseCellCertDP := cc7_join_5 ++ cc7_p06_cells
private theorem cc7_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 45568 cc7_join_6 = true := checkCoarseListDP_append cc7_join_5_ok cc7_p06_ok
private def cc7_join_7 : List CoarseCellCertDP := cc7_join_6 ++ cc7_p07_cells
private theorem cc7_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 46336 cc7_join_7 = true := checkCoarseListDP_append cc7_join_6_ok cc7_p07_ok
private def cc7_join_8 : List CoarseCellCertDP := cc7_join_7 ++ cc7_p08_cells
private theorem cc7_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 47104 cc7_join_8 = true := checkCoarseListDP_append cc7_join_7_ok cc7_p08_ok
private def cc7_join_9 : List CoarseCellCertDP := cc7_join_8 ++ cc7_p09_cells
private theorem cc7_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 47872 cc7_join_9 = true := checkCoarseListDP_append cc7_join_8_ok cc7_p09_ok
private def cc7_join_10 : List CoarseCellCertDP := cc7_join_9 ++ cc7_p10_cells
private theorem cc7_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 48640 cc7_join_10 = true := checkCoarseListDP_append cc7_join_9_ok cc7_p10_ok
private def cc7_join_11 : List CoarseCellCertDP := cc7_join_10 ++ cc7_p11_cells
private theorem cc7_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 49408 cc7_join_11 = true := checkCoarseListDP_append cc7_join_10_ok cc7_p11_ok
private def cc7_join_12 : List CoarseCellCertDP := cc7_join_11 ++ cc7_p12_cells
private theorem cc7_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 50176 cc7_join_12 = true := checkCoarseListDP_append cc7_join_11_ok cc7_p12_ok
private def cc7_join_13 : List CoarseCellCertDP := cc7_join_12 ++ cc7_p13_cells
private theorem cc7_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 50944 cc7_join_13 = true := checkCoarseListDP_append cc7_join_12_ok cc7_p13_ok
private def cc7_join_14 : List CoarseCellCertDP := cc7_join_13 ++ cc7_p14_cells
private theorem cc7_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 51712 cc7_join_14 = true := checkCoarseListDP_append cc7_join_13_ok cc7_p14_ok
private def cc7_join_15 : List CoarseCellCertDP := cc7_join_14 ++ cc7_p15_cells
private theorem cc7_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 52480 cc7_join_15 = true := checkCoarseListDP_append cc7_join_14_ok cc7_p15_ok
private def cc7_join_16 : List CoarseCellCertDP := cc7_join_15 ++ cc7_p16_cells
private theorem cc7_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 53248 cc7_join_16 = true := checkCoarseListDP_append cc7_join_15_ok cc7_p16_ok
private def cc7_join_17 : List CoarseCellCertDP := cc7_join_16 ++ cc7_p17_cells
private theorem cc7_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 54016 cc7_join_17 = true := checkCoarseListDP_append cc7_join_16_ok cc7_p17_ok
private def cc7_join_18 : List CoarseCellCertDP := cc7_join_17 ++ cc7_p18_cells
private theorem cc7_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 54784 cc7_join_18 = true := checkCoarseListDP_append cc7_join_17_ok cc7_p18_ok
private def cc7_join_19 : List CoarseCellCertDP := cc7_join_18 ++ cc7_p19_cells
private theorem cc7_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 55552 cc7_join_19 = true := checkCoarseListDP_append cc7_join_18_ok cc7_p19_ok
private def cc7_join_20 : List CoarseCellCertDP := cc7_join_19 ++ cc7_p20_cells
private theorem cc7_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 56320 cc7_join_20 = true := checkCoarseListDP_append cc7_join_19_ok cc7_p20_ok
private def cc7_join_21 : List CoarseCellCertDP := cc7_join_20 ++ cc7_p21_cells
private theorem cc7_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 57088 cc7_join_21 = true := checkCoarseListDP_append cc7_join_20_ok cc7_p21_ok
private def cc7_join_22 : List CoarseCellCertDP := cc7_join_21 ++ cc7_p22_cells
private theorem cc7_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc7_envTab 40832 57600 cc7_join_22 = true := checkCoarseListDP_append cc7_join_21_ok cc7_p22_ok
def coarseChunk_07 : CoarseChunkBundleDP := ⟨40832, 57600, cc7_envTab, cc7_envs, cc7_join_22⟩
theorem coarseChunk_07_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_07 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_07, Bool.and_eq_true]
  exact ⟨⟨cc7_envTab_size, cc7_envs_ok⟩, cc7_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
