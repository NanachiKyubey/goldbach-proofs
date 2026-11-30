import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc6_eb_0_len : cc6_eb_0.length = 64 := by decide
private theorem cc6_eb_1_len : cc6_eb_1.length = 64 := by decide
private theorem cc6_eb_2_len : cc6_eb_2.length = 64 := by decide
private theorem cc6_eb_3_len : cc6_eb_3.length = 64 := by decide
private theorem cc6_eb_4_len : cc6_eb_4.length = 64 := by decide
private theorem cc6_eb_5_len : cc6_eb_5.length = 64 := by decide
private theorem cc6_eb_6_len : cc6_eb_6.length = 64 := by decide
private theorem cc6_eb_7_len : cc6_eb_7.length = 64 := by decide
private theorem cc6_eb_8_len : cc6_eb_8.length = 40 := by decide
private theorem cc6_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eb_0_len, List.length_append]) cc6_eb_0_ok cc6_eb_1_ok
private theorem cc6_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eb_0_len, cc6_eb_1_len, List.length_append]) cc6_eall_1_ok cc6_eb_2_ok
private theorem cc6_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, List.length_append]) cc6_eall_2_ok cc6_eb_3_ok
private theorem cc6_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, List.length_append]) cc6_eall_3_ok cc6_eb_4_ok
private theorem cc6_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eall_4, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, cc6_eb_4_len, List.length_append]) cc6_eall_4_ok cc6_eb_5_ok
private theorem cc6_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eall_4, cc6_eall_5, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, cc6_eb_4_len, cc6_eb_5_len, List.length_append]) cc6_eall_5_ok cc6_eb_6_ok
private theorem cc6_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eall_4, cc6_eall_5, cc6_eall_6, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, cc6_eb_4_len, cc6_eb_5_len, cc6_eb_6_len, List.length_append]) cc6_eall_6_ok cc6_eb_7_ok
private theorem cc6_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc6_eall_1, cc6_eall_2, cc6_eall_3, cc6_eall_4, cc6_eall_5, cc6_eall_6, cc6_eall_7, cc6_eb_0_len, cc6_eb_1_len, cc6_eb_2_len, cc6_eb_3_len, cc6_eb_4_len, cc6_eb_5_len, cc6_eb_6_len, cc6_eb_7_len, List.length_append]) cc6_eall_7_ok cc6_eb_8_ok
theorem cc6_envs_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 0 cc6_envs = true := cc6_eall_8_ok
private def cc6_join_1 : List CoarseCellCertDP := cc6_p00_cells ++ cc6_p01_cells
private theorem cc6_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 29824 cc6_join_1 = true := checkCoarseListDP_append cc6_p00_ok cc6_p01_ok
private def cc6_join_2 : List CoarseCellCertDP := cc6_join_1 ++ cc6_p02_cells
private theorem cc6_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 30208 cc6_join_2 = true := checkCoarseListDP_append cc6_join_1_ok cc6_p02_ok
private def cc6_join_3 : List CoarseCellCertDP := cc6_join_2 ++ cc6_p03_cells
private theorem cc6_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 30592 cc6_join_3 = true := checkCoarseListDP_append cc6_join_2_ok cc6_p03_ok
private def cc6_join_4 : List CoarseCellCertDP := cc6_join_3 ++ cc6_p04_cells
private theorem cc6_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 30976 cc6_join_4 = true := checkCoarseListDP_append cc6_join_3_ok cc6_p04_ok
private def cc6_join_5 : List CoarseCellCertDP := cc6_join_4 ++ cc6_p05_cells
private theorem cc6_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 31360 cc6_join_5 = true := checkCoarseListDP_append cc6_join_4_ok cc6_p05_ok
private def cc6_join_6 : List CoarseCellCertDP := cc6_join_5 ++ cc6_p06_cells
private theorem cc6_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 31744 cc6_join_6 = true := checkCoarseListDP_append cc6_join_5_ok cc6_p06_ok
private def cc6_join_7 : List CoarseCellCertDP := cc6_join_6 ++ cc6_p07_cells
private theorem cc6_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 32192 cc6_join_7 = true := checkCoarseListDP_append cc6_join_6_ok cc6_p07_ok
private def cc6_join_8 : List CoarseCellCertDP := cc6_join_7 ++ cc6_p08_cells
private theorem cc6_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 32768 cc6_join_8 = true := checkCoarseListDP_append cc6_join_7_ok cc6_p08_ok
private def cc6_join_9 : List CoarseCellCertDP := cc6_join_8 ++ cc6_p09_cells
private theorem cc6_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 33344 cc6_join_9 = true := checkCoarseListDP_append cc6_join_8_ok cc6_p09_ok
private def cc6_join_10 : List CoarseCellCertDP := cc6_join_9 ++ cc6_p10_cells
private theorem cc6_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 33920 cc6_join_10 = true := checkCoarseListDP_append cc6_join_9_ok cc6_p10_ok
private def cc6_join_11 : List CoarseCellCertDP := cc6_join_10 ++ cc6_p11_cells
private theorem cc6_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 34496 cc6_join_11 = true := checkCoarseListDP_append cc6_join_10_ok cc6_p11_ok
private def cc6_join_12 : List CoarseCellCertDP := cc6_join_11 ++ cc6_p12_cells
private theorem cc6_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 35072 cc6_join_12 = true := checkCoarseListDP_append cc6_join_11_ok cc6_p12_ok
private def cc6_join_13 : List CoarseCellCertDP := cc6_join_12 ++ cc6_p13_cells
private theorem cc6_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 35648 cc6_join_13 = true := checkCoarseListDP_append cc6_join_12_ok cc6_p13_ok
private def cc6_join_14 : List CoarseCellCertDP := cc6_join_13 ++ cc6_p14_cells
private theorem cc6_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 36224 cc6_join_14 = true := checkCoarseListDP_append cc6_join_13_ok cc6_p14_ok
private def cc6_join_15 : List CoarseCellCertDP := cc6_join_14 ++ cc6_p15_cells
private theorem cc6_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 36800 cc6_join_15 = true := checkCoarseListDP_append cc6_join_14_ok cc6_p15_ok
private def cc6_join_16 : List CoarseCellCertDP := cc6_join_15 ++ cc6_p16_cells
private theorem cc6_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 37376 cc6_join_16 = true := checkCoarseListDP_append cc6_join_15_ok cc6_p16_ok
private def cc6_join_17 : List CoarseCellCertDP := cc6_join_16 ++ cc6_p17_cells
private theorem cc6_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 37952 cc6_join_17 = true := checkCoarseListDP_append cc6_join_16_ok cc6_p17_ok
private def cc6_join_18 : List CoarseCellCertDP := cc6_join_17 ++ cc6_p18_cells
private theorem cc6_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 38528 cc6_join_18 = true := checkCoarseListDP_append cc6_join_17_ok cc6_p18_ok
private def cc6_join_19 : List CoarseCellCertDP := cc6_join_18 ++ cc6_p19_cells
private theorem cc6_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 39104 cc6_join_19 = true := checkCoarseListDP_append cc6_join_18_ok cc6_p19_ok
private def cc6_join_20 : List CoarseCellCertDP := cc6_join_19 ++ cc6_p20_cells
private theorem cc6_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 39680 cc6_join_20 = true := checkCoarseListDP_append cc6_join_19_ok cc6_p20_ok
private def cc6_join_21 : List CoarseCellCertDP := cc6_join_20 ++ cc6_p21_cells
private theorem cc6_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 40256 cc6_join_21 = true := checkCoarseListDP_append cc6_join_20_ok cc6_p21_ok
private def cc6_join_22 : List CoarseCellCertDP := cc6_join_21 ++ cc6_p22_cells
private theorem cc6_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc6_envTab 29056 40832 cc6_join_22 = true := checkCoarseListDP_append cc6_join_21_ok cc6_p22_ok
def coarseChunk_06 : CoarseChunkBundleDP := ⟨29056, 40832, cc6_envTab, cc6_envs, cc6_join_22⟩
theorem coarseChunk_06_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_06 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_06, Bool.and_eq_true]
  exact ⟨⟨cc6_envTab_size, cc6_envs_ok⟩, cc6_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
