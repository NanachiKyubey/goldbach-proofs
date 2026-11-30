import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk04P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc4_eb_0_len : cc4_eb_0.length = 64 := by decide
private theorem cc4_eb_1_len : cc4_eb_1.length = 64 := by decide
private theorem cc4_eb_2_len : cc4_eb_2.length = 64 := by decide
private theorem cc4_eb_3_len : cc4_eb_3.length = 64 := by decide
private theorem cc4_eb_4_len : cc4_eb_4.length = 64 := by decide
private theorem cc4_eb_5_len : cc4_eb_5.length = 64 := by decide
private theorem cc4_eb_6_len : cc4_eb_6.length = 64 := by decide
private theorem cc4_eb_7_len : cc4_eb_7.length = 64 := by decide
private theorem cc4_eb_8_len : cc4_eb_8.length = 40 := by decide
private theorem cc4_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eb_0_len, List.length_append]) cc4_eb_0_ok cc4_eb_1_ok
private theorem cc4_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eb_0_len, cc4_eb_1_len, List.length_append]) cc4_eall_1_ok cc4_eb_2_ok
private theorem cc4_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, List.length_append]) cc4_eall_2_ok cc4_eb_3_ok
private theorem cc4_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, List.length_append]) cc4_eall_3_ok cc4_eb_4_ok
private theorem cc4_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eall_4, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, cc4_eb_4_len, List.length_append]) cc4_eall_4_ok cc4_eb_5_ok
private theorem cc4_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eall_4, cc4_eall_5, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, cc4_eb_4_len, cc4_eb_5_len, List.length_append]) cc4_eall_5_ok cc4_eb_6_ok
private theorem cc4_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eall_4, cc4_eall_5, cc4_eall_6, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, cc4_eb_4_len, cc4_eb_5_len, cc4_eb_6_len, List.length_append]) cc4_eall_6_ok cc4_eb_7_ok
private theorem cc4_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc4_eall_1, cc4_eall_2, cc4_eall_3, cc4_eall_4, cc4_eall_5, cc4_eall_6, cc4_eall_7, cc4_eb_0_len, cc4_eb_1_len, cc4_eb_2_len, cc4_eb_3_len, cc4_eb_4_len, cc4_eb_5_len, cc4_eb_6_len, cc4_eb_7_len, List.length_append]) cc4_eall_7_ok cc4_eb_8_ok
theorem cc4_envs_ok : checkCoarseEnvList coarseSharedGrids cc4_envTab 0 cc4_envs = true := cc4_eall_8_ok
private def cc4_join_1 : List CoarseCellCertDP := cc4_p00_cells ++ cc4_p01_cells
private theorem cc4_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 14976 cc4_join_1 = true := checkCoarseListDP_append cc4_p00_ok cc4_p01_ok
private def cc4_join_2 : List CoarseCellCertDP := cc4_join_1 ++ cc4_p02_cells
private theorem cc4_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 15168 cc4_join_2 = true := checkCoarseListDP_append cc4_join_1_ok cc4_p02_ok
private def cc4_join_3 : List CoarseCellCertDP := cc4_join_2 ++ cc4_p03_cells
private theorem cc4_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 15360 cc4_join_3 = true := checkCoarseListDP_append cc4_join_2_ok cc4_p03_ok
private def cc4_join_4 : List CoarseCellCertDP := cc4_join_3 ++ cc4_p04_cells
private theorem cc4_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 15552 cc4_join_4 = true := checkCoarseListDP_append cc4_join_3_ok cc4_p04_ok
private def cc4_join_5 : List CoarseCellCertDP := cc4_join_4 ++ cc4_p05_cells
private theorem cc4_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 15744 cc4_join_5 = true := checkCoarseListDP_append cc4_join_4_ok cc4_p05_ok
private def cc4_join_6 : List CoarseCellCertDP := cc4_join_5 ++ cc4_p06_cells
private theorem cc4_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 15936 cc4_join_6 = true := checkCoarseListDP_append cc4_join_5_ok cc4_p06_ok
private def cc4_join_7 : List CoarseCellCertDP := cc4_join_6 ++ cc4_p07_cells
private theorem cc4_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 16192 cc4_join_7 = true := checkCoarseListDP_append cc4_join_6_ok cc4_p07_ok
private def cc4_join_8 : List CoarseCellCertDP := cc4_join_7 ++ cc4_p08_cells
private theorem cc4_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 16480 cc4_join_8 = true := checkCoarseListDP_append cc4_join_7_ok cc4_p08_ok
private def cc4_join_9 : List CoarseCellCertDP := cc4_join_8 ++ cc4_p09_cells
private theorem cc4_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 16768 cc4_join_9 = true := checkCoarseListDP_append cc4_join_8_ok cc4_p09_ok
private def cc4_join_10 : List CoarseCellCertDP := cc4_join_9 ++ cc4_p10_cells
private theorem cc4_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 17056 cc4_join_10 = true := checkCoarseListDP_append cc4_join_9_ok cc4_p10_ok
private def cc4_join_11 : List CoarseCellCertDP := cc4_join_10 ++ cc4_p11_cells
private theorem cc4_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 17344 cc4_join_11 = true := checkCoarseListDP_append cc4_join_10_ok cc4_p11_ok
private def cc4_join_12 : List CoarseCellCertDP := cc4_join_11 ++ cc4_p12_cells
private theorem cc4_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 17632 cc4_join_12 = true := checkCoarseListDP_append cc4_join_11_ok cc4_p12_ok
private def cc4_join_13 : List CoarseCellCertDP := cc4_join_12 ++ cc4_p13_cells
private theorem cc4_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 17920 cc4_join_13 = true := checkCoarseListDP_append cc4_join_12_ok cc4_p13_ok
private def cc4_join_14 : List CoarseCellCertDP := cc4_join_13 ++ cc4_p14_cells
private theorem cc4_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 18208 cc4_join_14 = true := checkCoarseListDP_append cc4_join_13_ok cc4_p14_ok
private def cc4_join_15 : List CoarseCellCertDP := cc4_join_14 ++ cc4_p15_cells
private theorem cc4_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 18496 cc4_join_15 = true := checkCoarseListDP_append cc4_join_14_ok cc4_p15_ok
private def cc4_join_16 : List CoarseCellCertDP := cc4_join_15 ++ cc4_p16_cells
private theorem cc4_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 18784 cc4_join_16 = true := checkCoarseListDP_append cc4_join_15_ok cc4_p16_ok
private def cc4_join_17 : List CoarseCellCertDP := cc4_join_16 ++ cc4_p17_cells
private theorem cc4_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 19072 cc4_join_17 = true := checkCoarseListDP_append cc4_join_16_ok cc4_p17_ok
private def cc4_join_18 : List CoarseCellCertDP := cc4_join_17 ++ cc4_p18_cells
private theorem cc4_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 19360 cc4_join_18 = true := checkCoarseListDP_append cc4_join_17_ok cc4_p18_ok
private def cc4_join_19 : List CoarseCellCertDP := cc4_join_18 ++ cc4_p19_cells
private theorem cc4_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 19648 cc4_join_19 = true := checkCoarseListDP_append cc4_join_18_ok cc4_p19_ok
private def cc4_join_20 : List CoarseCellCertDP := cc4_join_19 ++ cc4_p20_cells
private theorem cc4_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 19936 cc4_join_20 = true := checkCoarseListDP_append cc4_join_19_ok cc4_p20_ok
private def cc4_join_21 : List CoarseCellCertDP := cc4_join_20 ++ cc4_p21_cells
private theorem cc4_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 20224 cc4_join_21 = true := checkCoarseListDP_append cc4_join_20_ok cc4_p21_ok
private def cc4_join_22 : List CoarseCellCertDP := cc4_join_21 ++ cc4_p22_cells
private theorem cc4_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc4_envTab 14592 20512 cc4_join_22 = true := checkCoarseListDP_append cc4_join_21_ok cc4_p22_ok
def coarseChunk_04 : CoarseChunkBundleDP := ⟨14592, 20512, cc4_envTab, cc4_envs, cc4_join_22⟩
theorem coarseChunk_04_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_04 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_04, Bool.and_eq_true]
  exact ⟨⟨cc4_envTab_size, cc4_envs_ok⟩, cc4_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
