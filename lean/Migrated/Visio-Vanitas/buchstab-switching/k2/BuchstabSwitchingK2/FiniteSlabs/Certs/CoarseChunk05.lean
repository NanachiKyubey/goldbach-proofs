import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc5_eb_0_len : cc5_eb_0.length = 64 := by decide
private theorem cc5_eb_1_len : cc5_eb_1.length = 64 := by decide
private theorem cc5_eb_2_len : cc5_eb_2.length = 64 := by decide
private theorem cc5_eb_3_len : cc5_eb_3.length = 64 := by decide
private theorem cc5_eb_4_len : cc5_eb_4.length = 64 := by decide
private theorem cc5_eb_5_len : cc5_eb_5.length = 64 := by decide
private theorem cc5_eb_6_len : cc5_eb_6.length = 64 := by decide
private theorem cc5_eb_7_len : cc5_eb_7.length = 64 := by decide
private theorem cc5_eb_8_len : cc5_eb_8.length = 40 := by decide
private theorem cc5_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eb_0_len, List.length_append]) cc5_eb_0_ok cc5_eb_1_ok
private theorem cc5_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eb_0_len, cc5_eb_1_len, List.length_append]) cc5_eall_1_ok cc5_eb_2_ok
private theorem cc5_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, List.length_append]) cc5_eall_2_ok cc5_eb_3_ok
private theorem cc5_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, List.length_append]) cc5_eall_3_ok cc5_eb_4_ok
private theorem cc5_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eall_4, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, cc5_eb_4_len, List.length_append]) cc5_eall_4_ok cc5_eb_5_ok
private theorem cc5_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eall_4, cc5_eall_5, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, cc5_eb_4_len, cc5_eb_5_len, List.length_append]) cc5_eall_5_ok cc5_eb_6_ok
private theorem cc5_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eall_4, cc5_eall_5, cc5_eall_6, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, cc5_eb_4_len, cc5_eb_5_len, cc5_eb_6_len, List.length_append]) cc5_eall_6_ok cc5_eb_7_ok
private theorem cc5_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc5_eall_1, cc5_eall_2, cc5_eall_3, cc5_eall_4, cc5_eall_5, cc5_eall_6, cc5_eall_7, cc5_eb_0_len, cc5_eb_1_len, cc5_eb_2_len, cc5_eb_3_len, cc5_eb_4_len, cc5_eb_5_len, cc5_eb_6_len, cc5_eb_7_len, List.length_append]) cc5_eall_7_ok cc5_eb_8_ok
theorem cc5_envs_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 0 cc5_envs = true := cc5_eall_8_ok
private def cc5_join_1 : List CoarseCellCertDP := cc5_p00_cells ++ cc5_p01_cells
private theorem cc5_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 21088 cc5_join_1 = true := checkCoarseListDP_append cc5_p00_ok cc5_p01_ok
private def cc5_join_2 : List CoarseCellCertDP := cc5_join_1 ++ cc5_p02_cells
private theorem cc5_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 21376 cc5_join_2 = true := checkCoarseListDP_append cc5_join_1_ok cc5_p02_ok
private def cc5_join_3 : List CoarseCellCertDP := cc5_join_2 ++ cc5_p03_cells
private theorem cc5_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 21760 cc5_join_3 = true := checkCoarseListDP_append cc5_join_2_ok cc5_p03_ok
private def cc5_join_4 : List CoarseCellCertDP := cc5_join_3 ++ cc5_p04_cells
private theorem cc5_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 22144 cc5_join_4 = true := checkCoarseListDP_append cc5_join_3_ok cc5_p04_ok
private def cc5_join_5 : List CoarseCellCertDP := cc5_join_4 ++ cc5_p05_cells
private theorem cc5_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 22528 cc5_join_5 = true := checkCoarseListDP_append cc5_join_4_ok cc5_p05_ok
private def cc5_join_6 : List CoarseCellCertDP := cc5_join_5 ++ cc5_p06_cells
private theorem cc5_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 22912 cc5_join_6 = true := checkCoarseListDP_append cc5_join_5_ok cc5_p06_ok
private def cc5_join_7 : List CoarseCellCertDP := cc5_join_6 ++ cc5_p07_cells
private theorem cc5_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 23296 cc5_join_7 = true := checkCoarseListDP_append cc5_join_6_ok cc5_p07_ok
private def cc5_join_8 : List CoarseCellCertDP := cc5_join_7 ++ cc5_p08_cells
private theorem cc5_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 23680 cc5_join_8 = true := checkCoarseListDP_append cc5_join_7_ok cc5_p08_ok
private def cc5_join_9 : List CoarseCellCertDP := cc5_join_8 ++ cc5_p09_cells
private theorem cc5_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 24064 cc5_join_9 = true := checkCoarseListDP_append cc5_join_8_ok cc5_p09_ok
private def cc5_join_10 : List CoarseCellCertDP := cc5_join_9 ++ cc5_p10_cells
private theorem cc5_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 24448 cc5_join_10 = true := checkCoarseListDP_append cc5_join_9_ok cc5_p10_ok
private def cc5_join_11 : List CoarseCellCertDP := cc5_join_10 ++ cc5_p11_cells
private theorem cc5_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 24832 cc5_join_11 = true := checkCoarseListDP_append cc5_join_10_ok cc5_p11_ok
private def cc5_join_12 : List CoarseCellCertDP := cc5_join_11 ++ cc5_p12_cells
private theorem cc5_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 25216 cc5_join_12 = true := checkCoarseListDP_append cc5_join_11_ok cc5_p12_ok
private def cc5_join_13 : List CoarseCellCertDP := cc5_join_12 ++ cc5_p13_cells
private theorem cc5_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 25600 cc5_join_13 = true := checkCoarseListDP_append cc5_join_12_ok cc5_p13_ok
private def cc5_join_14 : List CoarseCellCertDP := cc5_join_13 ++ cc5_p14_cells
private theorem cc5_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 25984 cc5_join_14 = true := checkCoarseListDP_append cc5_join_13_ok cc5_p14_ok
private def cc5_join_15 : List CoarseCellCertDP := cc5_join_14 ++ cc5_p15_cells
private theorem cc5_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 26368 cc5_join_15 = true := checkCoarseListDP_append cc5_join_14_ok cc5_p15_ok
private def cc5_join_16 : List CoarseCellCertDP := cc5_join_15 ++ cc5_p16_cells
private theorem cc5_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 26752 cc5_join_16 = true := checkCoarseListDP_append cc5_join_15_ok cc5_p16_ok
private def cc5_join_17 : List CoarseCellCertDP := cc5_join_16 ++ cc5_p17_cells
private theorem cc5_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 27136 cc5_join_17 = true := checkCoarseListDP_append cc5_join_16_ok cc5_p17_ok
private def cc5_join_18 : List CoarseCellCertDP := cc5_join_17 ++ cc5_p18_cells
private theorem cc5_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 27520 cc5_join_18 = true := checkCoarseListDP_append cc5_join_17_ok cc5_p18_ok
private def cc5_join_19 : List CoarseCellCertDP := cc5_join_18 ++ cc5_p19_cells
private theorem cc5_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 27904 cc5_join_19 = true := checkCoarseListDP_append cc5_join_18_ok cc5_p19_ok
private def cc5_join_20 : List CoarseCellCertDP := cc5_join_19 ++ cc5_p20_cells
private theorem cc5_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 28288 cc5_join_20 = true := checkCoarseListDP_append cc5_join_19_ok cc5_p20_ok
private def cc5_join_21 : List CoarseCellCertDP := cc5_join_20 ++ cc5_p21_cells
private theorem cc5_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 28672 cc5_join_21 = true := checkCoarseListDP_append cc5_join_20_ok cc5_p21_ok
private def cc5_join_22 : List CoarseCellCertDP := cc5_join_21 ++ cc5_p22_cells
private theorem cc5_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc5_envTab 20512 29056 cc5_join_22 = true := checkCoarseListDP_append cc5_join_21_ok cc5_p22_ok
def coarseChunk_05 : CoarseChunkBundleDP := ⟨20512, 29056, cc5_envTab, cc5_envs, cc5_join_22⟩
theorem coarseChunk_05_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_05 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_05, Bool.and_eq_true]
  exact ⟨⟨cc5_envTab_size, cc5_envs_ok⟩, cc5_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
