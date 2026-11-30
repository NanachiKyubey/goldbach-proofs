import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk01P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc1_eb_0_len : cc1_eb_0.length = 64 := by decide
private theorem cc1_eb_1_len : cc1_eb_1.length = 64 := by decide
private theorem cc1_eb_2_len : cc1_eb_2.length = 64 := by decide
private theorem cc1_eb_3_len : cc1_eb_3.length = 64 := by decide
private theorem cc1_eb_4_len : cc1_eb_4.length = 64 := by decide
private theorem cc1_eb_5_len : cc1_eb_5.length = 64 := by decide
private theorem cc1_eb_6_len : cc1_eb_6.length = 64 := by decide
private theorem cc1_eb_7_len : cc1_eb_7.length = 64 := by decide
private theorem cc1_eb_8_len : cc1_eb_8.length = 40 := by decide
private theorem cc1_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eb_0_len, List.length_append]) cc1_eb_0_ok cc1_eb_1_ok
private theorem cc1_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eb_0_len, cc1_eb_1_len, List.length_append]) cc1_eall_1_ok cc1_eb_2_ok
private theorem cc1_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, List.length_append]) cc1_eall_2_ok cc1_eb_3_ok
private theorem cc1_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, List.length_append]) cc1_eall_3_ok cc1_eb_4_ok
private theorem cc1_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eall_4, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, cc1_eb_4_len, List.length_append]) cc1_eall_4_ok cc1_eb_5_ok
private theorem cc1_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eall_4, cc1_eall_5, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, cc1_eb_4_len, cc1_eb_5_len, List.length_append]) cc1_eall_5_ok cc1_eb_6_ok
private theorem cc1_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eall_4, cc1_eall_5, cc1_eall_6, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, cc1_eb_4_len, cc1_eb_5_len, cc1_eb_6_len, List.length_append]) cc1_eall_6_ok cc1_eb_7_ok
private theorem cc1_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc1_eall_1, cc1_eall_2, cc1_eall_3, cc1_eall_4, cc1_eall_5, cc1_eall_6, cc1_eall_7, cc1_eb_0_len, cc1_eb_1_len, cc1_eb_2_len, cc1_eb_3_len, cc1_eb_4_len, cc1_eb_5_len, cc1_eb_6_len, cc1_eb_7_len, List.length_append]) cc1_eall_7_ok cc1_eb_8_ok
theorem cc1_envs_ok : checkCoarseEnvList coarseSharedGrids cc1_envTab 0 cc1_envs = true := cc1_eall_8_ok
private def cc1_join_1 : List CoarseCellCertDP := cc1_p00_cells ++ cc1_p01_cells
private theorem cc1_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5328 cc1_join_1 = true := checkCoarseListDP_append cc1_p00_ok cc1_p01_ok
private def cc1_join_2 : List CoarseCellCertDP := cc1_join_1 ++ cc1_p02_cells
private theorem cc1_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5416 cc1_join_2 = true := checkCoarseListDP_append cc1_join_1_ok cc1_p02_ok
private def cc1_join_3 : List CoarseCellCertDP := cc1_join_2 ++ cc1_p03_cells
private theorem cc1_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5512 cc1_join_3 = true := checkCoarseListDP_append cc1_join_2_ok cc1_p03_ok
private def cc1_join_4 : List CoarseCellCertDP := cc1_join_3 ++ cc1_p04_cells
private theorem cc1_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5608 cc1_join_4 = true := checkCoarseListDP_append cc1_join_3_ok cc1_p04_ok
private def cc1_join_5 : List CoarseCellCertDP := cc1_join_4 ++ cc1_p05_cells
private theorem cc1_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5704 cc1_join_5 = true := checkCoarseListDP_append cc1_join_4_ok cc1_p05_ok
private def cc1_join_6 : List CoarseCellCertDP := cc1_join_5 ++ cc1_p06_cells
private theorem cc1_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5800 cc1_join_6 = true := checkCoarseListDP_append cc1_join_5_ok cc1_p06_ok
private def cc1_join_7 : List CoarseCellCertDP := cc1_join_6 ++ cc1_p07_cells
private theorem cc1_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5896 cc1_join_7 = true := checkCoarseListDP_append cc1_join_6_ok cc1_p07_ok
private def cc1_join_8 : List CoarseCellCertDP := cc1_join_7 ++ cc1_p08_cells
private theorem cc1_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 5992 cc1_join_8 = true := checkCoarseListDP_append cc1_join_7_ok cc1_p08_ok
private def cc1_join_9 : List CoarseCellCertDP := cc1_join_8 ++ cc1_p09_cells
private theorem cc1_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6088 cc1_join_9 = true := checkCoarseListDP_append cc1_join_8_ok cc1_p09_ok
private def cc1_join_10 : List CoarseCellCertDP := cc1_join_9 ++ cc1_p10_cells
private theorem cc1_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6184 cc1_join_10 = true := checkCoarseListDP_append cc1_join_9_ok cc1_p10_ok
private def cc1_join_11 : List CoarseCellCertDP := cc1_join_10 ++ cc1_p11_cells
private theorem cc1_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6280 cc1_join_11 = true := checkCoarseListDP_append cc1_join_10_ok cc1_p11_ok
private def cc1_join_12 : List CoarseCellCertDP := cc1_join_11 ++ cc1_p12_cells
private theorem cc1_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6376 cc1_join_12 = true := checkCoarseListDP_append cc1_join_11_ok cc1_p12_ok
private def cc1_join_13 : List CoarseCellCertDP := cc1_join_12 ++ cc1_p13_cells
private theorem cc1_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6464 cc1_join_13 = true := checkCoarseListDP_append cc1_join_12_ok cc1_p13_ok
private def cc1_join_14 : List CoarseCellCertDP := cc1_join_13 ++ cc1_p14_cells
private theorem cc1_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6560 cc1_join_14 = true := checkCoarseListDP_append cc1_join_13_ok cc1_p14_ok
private def cc1_join_15 : List CoarseCellCertDP := cc1_join_14 ++ cc1_p15_cells
private theorem cc1_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6656 cc1_join_15 = true := checkCoarseListDP_append cc1_join_14_ok cc1_p15_ok
private def cc1_join_16 : List CoarseCellCertDP := cc1_join_15 ++ cc1_p16_cells
private theorem cc1_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6752 cc1_join_16 = true := checkCoarseListDP_append cc1_join_15_ok cc1_p16_ok
private def cc1_join_17 : List CoarseCellCertDP := cc1_join_16 ++ cc1_p17_cells
private theorem cc1_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6848 cc1_join_17 = true := checkCoarseListDP_append cc1_join_16_ok cc1_p17_ok
private def cc1_join_18 : List CoarseCellCertDP := cc1_join_17 ++ cc1_p18_cells
private theorem cc1_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 6944 cc1_join_18 = true := checkCoarseListDP_append cc1_join_17_ok cc1_p18_ok
private def cc1_join_19 : List CoarseCellCertDP := cc1_join_18 ++ cc1_p19_cells
private theorem cc1_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 7040 cc1_join_19 = true := checkCoarseListDP_append cc1_join_18_ok cc1_p19_ok
private def cc1_join_20 : List CoarseCellCertDP := cc1_join_19 ++ cc1_p20_cells
private theorem cc1_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 7136 cc1_join_20 = true := checkCoarseListDP_append cc1_join_19_ok cc1_p20_ok
private def cc1_join_21 : List CoarseCellCertDP := cc1_join_20 ++ cc1_p21_cells
private theorem cc1_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 7232 cc1_join_21 = true := checkCoarseListDP_append cc1_join_20_ok cc1_p21_ok
private def cc1_join_22 : List CoarseCellCertDP := cc1_join_21 ++ cc1_p22_cells
private theorem cc1_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc1_envTab 5184 7328 cc1_join_22 = true := checkCoarseListDP_append cc1_join_21_ok cc1_p22_ok
def coarseChunk_01 : CoarseChunkBundleDP := ⟨5184, 7328, cc1_envTab, cc1_envs, cc1_join_22⟩
theorem coarseChunk_01_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_01 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_01, Bool.and_eq_true]
  exact ⟨⟨cc1_envTab_size, cc1_envs_ok⟩, cc1_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
