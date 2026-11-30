import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc2_eb_0_len : cc2_eb_0.length = 64 := by decide
private theorem cc2_eb_1_len : cc2_eb_1.length = 64 := by decide
private theorem cc2_eb_2_len : cc2_eb_2.length = 64 := by decide
private theorem cc2_eb_3_len : cc2_eb_3.length = 64 := by decide
private theorem cc2_eb_4_len : cc2_eb_4.length = 64 := by decide
private theorem cc2_eb_5_len : cc2_eb_5.length = 64 := by decide
private theorem cc2_eb_6_len : cc2_eb_6.length = 64 := by decide
private theorem cc2_eb_7_len : cc2_eb_7.length = 64 := by decide
private theorem cc2_eb_8_len : cc2_eb_8.length = 40 := by decide
private theorem cc2_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eb_0_len, List.length_append]) cc2_eb_0_ok cc2_eb_1_ok
private theorem cc2_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eb_0_len, cc2_eb_1_len, List.length_append]) cc2_eall_1_ok cc2_eb_2_ok
private theorem cc2_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, List.length_append]) cc2_eall_2_ok cc2_eb_3_ok
private theorem cc2_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, List.length_append]) cc2_eall_3_ok cc2_eb_4_ok
private theorem cc2_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eall_4, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, cc2_eb_4_len, List.length_append]) cc2_eall_4_ok cc2_eb_5_ok
private theorem cc2_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eall_4, cc2_eall_5, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, cc2_eb_4_len, cc2_eb_5_len, List.length_append]) cc2_eall_5_ok cc2_eb_6_ok
private theorem cc2_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eall_4, cc2_eall_5, cc2_eall_6, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, cc2_eb_4_len, cc2_eb_5_len, cc2_eb_6_len, List.length_append]) cc2_eall_6_ok cc2_eb_7_ok
private theorem cc2_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc2_eall_1, cc2_eall_2, cc2_eall_3, cc2_eall_4, cc2_eall_5, cc2_eall_6, cc2_eall_7, cc2_eb_0_len, cc2_eb_1_len, cc2_eb_2_len, cc2_eb_3_len, cc2_eb_4_len, cc2_eb_5_len, cc2_eb_6_len, cc2_eb_7_len, List.length_append]) cc2_eall_7_ok cc2_eb_8_ok
theorem cc2_envs_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 0 cc2_envs = true := cc2_eall_8_ok
private def cc2_join_1 : List CoarseCellCertDP := cc2_p00_cells ++ cc2_p01_cells
private theorem cc2_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 7520 cc2_join_1 = true := checkCoarseListDP_append cc2_p00_ok cc2_p01_ok
private def cc2_join_2 : List CoarseCellCertDP := cc2_join_1 ++ cc2_p02_cells
private theorem cc2_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 7616 cc2_join_2 = true := checkCoarseListDP_append cc2_join_1_ok cc2_p02_ok
private def cc2_join_3 : List CoarseCellCertDP := cc2_join_2 ++ cc2_p03_cells
private theorem cc2_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 7712 cc2_join_3 = true := checkCoarseListDP_append cc2_join_2_ok cc2_p03_ok
private def cc2_join_4 : List CoarseCellCertDP := cc2_join_3 ++ cc2_p04_cells
private theorem cc2_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 7808 cc2_join_4 = true := checkCoarseListDP_append cc2_join_3_ok cc2_p04_ok
private def cc2_join_5 : List CoarseCellCertDP := cc2_join_4 ++ cc2_p05_cells
private theorem cc2_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 7904 cc2_join_5 = true := checkCoarseListDP_append cc2_join_4_ok cc2_p05_ok
private def cc2_join_6 : List CoarseCellCertDP := cc2_join_5 ++ cc2_p06_cells
private theorem cc2_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8000 cc2_join_6 = true := checkCoarseListDP_append cc2_join_5_ok cc2_p06_ok
private def cc2_join_7 : List CoarseCellCertDP := cc2_join_6 ++ cc2_p07_cells
private theorem cc2_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8144 cc2_join_7 = true := checkCoarseListDP_append cc2_join_6_ok cc2_p07_ok
private def cc2_join_8 : List CoarseCellCertDP := cc2_join_7 ++ cc2_p08_cells
private theorem cc2_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8288 cc2_join_8 = true := checkCoarseListDP_append cc2_join_7_ok cc2_p08_ok
private def cc2_join_9 : List CoarseCellCertDP := cc2_join_8 ++ cc2_p09_cells
private theorem cc2_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8432 cc2_join_9 = true := checkCoarseListDP_append cc2_join_8_ok cc2_p09_ok
private def cc2_join_10 : List CoarseCellCertDP := cc2_join_9 ++ cc2_p10_cells
private theorem cc2_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8576 cc2_join_10 = true := checkCoarseListDP_append cc2_join_9_ok cc2_p10_ok
private def cc2_join_11 : List CoarseCellCertDP := cc2_join_10 ++ cc2_p11_cells
private theorem cc2_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8720 cc2_join_11 = true := checkCoarseListDP_append cc2_join_10_ok cc2_p11_ok
private def cc2_join_12 : List CoarseCellCertDP := cc2_join_11 ++ cc2_p12_cells
private theorem cc2_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 8864 cc2_join_12 = true := checkCoarseListDP_append cc2_join_11_ok cc2_p12_ok
private def cc2_join_13 : List CoarseCellCertDP := cc2_join_12 ++ cc2_p13_cells
private theorem cc2_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9008 cc2_join_13 = true := checkCoarseListDP_append cc2_join_12_ok cc2_p13_ok
private def cc2_join_14 : List CoarseCellCertDP := cc2_join_13 ++ cc2_p14_cells
private theorem cc2_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9152 cc2_join_14 = true := checkCoarseListDP_append cc2_join_13_ok cc2_p14_ok
private def cc2_join_15 : List CoarseCellCertDP := cc2_join_14 ++ cc2_p15_cells
private theorem cc2_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9296 cc2_join_15 = true := checkCoarseListDP_append cc2_join_14_ok cc2_p15_ok
private def cc2_join_16 : List CoarseCellCertDP := cc2_join_15 ++ cc2_p16_cells
private theorem cc2_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9440 cc2_join_16 = true := checkCoarseListDP_append cc2_join_15_ok cc2_p16_ok
private def cc2_join_17 : List CoarseCellCertDP := cc2_join_16 ++ cc2_p17_cells
private theorem cc2_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9584 cc2_join_17 = true := checkCoarseListDP_append cc2_join_16_ok cc2_p17_ok
private def cc2_join_18 : List CoarseCellCertDP := cc2_join_17 ++ cc2_p18_cells
private theorem cc2_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9728 cc2_join_18 = true := checkCoarseListDP_append cc2_join_17_ok cc2_p18_ok
private def cc2_join_19 : List CoarseCellCertDP := cc2_join_18 ++ cc2_p19_cells
private theorem cc2_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 9872 cc2_join_19 = true := checkCoarseListDP_append cc2_join_18_ok cc2_p19_ok
private def cc2_join_20 : List CoarseCellCertDP := cc2_join_19 ++ cc2_p20_cells
private theorem cc2_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 10016 cc2_join_20 = true := checkCoarseListDP_append cc2_join_19_ok cc2_p20_ok
private def cc2_join_21 : List CoarseCellCertDP := cc2_join_20 ++ cc2_p21_cells
private theorem cc2_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 10160 cc2_join_21 = true := checkCoarseListDP_append cc2_join_20_ok cc2_p21_ok
private def cc2_join_22 : List CoarseCellCertDP := cc2_join_21 ++ cc2_p22_cells
private theorem cc2_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc2_envTab 7328 10304 cc2_join_22 = true := checkCoarseListDP_append cc2_join_21_ok cc2_p22_ok
def coarseChunk_02 : CoarseChunkBundleDP := ⟨7328, 10304, cc2_envTab, cc2_envs, cc2_join_22⟩
theorem coarseChunk_02_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_02 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_02, Bool.and_eq_true]
  exact ⟨⟨cc2_envTab_size, cc2_envs_ok⟩, cc2_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
