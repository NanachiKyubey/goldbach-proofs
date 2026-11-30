import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Env0
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Env1
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Env2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P00
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P01
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P02
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P03
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P04
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P05
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P06
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P07
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P08
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P09
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P10
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P11
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P12
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P13
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P14
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P15
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P17
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P18
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P19
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P20
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P21
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03P22

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem cc3_eb_0_len : cc3_eb_0.length = 64 := by decide
private theorem cc3_eb_1_len : cc3_eb_1.length = 64 := by decide
private theorem cc3_eb_2_len : cc3_eb_2.length = 64 := by decide
private theorem cc3_eb_3_len : cc3_eb_3.length = 64 := by decide
private theorem cc3_eb_4_len : cc3_eb_4.length = 64 := by decide
private theorem cc3_eb_5_len : cc3_eb_5.length = 64 := by decide
private theorem cc3_eb_6_len : cc3_eb_6.length = 64 := by decide
private theorem cc3_eb_7_len : cc3_eb_7.length = 64 := by decide
private theorem cc3_eb_8_len : cc3_eb_8.length = 40 := by decide
private theorem cc3_eall_1_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_1 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eb_0_len, List.length_append]) cc3_eb_0_ok cc3_eb_1_ok
private theorem cc3_eall_2_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_2 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eb_0_len, cc3_eb_1_len, List.length_append]) cc3_eall_1_ok cc3_eb_2_ok
private theorem cc3_eall_3_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_3 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, List.length_append]) cc3_eall_2_ok cc3_eb_3_ok
private theorem cc3_eall_4_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_4 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, List.length_append]) cc3_eall_3_ok cc3_eb_4_ok
private theorem cc3_eall_5_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_5 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eall_4, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, cc3_eb_4_len, List.length_append]) cc3_eall_4_ok cc3_eb_5_ok
private theorem cc3_eall_6_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_6 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eall_4, cc3_eall_5, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, cc3_eb_4_len, cc3_eb_5_len, List.length_append]) cc3_eall_5_ok cc3_eb_6_ok
private theorem cc3_eall_7_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_7 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eall_4, cc3_eall_5, cc3_eall_6, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, cc3_eb_4_len, cc3_eb_5_len, cc3_eb_6_len, List.length_append]) cc3_eall_6_ok cc3_eb_7_ok
private theorem cc3_eall_8_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eall_8 = true := checkCoarseEnvList_append_eq (by simp only [cc3_eall_1, cc3_eall_2, cc3_eall_3, cc3_eall_4, cc3_eall_5, cc3_eall_6, cc3_eall_7, cc3_eb_0_len, cc3_eb_1_len, cc3_eb_2_len, cc3_eb_3_len, cc3_eb_4_len, cc3_eb_5_len, cc3_eb_6_len, cc3_eb_7_len, List.length_append]) cc3_eall_7_ok cc3_eb_8_ok
theorem cc3_envs_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_envs = true := cc3_eall_8_ok
private def cc3_join_1 : List CoarseCellCertDP := cc3_p00_cells ++ cc3_p01_cells
private theorem cc3_join_1_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 10592 cc3_join_1 = true := checkCoarseListDP_append cc3_p00_ok cc3_p01_ok
private def cc3_join_2 : List CoarseCellCertDP := cc3_join_1 ++ cc3_p02_cells
private theorem cc3_join_2_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 10752 cc3_join_2 = true := checkCoarseListDP_append cc3_join_1_ok cc3_p02_ok
private def cc3_join_3 : List CoarseCellCertDP := cc3_join_2 ++ cc3_p03_cells
private theorem cc3_join_3_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 10944 cc3_join_3 = true := checkCoarseListDP_append cc3_join_2_ok cc3_p03_ok
private def cc3_join_4 : List CoarseCellCertDP := cc3_join_3 ++ cc3_p04_cells
private theorem cc3_join_4_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 11136 cc3_join_4 = true := checkCoarseListDP_append cc3_join_3_ok cc3_p04_ok
private def cc3_join_5 : List CoarseCellCertDP := cc3_join_4 ++ cc3_p05_cells
private theorem cc3_join_5_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 11328 cc3_join_5 = true := checkCoarseListDP_append cc3_join_4_ok cc3_p05_ok
private def cc3_join_6 : List CoarseCellCertDP := cc3_join_5 ++ cc3_p06_cells
private theorem cc3_join_6_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 11520 cc3_join_6 = true := checkCoarseListDP_append cc3_join_5_ok cc3_p06_ok
private def cc3_join_7 : List CoarseCellCertDP := cc3_join_6 ++ cc3_p07_cells
private theorem cc3_join_7_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 11712 cc3_join_7 = true := checkCoarseListDP_append cc3_join_6_ok cc3_p07_ok
private def cc3_join_8 : List CoarseCellCertDP := cc3_join_7 ++ cc3_p08_cells
private theorem cc3_join_8_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 11904 cc3_join_8 = true := checkCoarseListDP_append cc3_join_7_ok cc3_p08_ok
private def cc3_join_9 : List CoarseCellCertDP := cc3_join_8 ++ cc3_p09_cells
private theorem cc3_join_9_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 12096 cc3_join_9 = true := checkCoarseListDP_append cc3_join_8_ok cc3_p09_ok
private def cc3_join_10 : List CoarseCellCertDP := cc3_join_9 ++ cc3_p10_cells
private theorem cc3_join_10_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 12288 cc3_join_10 = true := checkCoarseListDP_append cc3_join_9_ok cc3_p10_ok
private def cc3_join_11 : List CoarseCellCertDP := cc3_join_10 ++ cc3_p11_cells
private theorem cc3_join_11_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 12480 cc3_join_11 = true := checkCoarseListDP_append cc3_join_10_ok cc3_p11_ok
private def cc3_join_12 : List CoarseCellCertDP := cc3_join_11 ++ cc3_p12_cells
private theorem cc3_join_12_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 12672 cc3_join_12 = true := checkCoarseListDP_append cc3_join_11_ok cc3_p12_ok
private def cc3_join_13 : List CoarseCellCertDP := cc3_join_12 ++ cc3_p13_cells
private theorem cc3_join_13_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 12864 cc3_join_13 = true := checkCoarseListDP_append cc3_join_12_ok cc3_p13_ok
private def cc3_join_14 : List CoarseCellCertDP := cc3_join_13 ++ cc3_p14_cells
private theorem cc3_join_14_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 13056 cc3_join_14 = true := checkCoarseListDP_append cc3_join_13_ok cc3_p14_ok
private def cc3_join_15 : List CoarseCellCertDP := cc3_join_14 ++ cc3_p15_cells
private theorem cc3_join_15_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 13248 cc3_join_15 = true := checkCoarseListDP_append cc3_join_14_ok cc3_p15_ok
private def cc3_join_16 : List CoarseCellCertDP := cc3_join_15 ++ cc3_p16_cells
private theorem cc3_join_16_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 13440 cc3_join_16 = true := checkCoarseListDP_append cc3_join_15_ok cc3_p16_ok
private def cc3_join_17 : List CoarseCellCertDP := cc3_join_16 ++ cc3_p17_cells
private theorem cc3_join_17_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 13632 cc3_join_17 = true := checkCoarseListDP_append cc3_join_16_ok cc3_p17_ok
private def cc3_join_18 : List CoarseCellCertDP := cc3_join_17 ++ cc3_p18_cells
private theorem cc3_join_18_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 13824 cc3_join_18 = true := checkCoarseListDP_append cc3_join_17_ok cc3_p18_ok
private def cc3_join_19 : List CoarseCellCertDP := cc3_join_18 ++ cc3_p19_cells
private theorem cc3_join_19_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 14016 cc3_join_19 = true := checkCoarseListDP_append cc3_join_18_ok cc3_p19_ok
private def cc3_join_20 : List CoarseCellCertDP := cc3_join_19 ++ cc3_p20_cells
private theorem cc3_join_20_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 14208 cc3_join_20 = true := checkCoarseListDP_append cc3_join_19_ok cc3_p20_ok
private def cc3_join_21 : List CoarseCellCertDP := cc3_join_20 ++ cc3_p21_cells
private theorem cc3_join_21_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 14400 cc3_join_21 = true := checkCoarseListDP_append cc3_join_20_ok cc3_p21_ok
private def cc3_join_22 : List CoarseCellCertDP := cc3_join_21 ++ cc3_p22_cells
private theorem cc3_join_22_ok : checkCoarseListDP coarseSharedGrids coarseDpTrajs cc3_envTab 10304 14592 cc3_join_22 = true := checkCoarseListDP_append cc3_join_21_ok cc3_p22_ok
def coarseChunk_03 : CoarseChunkBundleDP := ⟨10304, 14592, cc3_envTab, cc3_envs, cc3_join_22⟩
theorem coarseChunk_03_valid : checkCoarseChunkDP coarseSharedGrids coarseDpTrajs coarseChunk_03 = true := by
  simp only [checkCoarseChunkDP, coarseChunk_03, Bool.and_eq_true]
  exact ⟨⟨cc3_envTab_size, cc3_envs_ok⟩, cc3_join_22_ok⟩

end BuchstabSwitchingK2.FiniteSlabs
