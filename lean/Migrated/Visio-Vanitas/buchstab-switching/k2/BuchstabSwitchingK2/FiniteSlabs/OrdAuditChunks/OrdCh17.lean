import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Ch4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Ch3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_G_Ch5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh17Internal

def rem_0 : List FiniteCellCert := chunk17.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 1
def rem_2 : List FiniteCellCert := rem_1.drop 1
def sl_2 : List FiniteCellCert := rem_2.take 1
def rem_3 : List FiniteCellCert := rem_2.drop 1
def sl_3 : List FiniteCellCert := rem_3.take 1
def rem_4 : List FiniteCellCert := rem_3.drop 1
def sl_4 : List FiniteCellCert := rem_4.take 1
def rem_5 : List FiniteCellCert := rem_4.drop 1
def sl_5 : List FiniteCellCert := rem_5.take 1
def rem_6 : List FiniteCellCert := rem_5.drop 1
def sl_6 : List FiniteCellCert := rem_6.take 1
def rem_7 : List FiniteCellCert := rem_6.drop 1
def sl_7 : List FiniteCellCert := rem_7.take 1
def rem_8 : List FiniteCellCert := rem_7.drop 1
def sl_8 : List FiniteCellCert := rem_8.take 1
def rem_9 : List FiniteCellCert := rem_8.drop 1
def sl_9 : List FiniteCellCert := rem_9.take 1
def rem_10 : List FiniteCellCert := rem_9.drop 1
def sl_10 : List FiniteCellCert := rem_10.take 1
def rem_11 : List FiniteCellCert := rem_10.drop 1
def sl_11 : List FiniteCellCert := rem_11.take 1
def rem_12 : List FiniteCellCert := rem_11.drop 1
def sl_12 : List FiniteCellCert := rem_12.take 1
def rem_13 : List FiniteCellCert := rem_12.drop 1
def sl_13 : List FiniteCellCert := rem_13.take 1
def rem_14 : List FiniteCellCert := rem_13.drop 1
def sl_14 : List FiniteCellCert := rem_14.take 1
def rem_15 : List FiniteCellCert := rem_14.drop 1
def sl_15 : List FiniteCellCert := rem_15.take 1
def rem_16 : List FiniteCellCert := rem_15.drop 1
def sl_16 : List FiniteCellCert := rem_16.take 1
def rem_17 : List FiniteCellCert := rem_16.drop 1
def sl_17 : List FiniteCellCert := rem_17.take 1
def rem_18 : List FiniteCellCert := rem_17.drop 1
def sl_18 : List FiniteCellCert := rem_18.take 1
def rem_19 : List FiniteCellCert := rem_18.drop 1
def sl_19 : List FiniteCellCert := rem_19.take 1
def rem_20 : List FiniteCellCert := rem_19.drop 1
def sl_20 : List FiniteCellCert := rem_20.take 1
def rem_21 : List FiniteCellCert := rem_20.drop 1
def sl_21 : List FiniteCellCert := rem_21.take 1
def rem_22 : List FiniteCellCert := rem_21.drop 1
def sl_22 : List FiniteCellCert := rem_22.take 1
def rem_23 : List FiniteCellCert := rem_22.drop 1
def sl_23 : List FiniteCellCert := rem_23.take 1
def rem_24 : List FiniteCellCert := rem_23.drop 1
def sl_24 : List FiniteCellCert := rem_24.take 1
def rem_25 : List FiniteCellCert := rem_24.drop 1
def sl_25 : List FiniteCellCert := rem_25.take 1
def rem_26 : List FiniteCellCert := rem_25.drop 1
def sl_26 : List FiniteCellCert := rem_26.take 1
def rem_27 : List FiniteCellCert := rem_26.drop 1
def sl_27 : List FiniteCellCert := rem_27.take 1
def rem_28 : List FiniteCellCert := rem_27.drop 1
def sl_28 : List FiniteCellCert := rem_28.take 1
def rem_29 : List FiniteCellCert := rem_28.drop 1
def sl_29 : List FiniteCellCert := rem_29.take 1
def rem_30 : List FiniteCellCert := rem_29.drop 1
def sl_30 : List FiniteCellCert := rem_30.take 1
def rem_31 : List FiniteCellCert := rem_30.drop 1
def sl_31 : List FiniteCellCert := rem_31.take 1
def rem_32 : List FiniteCellCert := rem_31.drop 1
def sl_32 : List FiniteCellCert := rem_32.take 1
def rem_33 : List FiniteCellCert := rem_32.drop 1
def sl_33 : List FiniteCellCert := rem_33.take 1
def rem_34 : List FiniteCellCert := rem_33.drop 1
def sl_34 : List FiniteCellCert := rem_34.take 1
def rem_35 : List FiniteCellCert := rem_34.drop 1
theorem rem_35_nil : rem_35 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(88, 0)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_0 88 TrajT1Lo.g_88 TrajT1Lo.c_88 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 88 TrajT1Lo.g_88 TrajT1Lo.c_88 keys_0 TrajT1Lo.g_88_eq TrajT1Lo.c_88_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(90, 1)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_1 90 TrajT1Lo.g_90 TrajT1Lo.c_90 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 90 TrajT1Lo.g_90 TrajT1Lo.c_90 keys_1 TrajT1Lo.g_90_eq TrajT1Lo.c_90_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(91, 2)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_2 91 TrajT1Lo.g_91 TrajT1Lo.c_91 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 91 TrajT1Lo.g_91 TrajT1Lo.c_91 keys_2 TrajT1Lo.g_91_eq TrajT1Lo.c_91_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(93, 3)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_3 93 TrajT1Lo.g_93 TrajT1Lo.c_93 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 93 TrajT1Lo.g_93 TrajT1Lo.c_93 keys_3 TrajT1Lo.g_93_eq TrajT1Lo.c_93_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(94, 4)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_4 94 TrajT1Lo.g_94 TrajT1Lo.c_94 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 94 TrajT1Lo.g_94 TrajT1Lo.c_94 keys_4 TrajT1Lo.g_94_eq TrajT1Lo.c_94_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(96, 5)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_5 96 TrajT1Lo.g_96 TrajT1Lo.c_96 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 96 TrajT1Lo.g_96 TrajT1Lo.c_96 keys_5 TrajT1Lo.g_96_eq TrajT1Lo.c_96_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(97, 6)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_6 97 TrajT1Lo.g_97 TrajT1Lo.c_97 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 97 TrajT1Lo.g_97 TrajT1Lo.c_97 keys_6 TrajT1Lo.g_97_eq TrajT1Lo.c_97_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(99, 7)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_7 99 TrajT1Lo.g_99 TrajT1Lo.c_99 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 99 TrajT1Lo.g_99 TrajT1Lo.c_99 keys_7 TrajT1Lo.g_99_eq TrajT1Lo.c_99_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(100, 8)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_8 100 TrajT1Lo.g_100 TrajT1Lo.c_100 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 100 TrajT1Lo.g_100 TrajT1Lo.c_100 keys_8 TrajT1Lo.g_100_eq TrajT1Lo.c_100_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(102, 9)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_9 102 TrajT1Lo.g_102 TrajT1Lo.c_102 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 102 TrajT1Lo.g_102 TrajT1Lo.c_102 keys_9 TrajT1Lo.g_102_eq TrajT1Lo.c_102_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(103, 10)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_10 103 TrajT1Lo.g_103 TrajT1Lo.c_103 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 103 TrajT1Lo.g_103 TrajT1Lo.c_103 keys_10 TrajT1Lo.g_103_eq TrajT1Lo.c_103_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(105, 11)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_11 105 TrajT1Lo.g_105 TrajT1Lo.c_105 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 105 TrajT1Lo.g_105 TrajT1Lo.c_105 keys_11 TrajT1Lo.g_105_eq TrajT1Lo.c_105_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(106, 12)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_12 106 TrajT1Lo.g_106 TrajT1Lo.c_106 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 106 TrajT1Lo.g_106 TrajT1Lo.c_106 keys_12 TrajT1Lo.g_106_eq TrajT1Lo.c_106_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(109, 13)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_13 109 TrajT1Lo.g_109 TrajT1Lo.c_109 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 109 TrajT1Lo.g_109 TrajT1Lo.c_109 keys_13 TrajT1Lo.g_109_eq TrajT1Lo.c_109_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(111, 14)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_14 111 TrajT1Lo.g_111 TrajT1Lo.c_111 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 111 TrajT1Lo.g_111 TrajT1Lo.c_111 keys_14 TrajT1Lo.g_111_eq TrajT1Lo.c_111_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(113, 15)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_15 113 TrajT1Lo.g_113 TrajT1Lo.c_113 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 113 TrajT1Lo.g_113 TrajT1Lo.c_113 keys_15 TrajT1Lo.g_113_eq TrajT1Lo.c_113_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(116, 16)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_16 116 TrajT1Lo.g_116 TrajT1Lo.c_116 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 116 TrajT1Lo.g_116 TrajT1Lo.c_116 keys_16 TrajT1Lo.g_116_eq TrajT1Lo.c_116_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(118, 17)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_17 118 TrajT1Lo.g_118 TrajT1Lo.c_118 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 118 TrajT1Lo.g_118 TrajT1Lo.c_118 keys_17 TrajT1Lo.g_118_eq TrajT1Lo.c_118_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(120, 18)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_18 120 TrajT1Lo.g_120 TrajT1Lo.c_120 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 120 TrajT1Lo.g_120 TrajT1Lo.c_120 keys_18 TrajT1Lo.g_120_eq TrajT1Lo.c_120_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(123, 19)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_19 123 TrajT1Lo.g_123 TrajT1Lo.c_123 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 123 TrajT1Lo.g_123 TrajT1Lo.c_123 keys_19 TrajT1Lo.g_123_eq TrajT1Lo.c_123_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(125, 20)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_20 125 TrajT1Lo.g_125 TrajT1Lo.c_125 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 125 TrajT1Lo.g_125 TrajT1Lo.c_125 keys_20 TrajT1Lo.g_125_eq TrajT1Lo.c_125_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(127, 21)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_21 127 TrajT1Lo.g_127 TrajT1Lo.c_127 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 127 TrajT1Lo.g_127 TrajT1Lo.c_127 keys_21 TrajT1Lo.g_127_eq TrajT1Lo.c_127_eq sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(129, 22)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_22 129 TrajT1Lo.g_129 TrajT1Lo.c_129 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 129 TrajT1Lo.g_129 TrajT1Lo.c_129 keys_22 TrajT1Lo.g_129_eq TrajT1Lo.c_129_eq sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(132, 23)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_23 132 TrajT1Lo.g_132 TrajT1Lo.c_132 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 132 TrajT1Lo.g_132 TrajT1Lo.c_132 keys_23 TrajT1Lo.g_132_eq TrajT1Lo.c_132_eq sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

def keys_24 : List (Nat × Nat) := [(134, 24)]
theorem cov_24 : sl_24.all (fun c => keys_24.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_24 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_24 134 TrajT1Lo.g_134 TrajT1Lo.c_134 keys_24 = true := by decide +kernel
theorem ok_24 : ∀ c ∈ sl_24, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 134 TrajT1Lo.g_134 TrajT1Lo.c_134 keys_24 TrajT1Lo.g_134_eq TrajT1Lo.c_134_eq sw_24 c hc (List.all_eq_true.mp cov_24 c hc)

def keys_25 : List (Nat × Nat) := [(136, 25)]
theorem cov_25 : sl_25.all (fun c => keys_25.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_25 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_25 136 TrajT1Lo.g_136 TrajT1Lo.c_136 keys_25 = true := by decide +kernel
theorem ok_25 : ∀ c ∈ sl_25, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 136 TrajT1Lo.g_136 TrajT1Lo.c_136 keys_25 TrajT1Lo.g_136_eq TrajT1Lo.c_136_eq sw_25 c hc (List.all_eq_true.mp cov_25 c hc)

def keys_26 : List (Nat × Nat) := [(139, 26)]
theorem cov_26 : sl_26.all (fun c => keys_26.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_26 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_26 139 TrajT1Lo.g_139 TrajT1Lo.c_139 keys_26 = true := by decide +kernel
theorem ok_26 : ∀ c ∈ sl_26, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 139 TrajT1Lo.g_139 TrajT1Lo.c_139 keys_26 TrajT1Lo.g_139_eq TrajT1Lo.c_139_eq sw_26 c hc (List.all_eq_true.mp cov_26 c hc)

def keys_27 : List (Nat × Nat) := [(141, 27)]
theorem cov_27 : sl_27.all (fun c => keys_27.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_27 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_27 141 TrajT1Lo.g_141 TrajT1Lo.c_141 keys_27 = true := by decide +kernel
theorem ok_27 : ∀ c ∈ sl_27, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 141 TrajT1Lo.g_141 TrajT1Lo.c_141 keys_27 TrajT1Lo.g_141_eq TrajT1Lo.c_141_eq sw_27 c hc (List.all_eq_true.mp cov_27 c hc)

def keys_28 : List (Nat × Nat) := [(143, 28)]
theorem cov_28 : sl_28.all (fun c => keys_28.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_28 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_28 143 TrajT1Lo.g_143 TrajT1Lo.c_143 keys_28 = true := by decide +kernel
theorem ok_28 : ∀ c ∈ sl_28, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 143 TrajT1Lo.g_143 TrajT1Lo.c_143 keys_28 TrajT1Lo.g_143_eq TrajT1Lo.c_143_eq sw_28 c hc (List.all_eq_true.mp cov_28 c hc)

def keys_29 : List (Nat × Nat) := [(146, 29)]
theorem cov_29 : sl_29.all (fun c => keys_29.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_29 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_29 146 TrajT1Lo.g_146 TrajT1Lo.c_146 keys_29 = true := by decide +kernel
theorem ok_29 : ∀ c ∈ sl_29, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 146 TrajT1Lo.g_146 TrajT1Lo.c_146 keys_29 TrajT1Lo.g_146_eq TrajT1Lo.c_146_eq sw_29 c hc (List.all_eq_true.mp cov_29 c hc)

def keys_30 : List (Nat × Nat) := [(149, 30)]
theorem cov_30 : sl_30.all (fun c => keys_30.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_30 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_30 149 TrajT1Lo.g_149 TrajT1Lo.c_149 keys_30 = true := by decide +kernel
theorem ok_30 : ∀ c ∈ sl_30, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 149 TrajT1Lo.g_149 TrajT1Lo.c_149 keys_30 TrajT1Lo.g_149_eq TrajT1Lo.c_149_eq sw_30 c hc (List.all_eq_true.mp cov_30 c hc)

def keys_31 : List (Nat × Nat) := [(153, 31)]
theorem cov_31 : sl_31.all (fun c => keys_31.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_31 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_31 153 TrajT1Lo.g_153 TrajT1Lo.c_153 keys_31 = true := by decide +kernel
theorem ok_31 : ∀ c ∈ sl_31, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 153 TrajT1Lo.g_153 TrajT1Lo.c_153 keys_31 TrajT1Lo.g_153_eq TrajT1Lo.c_153_eq sw_31 c hc (List.all_eq_true.mp cov_31 c hc)

def keys_32 : List (Nat × Nat) := [(156, 32)]
theorem cov_32 : sl_32.all (fun c => keys_32.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_32 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_32 156 TrajT1Lo.g_156 TrajT1Lo.c_156 keys_32 = true := by decide +kernel
theorem ok_32 : ∀ c ∈ sl_32, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 156 TrajT1Lo.g_156 TrajT1Lo.c_156 keys_32 TrajT1Lo.g_156_eq TrajT1Lo.c_156_eq sw_32 c hc (List.all_eq_true.mp cov_32 c hc)

def keys_33 : List (Nat × Nat) := [(159, 33)]
theorem cov_33 : sl_33.all (fun c => keys_33.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_33 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_33 159 TrajT1Lo.g_159 TrajT1Lo.c_159 keys_33 = true := by decide +kernel
theorem ok_33 : ∀ c ∈ sl_33, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 159 TrajT1Lo.g_159 TrajT1Lo.c_159 keys_33 TrajT1Lo.g_159_eq TrajT1Lo.c_159_eq sw_33 c hc (List.all_eq_true.mp cov_33 c hc)

def keys_34 : List (Nat × Nat) := [(163, 34)]
theorem cov_34 : sl_34.all (fun c => keys_34.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_34 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk17.dpTab 1 919 WeightMode.linear sl_34 163 TrajT1Lo.g_163 TrajT1Lo.c_163 keys_34 = true := by decide +kernel
theorem ok_34 : ∀ c ∈ sl_34, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch17 163 TrajT1Lo.g_163 TrajT1Lo.c_163 keys_34 TrajT1Lo.g_163_eq TrajT1Lo.c_163_eq sw_34 c hc (List.all_eq_true.mp cov_34 c hc)

theorem rem_35_ok : ∀ c ∈ rem_35, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := by
  rw [rem_35_nil]; intro c hc; nomatch hc
theorem rem_34_ok : ∀ c ∈ rem_34, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_34 hc with
  | Or.inl h => ok_34 c h
  | Or.inr h => rem_35_ok c h
theorem rem_33_ok : ∀ c ∈ rem_33, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_33 hc with
  | Or.inl h => ok_33 c h
  | Or.inr h => rem_34_ok c h
theorem rem_32_ok : ∀ c ∈ rem_32, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_32 hc with
  | Or.inl h => ok_32 c h
  | Or.inr h => rem_33_ok c h
theorem rem_31_ok : ∀ c ∈ rem_31, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_31 hc with
  | Or.inl h => ok_31 c h
  | Or.inr h => rem_32_ok c h
theorem rem_30_ok : ∀ c ∈ rem_30, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_30 hc with
  | Or.inl h => ok_30 c h
  | Or.inr h => rem_31_ok c h
theorem rem_29_ok : ∀ c ∈ rem_29, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_29 hc with
  | Or.inl h => ok_29 c h
  | Or.inr h => rem_30_ok c h
theorem rem_28_ok : ∀ c ∈ rem_28, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_28 hc with
  | Or.inl h => ok_28 c h
  | Or.inr h => rem_29_ok c h
theorem rem_27_ok : ∀ c ∈ rem_27, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_27 hc with
  | Or.inl h => ok_27 c h
  | Or.inr h => rem_28_ok c h
theorem rem_26_ok : ∀ c ∈ rem_26, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_26 hc with
  | Or.inl h => ok_26 c h
  | Or.inr h => rem_27_ok c h
theorem rem_25_ok : ∀ c ∈ rem_25, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_25 hc with
  | Or.inl h => ok_25 c h
  | Or.inr h => rem_26_ok c h
theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_24 hc with
  | Or.inl h => ok_24 c h
  | Or.inr h => rem_25_ok c h
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk17.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh17Internal

theorem ordCh17_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk17.certs, OrdCellCertOK sharedGridsExt chunk17.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch17 (OrdCh17Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
