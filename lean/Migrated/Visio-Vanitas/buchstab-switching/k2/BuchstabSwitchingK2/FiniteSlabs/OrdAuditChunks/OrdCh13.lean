import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh13Internal

def rem_0 : List FiniteCellCert := chunk13.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 9
def rem_2 : List FiniteCellCert := rem_1.drop 9
def sl_2 : List FiniteCellCert := rem_2.take 5
def rem_3 : List FiniteCellCert := rem_2.drop 5
def sl_3 : List FiniteCellCert := rem_3.take 5
def rem_4 : List FiniteCellCert := rem_3.drop 5
def sl_4 : List FiniteCellCert := rem_4.take 6
def rem_5 : List FiniteCellCert := rem_4.drop 6
def sl_5 : List FiniteCellCert := rem_5.take 5
def rem_6 : List FiniteCellCert := rem_5.drop 5
def sl_6 : List FiniteCellCert := rem_6.take 5
def rem_7 : List FiniteCellCert := rem_6.drop 5
def sl_7 : List FiniteCellCert := rem_7.take 5
def rem_8 : List FiniteCellCert := rem_7.drop 5
def sl_8 : List FiniteCellCert := rem_8.take 5
def rem_9 : List FiniteCellCert := rem_8.drop 5
def sl_9 : List FiniteCellCert := rem_9.take 6
def rem_10 : List FiniteCellCert := rem_9.drop 6
def sl_10 : List FiniteCellCert := rem_10.take 2
def rem_11 : List FiniteCellCert := rem_10.drop 2
def sl_11 : List FiniteCellCert := rem_11.take 3
def rem_12 : List FiniteCellCert := rem_11.drop 3
def sl_12 : List FiniteCellCert := rem_12.take 2
def rem_13 : List FiniteCellCert := rem_12.drop 2
def sl_13 : List FiniteCellCert := rem_13.take 3
def rem_14 : List FiniteCellCert := rem_13.drop 3
def sl_14 : List FiniteCellCert := rem_14.take 3
def rem_15 : List FiniteCellCert := rem_14.drop 3
def sl_15 : List FiniteCellCert := rem_15.take 2
def rem_16 : List FiniteCellCert := rem_15.drop 2
def sl_16 : List FiniteCellCert := rem_16.take 3
def rem_17 : List FiniteCellCert := rem_16.drop 3
def sl_17 : List FiniteCellCert := rem_17.take 2
def rem_18 : List FiniteCellCert := rem_17.drop 2
def sl_18 : List FiniteCellCert := rem_18.take 3
def rem_19 : List FiniteCellCert := rem_18.drop 3
def sl_19 : List FiniteCellCert := rem_19.take 3
def rem_20 : List FiniteCellCert := rem_19.drop 3
def sl_20 : List FiniteCellCert := rem_20.take 2
def rem_21 : List FiniteCellCert := rem_20.drop 2
def sl_21 : List FiniteCellCert := rem_21.take 3
def rem_22 : List FiniteCellCert := rem_21.drop 3
def sl_22 : List FiniteCellCert := rem_22.take 2
def rem_23 : List FiniteCellCert := rem_22.drop 2
def sl_23 : List FiniteCellCert := rem_23.take 2
def rem_24 : List FiniteCellCert := rem_23.drop 2
theorem rem_24_nil : rem_24 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(106, 81)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_0 106 TrajT8L.g_106 TrajT8L.c_106 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 106 TrajT8L.g_106 TrajT8L.c_106 keys_0 TrajT8L.g_106_eq TrajT8L.c_106_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(107, 82)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_1 107 TrajT8L.g_107 TrajT8L.c_107 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 107 TrajT8L.g_107 TrajT8L.c_107 keys_1 TrajT8L.g_107_eq TrajT8L.c_107_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(108, 83)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_2 108 TrajT8L.g_108 TrajT8L.c_108 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 108 TrajT8L.g_108 TrajT8L.c_108 keys_2 TrajT8L.g_108_eq TrajT8L.c_108_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(109, 84)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_3 109 TrajT8L.g_109 TrajT8L.c_109 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 109 TrajT8L.g_109 TrajT8L.c_109 keys_3 TrajT8L.g_109_eq TrajT8L.c_109_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(110, 85)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_4 110 TrajT8L.g_110 TrajT8L.c_110 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 110 TrajT8L.g_110 TrajT8L.c_110 keys_4 TrajT8L.g_110_eq TrajT8L.c_110_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(111, 86)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_5 111 TrajT8L.g_111 TrajT8L.c_111 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 111 TrajT8L.g_111 TrajT8L.c_111 keys_5 TrajT8L.g_111_eq TrajT8L.c_111_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(112, 87)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_6 112 TrajT8L.g_112 TrajT8L.c_112 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 112 TrajT8L.g_112 TrajT8L.c_112 keys_6 TrajT8L.g_112_eq TrajT8L.c_112_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(113, 88)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_7 113 TrajT8L.g_113 TrajT8L.c_113 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 113 TrajT8L.g_113 TrajT8L.c_113 keys_7 TrajT8L.g_113_eq TrajT8L.c_113_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(114, 89)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_8 114 TrajT8L.g_114 TrajT8L.c_114 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 114 TrajT8L.g_114 TrajT8L.c_114 keys_8 TrajT8L.g_114_eq TrajT8L.c_114_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(115, 90)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_9 115 TrajT8L.g_115 TrajT8L.c_115 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 115 TrajT8L.g_115 TrajT8L.c_115 keys_9 TrajT8L.g_115_eq TrajT8L.c_115_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(116, 91)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_10 116 TrajT8L.g_116 TrajT8L.c_116 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 116 TrajT8L.g_116 TrajT8L.c_116 keys_10 TrajT8L.g_116_eq TrajT8L.c_116_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(117, 92)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_11 117 TrajT8L.g_117 TrajT8L.c_117 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 117 TrajT8L.g_117 TrajT8L.c_117 keys_11 TrajT8L.g_117_eq TrajT8L.c_117_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(118, 93)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_12 118 TrajT8L.g_118 TrajT8L.c_118 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 118 TrajT8L.g_118 TrajT8L.c_118 keys_12 TrajT8L.g_118_eq TrajT8L.c_118_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(119, 94)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_13 119 TrajT8L.g_119 TrajT8L.c_119 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 119 TrajT8L.g_119 TrajT8L.c_119 keys_13 TrajT8L.g_119_eq TrajT8L.c_119_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(120, 95)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_14 120 TrajT8L.g_120 TrajT8L.c_120 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 120 TrajT8L.g_120 TrajT8L.c_120 keys_14 TrajT8L.g_120_eq TrajT8L.c_120_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(121, 96)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_15 121 TrajT8L.g_121 TrajT8L.c_121 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 121 TrajT8L.g_121 TrajT8L.c_121 keys_15 TrajT8L.g_121_eq TrajT8L.c_121_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(122, 97)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_16 122 TrajT8L.g_122 TrajT8L.c_122 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 122 TrajT8L.g_122 TrajT8L.c_122 keys_16 TrajT8L.g_122_eq TrajT8L.c_122_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(123, 98)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_17 123 TrajT8L.g_123 TrajT8L.c_123 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 123 TrajT8L.g_123 TrajT8L.c_123 keys_17 TrajT8L.g_123_eq TrajT8L.c_123_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(124, 99)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_18 124 TrajT8L.g_124 TrajT8L.c_124 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 124 TrajT8L.g_124 TrajT8L.c_124 keys_18 TrajT8L.g_124_eq TrajT8L.c_124_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(125, 100)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_19 125 TrajT8L.g_125 TrajT8L.c_125 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 125 TrajT8L.g_125 TrajT8L.c_125 keys_19 TrajT8L.g_125_eq TrajT8L.c_125_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(126, 101)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_20 126 TrajT8L.g_126 TrajT8L.c_126 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 126 TrajT8L.g_126 TrajT8L.c_126 keys_20 TrajT8L.g_126_eq TrajT8L.c_126_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(127, 102)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_21 127 TrajT8L.g_127 TrajT8L.c_127 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 127 TrajT8L.g_127 TrajT8L.c_127 keys_21 TrajT8L.g_127_eq TrajT8L.c_127_eq sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(128, 103)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_22 128 TrajT8L.g_128 TrajT8L.c_128 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 128 TrajT8L.g_128 TrajT8L.c_128 keys_22 TrajT8L.g_128_eq TrajT8L.c_128_eq sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(129, 104)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk13.dpTab 8 982 WeightMode.linear sl_23 129 TrajT8L.g_129 TrajT8L.c_129 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch13 129 TrajT8L.g_129 TrajT8L.c_129 keys_23 TrajT8L.g_129_eq TrajT8L.c_129_eq sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := by
  rw [rem_24_nil]; intro c hc; nomatch hc
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 6 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 6 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 9 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk13.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh13Internal

theorem ordCh13_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk13.certs, OrdCellCertOK sharedGridsExt chunk13.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch13 (OrdCh13Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
