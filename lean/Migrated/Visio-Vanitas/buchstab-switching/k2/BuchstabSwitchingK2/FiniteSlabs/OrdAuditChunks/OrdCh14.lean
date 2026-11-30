import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh14Internal

def rem_0 : List FiniteCellCert := chunk14.certs
def sl_0 : List FiniteCellCert := rem_0.take 4
def rem_1 : List FiniteCellCert := rem_0.drop 4
def sl_1 : List FiniteCellCert := rem_1.take 4
def rem_2 : List FiniteCellCert := rem_1.drop 4
def sl_2 : List FiniteCellCert := rem_2.take 2
def rem_3 : List FiniteCellCert := rem_2.drop 2
def sl_3 : List FiniteCellCert := rem_3.take 3
def rem_4 : List FiniteCellCert := rem_3.drop 3
def sl_4 : List FiniteCellCert := rem_4.take 2
def rem_5 : List FiniteCellCert := rem_4.drop 2
def sl_5 : List FiniteCellCert := rem_5.take 3
def rem_6 : List FiniteCellCert := rem_5.drop 3
def sl_6 : List FiniteCellCert := rem_6.take 3
def rem_7 : List FiniteCellCert := rem_6.drop 3
def sl_7 : List FiniteCellCert := rem_7.take 2
def rem_8 : List FiniteCellCert := rem_7.drop 2
def sl_8 : List FiniteCellCert := rem_8.take 3
def rem_9 : List FiniteCellCert := rem_8.drop 3
def sl_9 : List FiniteCellCert := rem_9.take 2
def rem_10 : List FiniteCellCert := rem_9.drop 2
def sl_10 : List FiniteCellCert := rem_10.take 3
def rem_11 : List FiniteCellCert := rem_10.drop 3
def sl_11 : List FiniteCellCert := rem_11.take 3
def rem_12 : List FiniteCellCert := rem_11.drop 3
def sl_12 : List FiniteCellCert := rem_12.take 2
def rem_13 : List FiniteCellCert := rem_12.drop 2
def sl_13 : List FiniteCellCert := rem_13.take 3
def rem_14 : List FiniteCellCert := rem_13.drop 3
def sl_14 : List FiniteCellCert := rem_14.take 2
def rem_15 : List FiniteCellCert := rem_14.drop 2
def sl_15 : List FiniteCellCert := rem_15.take 3
def rem_16 : List FiniteCellCert := rem_15.drop 3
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
def sl_23 : List FiniteCellCert := rem_23.take 3
def rem_24 : List FiniteCellCert := rem_23.drop 3
def sl_24 : List FiniteCellCert := rem_24.take 3
def rem_25 : List FiniteCellCert := rem_24.drop 3
def sl_25 : List FiniteCellCert := rem_25.take 2
def rem_26 : List FiniteCellCert := rem_25.drop 2
def sl_26 : List FiniteCellCert := rem_26.take 3
def rem_27 : List FiniteCellCert := rem_26.drop 3
def sl_27 : List FiniteCellCert := rem_27.take 1
def rem_28 : List FiniteCellCert := rem_27.drop 1
theorem rem_28_nil : rem_28 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(129, 104)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_0 129 TrajT8L.g_129 TrajT8L.c_129 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 129 TrajT8L.g_129 TrajT8L.c_129 keys_0 TrajT8L.g_129_eq TrajT8L.c_129_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(130, 105)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_1 130 TrajT8L.g_130 TrajT8L.c_130 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 130 TrajT8L.g_130 TrajT8L.c_130 keys_1 TrajT8L.g_130_eq TrajT8L.c_130_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(131, 106)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_2 131 TrajT8L.g_131 TrajT8L.c_131 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 131 TrajT8L.g_131 TrajT8L.c_131 keys_2 TrajT8L.g_131_eq TrajT8L.c_131_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(132, 107)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_3 132 TrajT8L.g_132 TrajT8L.c_132 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 132 TrajT8L.g_132 TrajT8L.c_132 keys_3 TrajT8L.g_132_eq TrajT8L.c_132_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(133, 108)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_4 133 TrajT8L.g_133 TrajT8L.c_133 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 133 TrajT8L.g_133 TrajT8L.c_133 keys_4 TrajT8L.g_133_eq TrajT8L.c_133_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(134, 109)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_5 134 TrajT8L.g_134 TrajT8L.c_134 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 134 TrajT8L.g_134 TrajT8L.c_134 keys_5 TrajT8L.g_134_eq TrajT8L.c_134_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(135, 110)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_6 135 TrajT8L.g_135 TrajT8L.c_135 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 135 TrajT8L.g_135 TrajT8L.c_135 keys_6 TrajT8L.g_135_eq TrajT8L.c_135_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(136, 111)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_7 136 TrajT8L.g_136 TrajT8L.c_136 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 136 TrajT8L.g_136 TrajT8L.c_136 keys_7 TrajT8L.g_136_eq TrajT8L.c_136_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(137, 112)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_8 137 TrajT8L.g_137 TrajT8L.c_137 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 137 TrajT8L.g_137 TrajT8L.c_137 keys_8 TrajT8L.g_137_eq TrajT8L.c_137_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(138, 113)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_9 138 TrajT8L.g_138 TrajT8L.c_138 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 138 TrajT8L.g_138 TrajT8L.c_138 keys_9 TrajT8L.g_138_eq TrajT8L.c_138_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(139, 114)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_10 139 TrajT8L.g_139 TrajT8L.c_139 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 139 TrajT8L.g_139 TrajT8L.c_139 keys_10 TrajT8L.g_139_eq TrajT8L.c_139_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(140, 115)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_11 140 TrajT8L.g_140 TrajT8L.c_140 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 140 TrajT8L.g_140 TrajT8L.c_140 keys_11 TrajT8L.g_140_eq TrajT8L.c_140_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(141, 116)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_12 141 TrajT8L.g_141 TrajT8L.c_141 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 141 TrajT8L.g_141 TrajT8L.c_141 keys_12 TrajT8L.g_141_eq TrajT8L.c_141_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(142, 117)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_13 142 TrajT8L.g_142 TrajT8L.c_142 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 142 TrajT8L.g_142 TrajT8L.c_142 keys_13 TrajT8L.g_142_eq TrajT8L.c_142_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(143, 118)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_14 143 TrajT8L.g_143 TrajT8L.c_143 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 143 TrajT8L.g_143 TrajT8L.c_143 keys_14 TrajT8L.g_143_eq TrajT8L.c_143_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(144, 119)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_15 144 TrajT8L.g_144 TrajT8L.c_144 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 144 TrajT8L.g_144 TrajT8L.c_144 keys_15 TrajT8L.g_144_eq TrajT8L.c_144_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(145, 120)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_16 145 TrajT8L.g_145 TrajT8L.c_145 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 145 TrajT8L.g_145 TrajT8L.c_145 keys_16 TrajT8L.g_145_eq TrajT8L.c_145_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(146, 121)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_17 146 TrajT8L.g_146 TrajT8L.c_146 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 146 TrajT8L.g_146 TrajT8L.c_146 keys_17 TrajT8L.g_146_eq TrajT8L.c_146_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(147, 122)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_18 147 TrajT8L.g_147 TrajT8L.c_147 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 147 TrajT8L.g_147 TrajT8L.c_147 keys_18 TrajT8L.g_147_eq TrajT8L.c_147_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(148, 123)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_19 148 TrajT8L.g_148 TrajT8L.c_148 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 148 TrajT8L.g_148 TrajT8L.c_148 keys_19 TrajT8L.g_148_eq TrajT8L.c_148_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(149, 124)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_20 149 TrajT8L.g_149 TrajT8L.c_149 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 149 TrajT8L.g_149 TrajT8L.c_149 keys_20 TrajT8L.g_149_eq TrajT8L.c_149_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(150, 125)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_21 150 TrajT8L.g_150 TrajT8L.c_150 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 150 TrajT8L.g_150 TrajT8L.c_150 keys_21 TrajT8L.g_150_eq TrajT8L.c_150_eq sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(151, 126)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_22 151 TrajT8L.g_151 TrajT8L.c_151 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 151 TrajT8L.g_151 TrajT8L.c_151 keys_22 TrajT8L.g_151_eq TrajT8L.c_151_eq sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(152, 127)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_23 152 TrajT8L.g_152 TrajT8L.c_152 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 152 TrajT8L.g_152 TrajT8L.c_152 keys_23 TrajT8L.g_152_eq TrajT8L.c_152_eq sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

def keys_24 : List (Nat × Nat) := [(153, 128)]
theorem cov_24 : sl_24.all (fun c => keys_24.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_24 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_24 153 TrajT8L.g_153 TrajT8L.c_153 keys_24 = true := by decide +kernel
theorem ok_24 : ∀ c ∈ sl_24, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 153 TrajT8L.g_153 TrajT8L.c_153 keys_24 TrajT8L.g_153_eq TrajT8L.c_153_eq sw_24 c hc (List.all_eq_true.mp cov_24 c hc)

def keys_25 : List (Nat × Nat) := [(154, 129)]
theorem cov_25 : sl_25.all (fun c => keys_25.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_25 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_25 154 TrajT8L.g_154 TrajT8L.c_154 keys_25 = true := by decide +kernel
theorem ok_25 : ∀ c ∈ sl_25, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 154 TrajT8L.g_154 TrajT8L.c_154 keys_25 TrajT8L.g_154_eq TrajT8L.c_154_eq sw_25 c hc (List.all_eq_true.mp cov_25 c hc)

def keys_26 : List (Nat × Nat) := [(155, 130)]
theorem cov_26 : sl_26.all (fun c => keys_26.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_26 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_26 155 TrajT8L.g_155 TrajT8L.c_155 keys_26 = true := by decide +kernel
theorem ok_26 : ∀ c ∈ sl_26, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 155 TrajT8L.g_155 TrajT8L.c_155 keys_26 TrajT8L.g_155_eq TrajT8L.c_155_eq sw_26 c hc (List.all_eq_true.mp cov_26 c hc)

def keys_27 : List (Nat × Nat) := [(156, 131)]
theorem cov_27 : sl_27.all (fun c => keys_27.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_27 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk14.dpTab 8 982 WeightMode.linear sl_27 156 TrajT8L.g_156 TrajT8L.c_156 keys_27 = true := by decide +kernel
theorem ok_27 : ∀ c ∈ sl_27, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch14 156 TrajT8L.g_156 TrajT8L.c_156 keys_27 TrajT8L.g_156_eq TrajT8L.c_156_eq sw_27 c hc (List.all_eq_true.mp cov_27 c hc)

theorem rem_28_ok : ∀ c ∈ rem_28, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := by
  rw [rem_28_nil]; intro c hc; nomatch hc
theorem rem_27_ok : ∀ c ∈ rem_27, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_27 hc with
  | Or.inl h => ok_27 c h
  | Or.inr h => rem_28_ok c h
theorem rem_26_ok : ∀ c ∈ rem_26, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_26 hc with
  | Or.inl h => ok_26 c h
  | Or.inr h => rem_27_ok c h
theorem rem_25_ok : ∀ c ∈ rem_25, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_25 hc with
  | Or.inl h => ok_25 c h
  | Or.inr h => rem_26_ok c h
theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_24 hc with
  | Or.inl h => ok_24 c h
  | Or.inr h => rem_25_ok c h
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 4 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk14.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 4 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh14Internal

theorem ordCh14_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk14.certs, OrdCellCertOK sharedGridsExt chunk14.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch14 (OrdCh14Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
