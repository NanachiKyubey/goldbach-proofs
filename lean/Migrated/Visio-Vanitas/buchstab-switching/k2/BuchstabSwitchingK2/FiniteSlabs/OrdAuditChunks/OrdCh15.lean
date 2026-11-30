import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch3
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_Ch1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh15Internal

def rem_0 : List FiniteCellCert := chunk15.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 3
def rem_2 : List FiniteCellCert := rem_1.drop 3
def sl_2 : List FiniteCellCert := rem_2.take 3
def rem_3 : List FiniteCellCert := rem_2.drop 3
def sl_3 : List FiniteCellCert := rem_3.take 2
def rem_4 : List FiniteCellCert := rem_3.drop 2
def sl_4 : List FiniteCellCert := rem_4.take 3
def rem_5 : List FiniteCellCert := rem_4.drop 3
def sl_5 : List FiniteCellCert := rem_5.take 2
def rem_6 : List FiniteCellCert := rem_5.drop 2
def sl_6 : List FiniteCellCert := rem_6.take 3
def rem_7 : List FiniteCellCert := rem_6.drop 3
def sl_7 : List FiniteCellCert := rem_7.take 3
def rem_8 : List FiniteCellCert := rem_7.drop 3
def sl_8 : List FiniteCellCert := rem_8.take 2
def rem_9 : List FiniteCellCert := rem_8.drop 2
def sl_9 : List FiniteCellCert := rem_9.take 3
def rem_10 : List FiniteCellCert := rem_9.drop 3
def sl_10 : List FiniteCellCert := rem_10.take 2
def rem_11 : List FiniteCellCert := rem_10.drop 2
def sl_11 : List FiniteCellCert := rem_11.take 3
def rem_12 : List FiniteCellCert := rem_11.drop 3
def sl_12 : List FiniteCellCert := rem_12.take 3
def rem_13 : List FiniteCellCert := rem_12.drop 3
def sl_13 : List FiniteCellCert := rem_13.take 2
def rem_14 : List FiniteCellCert := rem_13.drop 2
def sl_14 : List FiniteCellCert := rem_14.take 3
def rem_15 : List FiniteCellCert := rem_14.drop 3
def sl_15 : List FiniteCellCert := rem_15.take 2
def rem_16 : List FiniteCellCert := rem_15.drop 2
def sl_16 : List FiniteCellCert := rem_16.take 3
def rem_17 : List FiniteCellCert := rem_16.drop 3
def sl_17 : List FiniteCellCert := rem_17.take 3
def rem_18 : List FiniteCellCert := rem_17.drop 3
def sl_18 : List FiniteCellCert := rem_18.take 2
def rem_19 : List FiniteCellCert := rem_18.drop 2
def sl_19 : List FiniteCellCert := rem_19.take 1
def rem_20 : List FiniteCellCert := rem_19.drop 1
def sl_20 : List FiniteCellCert := rem_20.take 1
def rem_21 : List FiniteCellCert := rem_20.drop 1
def sl_21 : List FiniteCellCert := rem_21.take 2
def rem_22 : List FiniteCellCert := rem_21.drop 2
def sl_22 : List FiniteCellCert := rem_22.take 1
def rem_23 : List FiniteCellCert := rem_22.drop 1
def sl_23 : List FiniteCellCert := rem_23.take 1
def rem_24 : List FiniteCellCert := rem_23.drop 1
def sl_24 : List FiniteCellCert := rem_24.take 2
def rem_25 : List FiniteCellCert := rem_24.drop 2
def sl_25 : List FiniteCellCert := rem_25.take 1
def rem_26 : List FiniteCellCert := rem_25.drop 1
def sl_26 : List FiniteCellCert := rem_26.take 1
def rem_27 : List FiniteCellCert := rem_26.drop 1
def sl_27 : List FiniteCellCert := rem_27.take 1
def rem_28 : List FiniteCellCert := rem_27.drop 1
def sl_28 : List FiniteCellCert := rem_28.take 2
def rem_29 : List FiniteCellCert := rem_28.drop 2
def sl_29 : List FiniteCellCert := rem_29.take 1
def rem_30 : List FiniteCellCert := rem_29.drop 1
def sl_30 : List FiniteCellCert := rem_30.take 1
def rem_31 : List FiniteCellCert := rem_30.drop 1
def sl_31 : List FiniteCellCert := rem_31.take 2
def rem_32 : List FiniteCellCert := rem_31.drop 2
def sl_32 : List FiniteCellCert := rem_32.take 1
def rem_33 : List FiniteCellCert := rem_32.drop 1
def sl_33 : List FiniteCellCert := rem_33.take 1
def rem_34 : List FiniteCellCert := rem_33.drop 1
def sl_34 : List FiniteCellCert := rem_34.take 1
def rem_35 : List FiniteCellCert := rem_34.drop 1
def sl_35 : List FiniteCellCert := rem_35.take 1
def rem_36 : List FiniteCellCert := rem_35.drop 1
def sl_36 : List FiniteCellCert := rem_36.take 1
def rem_37 : List FiniteCellCert := rem_36.drop 1
def sl_37 : List FiniteCellCert := rem_37.take 1
def rem_38 : List FiniteCellCert := rem_37.drop 1
def sl_38 : List FiniteCellCert := rem_38.take 1
def rem_39 : List FiniteCellCert := rem_38.drop 1
def sl_39 : List FiniteCellCert := rem_39.take 1
def rem_40 : List FiniteCellCert := rem_39.drop 1
def sl_40 : List FiniteCellCert := rem_40.take 1
def rem_41 : List FiniteCellCert := rem_40.drop 1
theorem rem_41_nil : rem_41 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(156, 131)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_0 156 TrajT8L.g_156 TrajT8L.c_156 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 156 TrajT8L.g_156 TrajT8L.c_156 keys_0 TrajT8L.g_156_eq TrajT8L.c_156_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(157, 132)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_1 157 TrajT8L.g_157 TrajT8L.c_157 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 157 TrajT8L.g_157 TrajT8L.c_157 keys_1 TrajT8L.g_157_eq TrajT8L.c_157_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(158, 133)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_2 158 TrajT8L.g_158 TrajT8L.c_158 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 158 TrajT8L.g_158 TrajT8L.c_158 keys_2 TrajT8L.g_158_eq TrajT8L.c_158_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(159, 134)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_3 159 TrajT8L.g_159 TrajT8L.c_159 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 159 TrajT8L.g_159 TrajT8L.c_159 keys_3 TrajT8L.g_159_eq TrajT8L.c_159_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(160, 135)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_4 160 TrajT8L.g_160 TrajT8L.c_160 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 160 TrajT8L.g_160 TrajT8L.c_160 keys_4 TrajT8L.g_160_eq TrajT8L.c_160_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(161, 136)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_5 161 TrajT8L.g_161 TrajT8L.c_161 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 161 TrajT8L.g_161 TrajT8L.c_161 keys_5 TrajT8L.g_161_eq TrajT8L.c_161_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(162, 137)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_6 162 TrajT8L.g_162 TrajT8L.c_162 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 162 TrajT8L.g_162 TrajT8L.c_162 keys_6 TrajT8L.g_162_eq TrajT8L.c_162_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(163, 138)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_7 163 TrajT8L.g_163 TrajT8L.c_163 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 163 TrajT8L.g_163 TrajT8L.c_163 keys_7 TrajT8L.g_163_eq TrajT8L.c_163_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(164, 139)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_8 164 TrajT8L.g_164 TrajT8L.c_164 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 164 TrajT8L.g_164 TrajT8L.c_164 keys_8 TrajT8L.g_164_eq TrajT8L.c_164_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(165, 140)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_9 165 TrajT8L.g_165 TrajT8L.c_165 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 165 TrajT8L.g_165 TrajT8L.c_165 keys_9 TrajT8L.g_165_eq TrajT8L.c_165_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(166, 141)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_10 166 TrajT8L.g_166 TrajT8L.c_166 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 166 TrajT8L.g_166 TrajT8L.c_166 keys_10 TrajT8L.g_166_eq TrajT8L.c_166_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(167, 142)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_11 167 TrajT8L.g_167 TrajT8L.c_167 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 167 TrajT8L.g_167 TrajT8L.c_167 keys_11 TrajT8L.g_167_eq TrajT8L.c_167_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(168, 143)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_12 168 TrajT8L.g_168 TrajT8L.c_168 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 168 TrajT8L.g_168 TrajT8L.c_168 keys_12 TrajT8L.g_168_eq TrajT8L.c_168_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(169, 144)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_13 169 TrajT8L.g_169 TrajT8L.c_169 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 169 TrajT8L.g_169 TrajT8L.c_169 keys_13 TrajT8L.g_169_eq TrajT8L.c_169_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(170, 145)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_14 170 TrajT8L.g_170 TrajT8L.c_170 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 170 TrajT8L.g_170 TrajT8L.c_170 keys_14 TrajT8L.g_170_eq TrajT8L.c_170_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(171, 146)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_15 171 TrajT8L.g_171 TrajT8L.c_171 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 171 TrajT8L.g_171 TrajT8L.c_171 keys_15 TrajT8L.g_171_eq TrajT8L.c_171_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(172, 147)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_16 172 TrajT8L.g_172 TrajT8L.c_172 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 172 TrajT8L.g_172 TrajT8L.c_172 keys_16 TrajT8L.g_172_eq TrajT8L.c_172_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(173, 148)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_17 173 TrajT8L.g_173 TrajT8L.c_173 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 173 TrajT8L.g_173 TrajT8L.c_173 keys_17 TrajT8L.g_173_eq TrajT8L.c_173_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(174, 149)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk15.dpTab 8 982 WeightMode.linear sl_18 174 TrajT8L.g_174 TrajT8L.c_174 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 174 TrajT8L.g_174 TrajT8L.c_174 keys_18 TrajT8L.g_174_eq TrajT8L.c_174_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(87, 150)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_19 87 TrajT4.g_87 TrajT4.c_87 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 87 TrajT4.g_87 TrajT4.c_87 keys_19 TrajT4.g_87_eq TrajT4.c_87_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(88, 151)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_20 88 TrajT4.g_88 TrajT4.c_88 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 88 TrajT4.g_88 TrajT4.c_88 keys_20 TrajT4.g_88_eq TrajT4.c_88_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(89, 152)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_21 89 TrajT4.g_89 TrajT4.c_89 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 89 TrajT4.g_89 TrajT4.c_89 keys_21 TrajT4.g_89_eq TrajT4.c_89_eq sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(90, 153)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_22 90 TrajT4.g_90 TrajT4.c_90 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 90 TrajT4.g_90 TrajT4.c_90 keys_22 TrajT4.g_90_eq TrajT4.c_90_eq sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(91, 154)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_23 91 TrajT4.g_91 TrajT4.c_91 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 91 TrajT4.g_91 TrajT4.c_91 keys_23 TrajT4.g_91_eq TrajT4.c_91_eq sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

def keys_24 : List (Nat × Nat) := [(92, 155)]
theorem cov_24 : sl_24.all (fun c => keys_24.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_24 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_24 92 TrajT4.g_92 TrajT4.c_92 keys_24 = true := by decide +kernel
theorem ok_24 : ∀ c ∈ sl_24, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 92 TrajT4.g_92 TrajT4.c_92 keys_24 TrajT4.g_92_eq TrajT4.c_92_eq sw_24 c hc (List.all_eq_true.mp cov_24 c hc)

def keys_25 : List (Nat × Nat) := [(93, 156)]
theorem cov_25 : sl_25.all (fun c => keys_25.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_25 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_25 93 TrajT4.g_93 TrajT4.c_93 keys_25 = true := by decide +kernel
theorem ok_25 : ∀ c ∈ sl_25, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 93 TrajT4.g_93 TrajT4.c_93 keys_25 TrajT4.g_93_eq TrajT4.c_93_eq sw_25 c hc (List.all_eq_true.mp cov_25 c hc)

def keys_26 : List (Nat × Nat) := [(94, 157)]
theorem cov_26 : sl_26.all (fun c => keys_26.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_26 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_26 94 TrajT4.g_94 TrajT4.c_94 keys_26 = true := by decide +kernel
theorem ok_26 : ∀ c ∈ sl_26, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 94 TrajT4.g_94 TrajT4.c_94 keys_26 TrajT4.g_94_eq TrajT4.c_94_eq sw_26 c hc (List.all_eq_true.mp cov_26 c hc)

def keys_27 : List (Nat × Nat) := [(95, 158)]
theorem cov_27 : sl_27.all (fun c => keys_27.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_27 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_27 95 TrajT4.g_95 TrajT4.c_95 keys_27 = true := by decide +kernel
theorem ok_27 : ∀ c ∈ sl_27, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 95 TrajT4.g_95 TrajT4.c_95 keys_27 TrajT4.g_95_eq TrajT4.c_95_eq sw_27 c hc (List.all_eq_true.mp cov_27 c hc)

def keys_28 : List (Nat × Nat) := [(96, 159)]
theorem cov_28 : sl_28.all (fun c => keys_28.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_28 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_28 96 TrajT4.g_96 TrajT4.c_96 keys_28 = true := by decide +kernel
theorem ok_28 : ∀ c ∈ sl_28, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 96 TrajT4.g_96 TrajT4.c_96 keys_28 TrajT4.g_96_eq TrajT4.c_96_eq sw_28 c hc (List.all_eq_true.mp cov_28 c hc)

def keys_29 : List (Nat × Nat) := [(97, 160)]
theorem cov_29 : sl_29.all (fun c => keys_29.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_29 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_29 97 TrajT4.g_97 TrajT4.c_97 keys_29 = true := by decide +kernel
theorem ok_29 : ∀ c ∈ sl_29, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 97 TrajT4.g_97 TrajT4.c_97 keys_29 TrajT4.g_97_eq TrajT4.c_97_eq sw_29 c hc (List.all_eq_true.mp cov_29 c hc)

def keys_30 : List (Nat × Nat) := [(98, 161)]
theorem cov_30 : sl_30.all (fun c => keys_30.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_30 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_30 98 TrajT4.g_98 TrajT4.c_98 keys_30 = true := by decide +kernel
theorem ok_30 : ∀ c ∈ sl_30, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 98 TrajT4.g_98 TrajT4.c_98 keys_30 TrajT4.g_98_eq TrajT4.c_98_eq sw_30 c hc (List.all_eq_true.mp cov_30 c hc)

def keys_31 : List (Nat × Nat) := [(99, 162)]
theorem cov_31 : sl_31.all (fun c => keys_31.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_31 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_31 99 TrajT4.g_99 TrajT4.c_99 keys_31 = true := by decide +kernel
theorem ok_31 : ∀ c ∈ sl_31, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 99 TrajT4.g_99 TrajT4.c_99 keys_31 TrajT4.g_99_eq TrajT4.c_99_eq sw_31 c hc (List.all_eq_true.mp cov_31 c hc)

def keys_32 : List (Nat × Nat) := [(100, 163)]
theorem cov_32 : sl_32.all (fun c => keys_32.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_32 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_32 100 TrajT4.g_100 TrajT4.c_100 keys_32 = true := by decide +kernel
theorem ok_32 : ∀ c ∈ sl_32, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 100 TrajT4.g_100 TrajT4.c_100 keys_32 TrajT4.g_100_eq TrajT4.c_100_eq sw_32 c hc (List.all_eq_true.mp cov_32 c hc)

def keys_33 : List (Nat × Nat) := [(101, 164)]
theorem cov_33 : sl_33.all (fun c => keys_33.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_33 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_33 101 TrajT4.g_101 TrajT4.c_101 keys_33 = true := by decide +kernel
theorem ok_33 : ∀ c ∈ sl_33, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 101 TrajT4.g_101 TrajT4.c_101 keys_33 TrajT4.g_101_eq TrajT4.c_101_eq sw_33 c hc (List.all_eq_true.mp cov_33 c hc)

def keys_34 : List (Nat × Nat) := [(102, 165)]
theorem cov_34 : sl_34.all (fun c => keys_34.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_34 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_34 102 TrajT4.g_102 TrajT4.c_102 keys_34 = true := by decide +kernel
theorem ok_34 : ∀ c ∈ sl_34, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 102 TrajT4.g_102 TrajT4.c_102 keys_34 TrajT4.g_102_eq TrajT4.c_102_eq sw_34 c hc (List.all_eq_true.mp cov_34 c hc)

def keys_35 : List (Nat × Nat) := [(103, 166)]
theorem cov_35 : sl_35.all (fun c => keys_35.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_35 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_35 103 TrajT4.g_103 TrajT4.c_103 keys_35 = true := by decide +kernel
theorem ok_35 : ∀ c ∈ sl_35, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 103 TrajT4.g_103 TrajT4.c_103 keys_35 TrajT4.g_103_eq TrajT4.c_103_eq sw_35 c hc (List.all_eq_true.mp cov_35 c hc)

def keys_36 : List (Nat × Nat) := [(104, 167)]
theorem cov_36 : sl_36.all (fun c => keys_36.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_36 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_36 104 TrajT4.g_104 TrajT4.c_104 keys_36 = true := by decide +kernel
theorem ok_36 : ∀ c ∈ sl_36, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 104 TrajT4.g_104 TrajT4.c_104 keys_36 TrajT4.g_104_eq TrajT4.c_104_eq sw_36 c hc (List.all_eq_true.mp cov_36 c hc)

def keys_37 : List (Nat × Nat) := [(105, 168)]
theorem cov_37 : sl_37.all (fun c => keys_37.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_37 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_37 105 TrajT4.g_105 TrajT4.c_105 keys_37 = true := by decide +kernel
theorem ok_37 : ∀ c ∈ sl_37, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 105 TrajT4.g_105 TrajT4.c_105 keys_37 TrajT4.g_105_eq TrajT4.c_105_eq sw_37 c hc (List.all_eq_true.mp cov_37 c hc)

def keys_38 : List (Nat × Nat) := [(106, 169)]
theorem cov_38 : sl_38.all (fun c => keys_38.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_38 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_38 106 TrajT4.g_106 TrajT4.c_106 keys_38 = true := by decide +kernel
theorem ok_38 : ∀ c ∈ sl_38, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 106 TrajT4.g_106 TrajT4.c_106 keys_38 TrajT4.g_106_eq TrajT4.c_106_eq sw_38 c hc (List.all_eq_true.mp cov_38 c hc)

def keys_39 : List (Nat × Nat) := [(107, 170)]
theorem cov_39 : sl_39.all (fun c => keys_39.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_39 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_39 107 TrajT4.g_107 TrajT4.c_107 keys_39 = true := by decide +kernel
theorem ok_39 : ∀ c ∈ sl_39, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 107 TrajT4.g_107 TrajT4.c_107 keys_39 TrajT4.g_107_eq TrajT4.c_107_eq sw_39 c hc (List.all_eq_true.mp cov_39 c hc)

def keys_40 : List (Nat × Nat) := [(108, 171)]
theorem cov_40 : sl_40.all (fun c => keys_40.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_40 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk15.dpTab 4 745 WeightMode.linear sl_40 108 TrajT4.g_108 TrajT4.c_108 keys_40 = true := by decide +kernel
theorem ok_40 : ∀ c ∈ sl_40, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch15 108 TrajT4.g_108 TrajT4.c_108 keys_40 TrajT4.g_108_eq TrajT4.c_108_eq sw_40 c hc (List.all_eq_true.mp cov_40 c hc)

theorem rem_41_ok : ∀ c ∈ rem_41, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := by
  rw [rem_41_nil]; intro c hc; nomatch hc
theorem rem_40_ok : ∀ c ∈ rem_40, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_40 hc with
  | Or.inl h => ok_40 c h
  | Or.inr h => rem_41_ok c h
theorem rem_39_ok : ∀ c ∈ rem_39, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_39 hc with
  | Or.inl h => ok_39 c h
  | Or.inr h => rem_40_ok c h
theorem rem_38_ok : ∀ c ∈ rem_38, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_38 hc with
  | Or.inl h => ok_38 c h
  | Or.inr h => rem_39_ok c h
theorem rem_37_ok : ∀ c ∈ rem_37, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_37 hc with
  | Or.inl h => ok_37 c h
  | Or.inr h => rem_38_ok c h
theorem rem_36_ok : ∀ c ∈ rem_36, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_36 hc with
  | Or.inl h => ok_36 c h
  | Or.inr h => rem_37_ok c h
theorem rem_35_ok : ∀ c ∈ rem_35, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_35 hc with
  | Or.inl h => ok_35 c h
  | Or.inr h => rem_36_ok c h
theorem rem_34_ok : ∀ c ∈ rem_34, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_34 hc with
  | Or.inl h => ok_34 c h
  | Or.inr h => rem_35_ok c h
theorem rem_33_ok : ∀ c ∈ rem_33, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_33 hc with
  | Or.inl h => ok_33 c h
  | Or.inr h => rem_34_ok c h
theorem rem_32_ok : ∀ c ∈ rem_32, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_32 hc with
  | Or.inl h => ok_32 c h
  | Or.inr h => rem_33_ok c h
theorem rem_31_ok : ∀ c ∈ rem_31, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_31 hc with
  | Or.inl h => ok_31 c h
  | Or.inr h => rem_32_ok c h
theorem rem_30_ok : ∀ c ∈ rem_30, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_30 hc with
  | Or.inl h => ok_30 c h
  | Or.inr h => rem_31_ok c h
theorem rem_29_ok : ∀ c ∈ rem_29, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_29 hc with
  | Or.inl h => ok_29 c h
  | Or.inr h => rem_30_ok c h
theorem rem_28_ok : ∀ c ∈ rem_28, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_28 hc with
  | Or.inl h => ok_28 c h
  | Or.inr h => rem_29_ok c h
theorem rem_27_ok : ∀ c ∈ rem_27, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_27 hc with
  | Or.inl h => ok_27 c h
  | Or.inr h => rem_28_ok c h
theorem rem_26_ok : ∀ c ∈ rem_26, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_26 hc with
  | Or.inl h => ok_26 c h
  | Or.inr h => rem_27_ok c h
theorem rem_25_ok : ∀ c ∈ rem_25, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_25 hc with
  | Or.inl h => ok_25 c h
  | Or.inr h => rem_26_ok c h
theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_24 hc with
  | Or.inl h => ok_24 c h
  | Or.inr h => rem_25_ok c h
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk15.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh15Internal

theorem ordCh15_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk15.certs, OrdCellCertOK sharedGridsExt chunk15.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch15 (OrdCh15Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
