import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch29
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch18
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch30
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch19
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch31
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch32
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch20
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_G_Ch33
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Ch21

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh18Internal

def rem_0 : List FiniteCellCert := chunk18.certs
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
def sl_35 : List FiniteCellCert := rem_35.take 1
def rem_36 : List FiniteCellCert := rem_35.drop 1
theorem rem_36_nil : rem_36 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(166, 0)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_0 166 TrajT1Hi.g_166 TrajT1Hi.c_166 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 166 TrajT1Hi.g_166 TrajT1Hi.c_166 keys_0 TrajT1Hi.g_166_eq TrajT1Hi.c_166_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(170, 1)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_1 170 TrajT1Hi.g_170 TrajT1Hi.c_170 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 170 TrajT1Hi.g_170 TrajT1Hi.c_170 keys_1 TrajT1Hi.g_170_eq TrajT1Hi.c_170_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(173, 2)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_2 173 TrajT1Hi.g_173 TrajT1Hi.c_173 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 173 TrajT1Hi.g_173 TrajT1Hi.c_173 keys_2 TrajT1Hi.g_173_eq TrajT1Hi.c_173_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(177, 3)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_3 177 TrajT1Hi.g_177 TrajT1Hi.c_177 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 177 TrajT1Hi.g_177 TrajT1Hi.c_177 keys_3 TrajT1Hi.g_177_eq TrajT1Hi.c_177_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(180, 4)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_4 180 TrajT1Hi.g_180 TrajT1Hi.c_180 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 180 TrajT1Hi.g_180 TrajT1Hi.c_180 keys_4 TrajT1Hi.g_180_eq TrajT1Hi.c_180_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(184, 5)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_5 184 TrajT1Hi.g_184 TrajT1Hi.c_184 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 184 TrajT1Hi.g_184 TrajT1Hi.c_184 keys_5 TrajT1Hi.g_184_eq TrajT1Hi.c_184_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(187, 6)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_6 187 TrajT1Hi.g_187 TrajT1Hi.c_187 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 187 TrajT1Hi.g_187 TrajT1Hi.c_187 keys_6 TrajT1Hi.g_187_eq TrajT1Hi.c_187_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(191, 7)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_7 191 TrajT1Hi.g_191 TrajT1Hi.c_191 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 191 TrajT1Hi.g_191 TrajT1Hi.c_191 keys_7 TrajT1Hi.g_191_eq TrajT1Hi.c_191_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(194, 8)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_8 194 TrajT1Hi.g_194 TrajT1Hi.c_194 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 194 TrajT1Hi.g_194 TrajT1Hi.c_194 keys_8 TrajT1Hi.g_194_eq TrajT1Hi.c_194_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(197, 9)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_9 197 TrajT1Hi.g_197 TrajT1Hi.c_197 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 197 TrajT1Hi.g_197 TrajT1Hi.c_197 keys_9 TrajT1Hi.g_197_eq TrajT1Hi.c_197_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(201, 10)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_10 201 TrajT1Hi.g_201 TrajT1Hi.c_201 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 201 TrajT1Hi.g_201 TrajT1Hi.c_201 keys_10 TrajT1Hi.g_201_eq TrajT1Hi.c_201_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(204, 11)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_11 204 TrajT1Hi.g_204 TrajT1Hi.c_204 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 204 TrajT1Hi.g_204 TrajT1Hi.c_204 keys_11 TrajT1Hi.g_204_eq TrajT1Hi.c_204_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(210, 12)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_12 210 TrajT1Hi.g_210 TrajT1Hi.c_210 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 210 TrajT1Hi.g_210 TrajT1Hi.c_210 keys_12 TrajT1Hi.g_210_eq TrajT1Hi.c_210_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(215, 13)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_13 215 TrajT1Hi.g_215 TrajT1Hi.c_215 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 215 TrajT1Hi.g_215 TrajT1Hi.c_215 keys_13 TrajT1Hi.g_215_eq TrajT1Hi.c_215_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(220, 14)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_14 220 TrajT1Hi.g_220 TrajT1Hi.c_220 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 220 TrajT1Hi.g_220 TrajT1Hi.c_220 keys_14 TrajT1Hi.g_220_eq TrajT1Hi.c_220_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(225, 15)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_15 225 TrajT1Hi.g_225 TrajT1Hi.c_225 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 225 TrajT1Hi.g_225 TrajT1Hi.c_225 keys_15 TrajT1Hi.g_225_eq TrajT1Hi.c_225_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(230, 16)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_16 230 TrajT1Hi.g_230 TrajT1Hi.c_230 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 230 TrajT1Hi.g_230 TrajT1Hi.c_230 keys_16 TrajT1Hi.g_230_eq TrajT1Hi.c_230_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(235, 17)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_17 235 TrajT1Hi.g_235 TrajT1Hi.c_235 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 235 TrajT1Hi.g_235 TrajT1Hi.c_235 keys_17 TrajT1Hi.g_235_eq TrajT1Hi.c_235_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(241, 18)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_18 241 TrajT1Hi.g_241 TrajT1Hi.c_241 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 241 TrajT1Hi.g_241 TrajT1Hi.c_241 keys_18 TrajT1Hi.g_241_eq TrajT1Hi.c_241_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(246, 19)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_19 246 TrajT1Hi.g_246 TrajT1Hi.c_246 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 246 TrajT1Hi.g_246 TrajT1Hi.c_246 keys_19 TrajT1Hi.g_246_eq TrajT1Hi.c_246_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(251, 20)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_20 251 TrajT1Hi.g_251 TrajT1Hi.c_251 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 251 TrajT1Hi.g_251 TrajT1Hi.c_251 keys_20 TrajT1Hi.g_251_eq TrajT1Hi.c_251_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(256, 21)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_21 256 TrajT1Hi.g_256 TrajT1Hi.c_256 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 256 TrajT1Hi.g_256 TrajT1Hi.c_256 keys_21 TrajT1Hi.g_256_eq TrajT1Hi.c_256_eq sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(261, 22)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_22 261 TrajT1Hi.g_261 TrajT1Hi.c_261 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 261 TrajT1Hi.g_261 TrajT1Hi.c_261 keys_22 TrajT1Hi.g_261_eq TrajT1Hi.c_261_eq sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(267, 23)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_23 267 TrajT1Hi.g_267 TrajT1Hi.c_267 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 267 TrajT1Hi.g_267 TrajT1Hi.c_267 keys_23 TrajT1Hi.g_267_eq TrajT1Hi.c_267_eq sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

def keys_24 : List (Nat × Nat) := [(272, 24)]
theorem cov_24 : sl_24.all (fun c => keys_24.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_24 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_24 272 TrajT1Hi.g_272 TrajT1Hi.c_272 keys_24 = true := by decide +kernel
theorem ok_24 : ∀ c ∈ sl_24, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 272 TrajT1Hi.g_272 TrajT1Hi.c_272 keys_24 TrajT1Hi.g_272_eq TrajT1Hi.c_272_eq sw_24 c hc (List.all_eq_true.mp cov_24 c hc)

def keys_25 : List (Nat × Nat) := [(279, 25)]
theorem cov_25 : sl_25.all (fun c => keys_25.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_25 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_25 279 TrajT1Hi.g_279 TrajT1Hi.c_279 keys_25 = true := by decide +kernel
theorem ok_25 : ∀ c ∈ sl_25, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 279 TrajT1Hi.g_279 TrajT1Hi.c_279 keys_25 TrajT1Hi.g_279_eq TrajT1Hi.c_279_eq sw_25 c hc (List.all_eq_true.mp cov_25 c hc)

def keys_26 : List (Nat × Nat) := [(286, 26)]
theorem cov_26 : sl_26.all (fun c => keys_26.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_26 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_26 286 TrajT1Hi.g_286 TrajT1Hi.c_286 keys_26 = true := by decide +kernel
theorem ok_26 : ∀ c ∈ sl_26, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 286 TrajT1Hi.g_286 TrajT1Hi.c_286 keys_26 TrajT1Hi.g_286_eq TrajT1Hi.c_286_eq sw_26 c hc (List.all_eq_true.mp cov_26 c hc)

def keys_27 : List (Nat × Nat) := [(293, 27)]
theorem cov_27 : sl_27.all (fun c => keys_27.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_27 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_27 293 TrajT1Hi.g_293 TrajT1Hi.c_293 keys_27 = true := by decide +kernel
theorem ok_27 : ∀ c ∈ sl_27, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 293 TrajT1Hi.g_293 TrajT1Hi.c_293 keys_27 TrajT1Hi.g_293_eq TrajT1Hi.c_293_eq sw_27 c hc (List.all_eq_true.mp cov_27 c hc)

def keys_28 : List (Nat × Nat) := [(301, 28)]
theorem cov_28 : sl_28.all (fun c => keys_28.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_28 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_28 301 TrajT1Hi.g_301 TrajT1Hi.c_301 keys_28 = true := by decide +kernel
theorem ok_28 : ∀ c ∈ sl_28, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 301 TrajT1Hi.g_301 TrajT1Hi.c_301 keys_28 TrajT1Hi.g_301_eq TrajT1Hi.c_301_eq sw_28 c hc (List.all_eq_true.mp cov_28 c hc)

def keys_29 : List (Nat × Nat) := [(308, 29)]
theorem cov_29 : sl_29.all (fun c => keys_29.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_29 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_29 308 TrajT1Hi.g_308 TrajT1Hi.c_308 keys_29 = true := by decide +kernel
theorem ok_29 : ∀ c ∈ sl_29, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 308 TrajT1Hi.g_308 TrajT1Hi.c_308 keys_29 TrajT1Hi.g_308_eq TrajT1Hi.c_308_eq sw_29 c hc (List.all_eq_true.mp cov_29 c hc)

def keys_30 : List (Nat × Nat) := [(315, 30)]
theorem cov_30 : sl_30.all (fun c => keys_30.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_30 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_30 315 TrajT1Hi.g_315 TrajT1Hi.c_315 keys_30 = true := by decide +kernel
theorem ok_30 : ∀ c ∈ sl_30, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 315 TrajT1Hi.g_315 TrajT1Hi.c_315 keys_30 TrajT1Hi.g_315_eq TrajT1Hi.c_315_eq sw_30 c hc (List.all_eq_true.mp cov_30 c hc)

def keys_31 : List (Nat × Nat) := [(322, 31)]
theorem cov_31 : sl_31.all (fun c => keys_31.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_31 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_31 322 TrajT1Hi.g_322 TrajT1Hi.c_322 keys_31 = true := by decide +kernel
theorem ok_31 : ∀ c ∈ sl_31, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 322 TrajT1Hi.g_322 TrajT1Hi.c_322 keys_31 TrajT1Hi.g_322_eq TrajT1Hi.c_322_eq sw_31 c hc (List.all_eq_true.mp cov_31 c hc)

def keys_32 : List (Nat × Nat) := [(329, 32)]
theorem cov_32 : sl_32.all (fun c => keys_32.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_32 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_32 329 TrajT1Hi.g_329 TrajT1Hi.c_329 keys_32 = true := by decide +kernel
theorem ok_32 : ∀ c ∈ sl_32, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 329 TrajT1Hi.g_329 TrajT1Hi.c_329 keys_32 TrajT1Hi.g_329_eq TrajT1Hi.c_329_eq sw_32 c hc (List.all_eq_true.mp cov_32 c hc)

def keys_33 : List (Nat × Nat) := [(337, 33)]
theorem cov_33 : sl_33.all (fun c => keys_33.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_33 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_33 337 TrajT1Hi.g_337 TrajT1Hi.c_337 keys_33 = true := by decide +kernel
theorem ok_33 : ∀ c ∈ sl_33, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 337 TrajT1Hi.g_337 TrajT1Hi.c_337 keys_33 TrajT1Hi.g_337_eq TrajT1Hi.c_337_eq sw_33 c hc (List.all_eq_true.mp cov_33 c hc)

def keys_34 : List (Nat × Nat) := [(344, 34)]
theorem cov_34 : sl_34.all (fun c => keys_34.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_34 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_34 344 TrajT1Hi.g_344 TrajT1Hi.c_344 keys_34 = true := by decide +kernel
theorem ok_34 : ∀ c ∈ sl_34, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 344 TrajT1Hi.g_344 TrajT1Hi.c_344 keys_34 TrajT1Hi.g_344_eq TrajT1Hi.c_344_eq sw_34 c hc (List.all_eq_true.mp cov_34 c hc)

def keys_35 : List (Nat × Nat) := [(348, 35)]
theorem cov_35 : sl_35.all (fun c => keys_35.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_35 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk18.dpTab 1 1962 WeightMode.linear sl_35 348 TrajT1Hi.g_348 TrajT1Hi.c_348 keys_35 = true := by decide +kernel
theorem ok_35 : ∀ c ∈ sl_35, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch18 348 TrajT1Hi.g_348 TrajT1Hi.c_348 keys_35 TrajT1Hi.g_348_eq TrajT1Hi.c_348_eq sw_35 c hc (List.all_eq_true.mp cov_35 c hc)

theorem rem_36_ok : ∀ c ∈ rem_36, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := by
  rw [rem_36_nil]; intro c hc; nomatch hc
theorem rem_35_ok : ∀ c ∈ rem_35, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_35 hc with
  | Or.inl h => ok_35 c h
  | Or.inr h => rem_36_ok c h
theorem rem_34_ok : ∀ c ∈ rem_34, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_34 hc with
  | Or.inl h => ok_34 c h
  | Or.inr h => rem_35_ok c h
theorem rem_33_ok : ∀ c ∈ rem_33, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_33 hc with
  | Or.inl h => ok_33 c h
  | Or.inr h => rem_34_ok c h
theorem rem_32_ok : ∀ c ∈ rem_32, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_32 hc with
  | Or.inl h => ok_32 c h
  | Or.inr h => rem_33_ok c h
theorem rem_31_ok : ∀ c ∈ rem_31, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_31 hc with
  | Or.inl h => ok_31 c h
  | Or.inr h => rem_32_ok c h
theorem rem_30_ok : ∀ c ∈ rem_30, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_30 hc with
  | Or.inl h => ok_30 c h
  | Or.inr h => rem_31_ok c h
theorem rem_29_ok : ∀ c ∈ rem_29, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_29 hc with
  | Or.inl h => ok_29 c h
  | Or.inr h => rem_30_ok c h
theorem rem_28_ok : ∀ c ∈ rem_28, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_28 hc with
  | Or.inl h => ok_28 c h
  | Or.inr h => rem_29_ok c h
theorem rem_27_ok : ∀ c ∈ rem_27, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_27 hc with
  | Or.inl h => ok_27 c h
  | Or.inr h => rem_28_ok c h
theorem rem_26_ok : ∀ c ∈ rem_26, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_26 hc with
  | Or.inl h => ok_26 c h
  | Or.inr h => rem_27_ok c h
theorem rem_25_ok : ∀ c ∈ rem_25, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_25 hc with
  | Or.inl h => ok_25 c h
  | Or.inr h => rem_26_ok c h
theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_24 hc with
  | Or.inl h => ok_24 c h
  | Or.inr h => rem_25_ok c h
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk18.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh18Internal

theorem ordCh18_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk18.certs, OrdCellCertOK sharedGridsExt chunk18.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch18 (OrdCh18Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
