import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh05Internal

def rem_0 : List FiniteCellCert := chunk05.certs
def sl_0 : List FiniteCellCert := rem_0.take 13
def rem_1 : List FiniteCellCert := rem_0.drop 13
def sl_1 : List FiniteCellCert := rem_1.take 21
def rem_2 : List FiniteCellCert := rem_1.drop 21
def sl_2 : List FiniteCellCert := rem_2.take 20
def rem_3 : List FiniteCellCert := rem_2.drop 20
def sl_3 : List FiniteCellCert := rem_3.take 7
def rem_4 : List FiniteCellCert := rem_3.drop 7
def sl_4 : List FiniteCellCert := rem_4.take 7
def rem_5 : List FiniteCellCert := rem_4.drop 7
def sl_5 : List FiniteCellCert := rem_5.take 5
def rem_6 : List FiniteCellCert := rem_5.drop 5
def sl_6 : List FiniteCellCert := rem_6.take 6
def rem_7 : List FiniteCellCert := rem_6.drop 6
def sl_7 : List FiniteCellCert := rem_7.take 28
def rem_8 : List FiniteCellCert := rem_7.drop 28
def sl_8 : List FiniteCellCert := rem_8.take 30
def rem_9 : List FiniteCellCert := rem_8.drop 30
def sl_9 : List FiniteCellCert := rem_9.take 6
def rem_10 : List FiniteCellCert := rem_9.drop 6
theorem rem_10_nil : rem_10 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(50, 25)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_0 50 TrajT8Q.g_50 TrajT8Q.c_50 TrajF8Q_47_0.f_50 TrajF8Q_47_P.f_50 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 50 TrajT8Q.g_50 TrajT8Q.c_50 TrajF8Q_47_0.f_50 TrajF8Q_47_P.f_50 keys_0 (by decide) TrajT8Q.g_50_eq TrajT8Q.c_50_eq TrajF8Q_47_0.f_50_eq TrajF8Q_47_P.f_50_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(51, 26)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_1 51 TrajT8Q.g_51 TrajT8Q.c_51 TrajF8Q_47_0.f_51 TrajF8Q_47_P.f_51 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 51 TrajT8Q.g_51 TrajT8Q.c_51 TrajF8Q_47_0.f_51 TrajF8Q_47_P.f_51 keys_1 (by decide) TrajT8Q.g_51_eq TrajT8Q.c_51_eq TrajF8Q_47_0.f_51_eq TrajF8Q_47_P.f_51_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(52, 27)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_2 52 TrajT8Q.g_52 TrajT8Q.c_52 TrajF8Q_47_0.f_52 TrajF8Q_47_P.f_52 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 52 TrajT8Q.g_52 TrajT8Q.c_52 TrajF8Q_47_0.f_52 TrajF8Q_47_P.f_52 keys_2 (by decide) TrajT8Q.g_52_eq TrajT8Q.c_52_eq TrajF8Q_47_0.f_52_eq TrajF8Q_47_P.f_52_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(53, 28)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_3 53 TrajT8Q.g_53 TrajT8Q.c_53 TrajF8Q_47_0.f_53 TrajF8Q_47_P.f_53 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 53 TrajT8Q.g_53 TrajT8Q.c_53 TrajF8Q_47_0.f_53 TrajF8Q_47_P.f_53 keys_3 (by decide) TrajT8Q.g_53_eq TrajT8Q.c_53_eq TrajF8Q_47_0.f_53_eq TrajF8Q_47_P.f_53_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(54, 29)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_4 54 TrajT8Q.g_54 TrajT8Q.c_54 TrajF8Q_47_0.f_54 TrajF8Q_47_P.f_54 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 54 TrajT8Q.g_54 TrajT8Q.c_54 TrajF8Q_47_0.f_54 TrajF8Q_47_P.f_54 keys_4 (by decide) TrajT8Q.g_54_eq TrajT8Q.c_54_eq TrajF8Q_47_0.f_54_eq TrajF8Q_47_P.f_54_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(55, 30)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_5 55 TrajT8Q.g_55 TrajT8Q.c_55 TrajF8Q_47_0.f_55 TrajF8Q_47_P.f_55 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 55 TrajT8Q.g_55 TrajT8Q.c_55 TrajF8Q_47_0.f_55 TrajF8Q_47_P.f_55 keys_5 (by decide) TrajT8Q.g_55_eq TrajT8Q.c_55_eq TrajF8Q_47_0.f_55_eq TrajF8Q_47_P.f_55_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(56, 31)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_6 56 TrajT8Q.g_56 TrajT8Q.c_56 TrajF8Q_47_0.f_56 TrajF8Q_47_P.f_56 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 56 TrajT8Q.g_56 TrajT8Q.c_56 TrajF8Q_47_0.f_56 TrajF8Q_47_P.f_56 keys_6 (by decide) TrajT8Q.g_56_eq TrajT8Q.c_56_eq TrajF8Q_47_0.f_56_eq TrajF8Q_47_P.f_56_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(57, 32)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_7 57 TrajT8Q.g_57 TrajT8Q.c_57 TrajF8Q_47_0.f_57 TrajF8Q_47_P.f_57 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 57 TrajT8Q.g_57 TrajT8Q.c_57 TrajF8Q_47_0.f_57 TrajF8Q_47_P.f_57 keys_7 (by decide) TrajT8Q.g_57_eq TrajT8Q.c_57_eq TrajF8Q_47_0.f_57_eq TrajF8Q_47_P.f_57_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(58, 33)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_8 58 TrajT8Q.g_58 TrajT8Q.c_58 TrajF8Q_47_0.f_58 TrajF8Q_47_P.f_58 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 58 TrajT8Q.g_58 TrajT8Q.c_58 TrajF8Q_47_0.f_58 TrajF8Q_47_P.f_58 keys_8 (by decide) TrajT8Q.g_58_eq TrajT8Q.c_58_eq TrajF8Q_47_0.f_58_eq TrajF8Q_47_P.f_58_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(58, 33)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk05.dpTab (fun _ => 0) 8 47 457 sl_9 58 TrajT8Q.g_58 TrajT8Q.c_58 TrajF8Q_47_0.f_58 TrajF8Q_47_P.f_58 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 58 TrajT8Q.g_58 TrajT8Q.c_58 TrajF8Q_47_0.f_58 TrajF8Q_47_P.f_58 keys_9 (by decide) TrajT8Q.g_58_eq TrajT8Q.c_58_eq TrajF8Q_47_0.f_58_eq TrajF8Q_47_P.f_58_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := by
  rw [rem_10_nil]; intro c hc; nomatch hc
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 6 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 30 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 28 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 6 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 7 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 7 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 20 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 21 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk05.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 13 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh05Internal

theorem ordCh05_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk05.certs, OrdCellCertOK sharedGridsExt chunk05.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch05 (OrdCh05Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
