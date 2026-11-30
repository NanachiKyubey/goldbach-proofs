import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh07Internal

def rem_0 : List FiniteCellCert := chunk07.certs
def sl_0 : List FiniteCellCert := rem_0.take 2
def rem_1 : List FiniteCellCert := rem_0.drop 2
def sl_1 : List FiniteCellCert := rem_1.take 30
def rem_2 : List FiniteCellCert := rem_1.drop 30
def sl_2 : List FiniteCellCert := rem_2.take 25
def rem_3 : List FiniteCellCert := rem_2.drop 25
def sl_3 : List FiniteCellCert := rem_3.take 22
def rem_4 : List FiniteCellCert := rem_3.drop 22
def sl_4 : List FiniteCellCert := rem_4.take 30
def rem_5 : List FiniteCellCert := rem_4.drop 30
def sl_5 : List FiniteCellCert := rem_5.take 7
def rem_6 : List FiniteCellCert := rem_5.drop 7
def sl_6 : List FiniteCellCert := rem_6.take 16
def rem_7 : List FiniteCellCert := rem_6.drop 16
theorem rem_7_nil : rem_7 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(60, 35)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_0 60 TrajT8Q.g_60 TrajT8Q.c_60 TrajF8Q_47_0.f_60 TrajF8Q_47_P.f_60 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 60 TrajT8Q.g_60 TrajT8Q.c_60 TrajF8Q_47_0.f_60 TrajF8Q_47_P.f_60 keys_0 (by decide) TrajT8Q.g_60_eq TrajT8Q.c_60_eq TrajF8Q_47_0.f_60_eq TrajF8Q_47_P.f_60_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(61, 36)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_1 61 TrajT8Q.g_61 TrajT8Q.c_61 TrajF8Q_47_0.f_61 TrajF8Q_47_P.f_61 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 61 TrajT8Q.g_61 TrajT8Q.c_61 TrajF8Q_47_0.f_61 TrajF8Q_47_P.f_61 keys_1 (by decide) TrajT8Q.g_61_eq TrajT8Q.c_61_eq TrajF8Q_47_0.f_61_eq TrajF8Q_47_P.f_61_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(61, 36)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_2 61 TrajT8Q.g_61 TrajT8Q.c_61 TrajF8Q_47_0.f_61 TrajF8Q_47_P.f_61 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 61 TrajT8Q.g_61 TrajT8Q.c_61 TrajF8Q_47_0.f_61 TrajF8Q_47_P.f_61 keys_2 (by decide) TrajT8Q.g_61_eq TrajT8Q.c_61_eq TrajF8Q_47_0.f_61_eq TrajF8Q_47_P.f_61_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(62, 37)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_3 62 TrajT8Q.g_62 TrajT8Q.c_62 TrajF8Q_47_0.f_62 TrajF8Q_47_P.f_62 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 62 TrajT8Q.g_62 TrajT8Q.c_62 TrajF8Q_47_0.f_62 TrajF8Q_47_P.f_62 keys_3 (by decide) TrajT8Q.g_62_eq TrajT8Q.c_62_eq TrajF8Q_47_0.f_62_eq TrajF8Q_47_P.f_62_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(63, 38)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_4 63 TrajT8Q.g_63 TrajT8Q.c_63 TrajF8Q_47_0.f_63 TrajF8Q_47_P.f_63 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 63 TrajT8Q.g_63 TrajT8Q.c_63 TrajF8Q_47_0.f_63 TrajF8Q_47_P.f_63 keys_4 (by decide) TrajT8Q.g_63_eq TrajT8Q.c_63_eq TrajF8Q_47_0.f_63_eq TrajF8Q_47_P.f_63_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(63, 38)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_5 63 TrajT8Q.g_63 TrajT8Q.c_63 TrajF8Q_47_0.f_63 TrajF8Q_47_P.f_63 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 63 TrajT8Q.g_63 TrajT8Q.c_63 TrajF8Q_47_0.f_63 TrajF8Q_47_P.f_63 keys_5 (by decide) TrajT8Q.g_63_eq TrajT8Q.c_63_eq TrajF8Q_47_0.f_63_eq TrajF8Q_47_P.f_63_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(64, 39)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk07.dpTab (fun _ => 0) 8 47 457 sl_6 64 TrajT8Q.g_64 TrajT8Q.c_64 TrajF8Q_47_0.f_64 TrajF8Q_47_P.f_64 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 64 TrajT8Q.g_64 TrajT8Q.c_64 TrajF8Q_47_0.f_64 TrajF8Q_47_P.f_64 keys_6 (by decide) TrajT8Q.g_64_eq TrajT8Q.c_64_eq TrajF8Q_47_0.f_64_eq TrajF8Q_47_P.f_64_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := by
  rw [rem_7_nil]; intro c hc; nomatch hc
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 16 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 7 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 30 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 22 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 25 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 30 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk07.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh07Internal

theorem ordCh07_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk07.certs, OrdCellCertOK sharedGridsExt chunk07.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch07 (OrdCh07Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
