import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh02Internal

def rem_0 : List FiniteCellCert := chunk02.certs
def sl_0 : List FiniteCellCert := rem_0.take 30
def rem_1 : List FiniteCellCert := rem_0.drop 30
def sl_1 : List FiniteCellCert := rem_1.take 30
def rem_2 : List FiniteCellCert := rem_1.drop 30
def sl_2 : List FiniteCellCert := rem_2.take 30
def rem_3 : List FiniteCellCert := rem_2.drop 30
def sl_3 : List FiniteCellCert := rem_3.take 28
def rem_4 : List FiniteCellCert := rem_3.drop 28
theorem rem_4_nil : rem_4 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(44, 19)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk02.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_0 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_0 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(44, 19)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk02.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_1 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_1 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(44, 19)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk02.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_2 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_2 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(44, 19)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk02.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_3 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_3 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := by
  rw [rem_4_nil]; intro c hc; nomatch hc
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 28 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 30 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 30 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 30 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh02Internal

theorem ordCh02_valid : ∀ c ∈ chunk02.certs, OrdCellCertOK sharedGridsExt chunk02.dpTab sharedTreeMaxLogTab.get c :=
  OrdCh02Internal.rem_0_ok

end BuchstabSwitchingK2.FiniteSlabs
