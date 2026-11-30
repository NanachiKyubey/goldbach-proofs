import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh10Internal

def rem_0 : List FiniteCellCert := chunk10.certs
def sl_0 : List FiniteCellCert := rem_0.take 4
def rem_1 : List FiniteCellCert := rem_0.drop 4
def sl_1 : List FiniteCellCert := rem_1.take 11
def rem_2 : List FiniteCellCert := rem_1.drop 11
def sl_2 : List FiniteCellCert := rem_2.take 15
def rem_3 : List FiniteCellCert := rem_2.drop 15
def sl_3 : List FiniteCellCert := rem_3.take 21
def rem_4 : List FiniteCellCert := rem_3.drop 21
def sl_4 : List FiniteCellCert := rem_4.take 22
def rem_5 : List FiniteCellCert := rem_4.drop 22
def sl_5 : List FiniteCellCert := rem_5.take 21
def rem_6 : List FiniteCellCert := rem_5.drop 21
def sl_6 : List FiniteCellCert := rem_6.take 15
def rem_7 : List FiniteCellCert := rem_6.drop 15
def sl_7 : List FiniteCellCert := rem_7.take 8
def rem_8 : List FiniteCellCert := rem_7.drop 8
theorem rem_8_nil : rem_8 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(71, 47)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_0 71 TrajT8Q.g_71 TrajT8Q.c_71 TrajF8Q_19_0.f_71 TrajF8Q_19_P.f_71 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 71 TrajT8Q.g_71 TrajT8Q.c_71 TrajF8Q_19_0.f_71 TrajF8Q_19_P.f_71 keys_0 (by decide) TrajT8Q.g_71_eq TrajT8Q.c_71_eq TrajF8Q_19_0.f_71_eq TrajF8Q_19_P.f_71_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(72, 48)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_1 72 TrajT8Q.g_72 TrajT8Q.c_72 TrajF8Q_19_0.f_72 TrajF8Q_19_P.f_72 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 72 TrajT8Q.g_72 TrajT8Q.c_72 TrajF8Q_19_0.f_72 TrajF8Q_19_P.f_72 keys_1 (by decide) TrajT8Q.g_72_eq TrajT8Q.c_72_eq TrajF8Q_19_0.f_72_eq TrajF8Q_19_P.f_72_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(73, 49)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_2 73 TrajT8Q.g_73 TrajT8Q.c_73 TrajF8Q_19_0.f_73 TrajF8Q_19_P.f_73 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 73 TrajT8Q.g_73 TrajT8Q.c_73 TrajF8Q_19_0.f_73 TrajF8Q_19_P.f_73 keys_2 (by decide) TrajT8Q.g_73_eq TrajT8Q.c_73_eq TrajF8Q_19_0.f_73_eq TrajF8Q_19_P.f_73_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(74, 50)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_3 74 TrajT8Q.g_74 TrajT8Q.c_74 TrajF8Q_19_0.f_74 TrajF8Q_19_P.f_74 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 74 TrajT8Q.g_74 TrajT8Q.c_74 TrajF8Q_19_0.f_74 TrajF8Q_19_P.f_74 keys_3 (by decide) TrajT8Q.g_74_eq TrajT8Q.c_74_eq TrajF8Q_19_0.f_74_eq TrajF8Q_19_P.f_74_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(75, 51)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_4 75 TrajT8Q.g_75 TrajT8Q.c_75 TrajF8Q_19_0.f_75 TrajF8Q_19_P.f_75 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 75 TrajT8Q.g_75 TrajT8Q.c_75 TrajF8Q_19_0.f_75 TrajF8Q_19_P.f_75 keys_4 (by decide) TrajT8Q.g_75_eq TrajT8Q.c_75_eq TrajF8Q_19_0.f_75_eq TrajF8Q_19_P.f_75_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(76, 52)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_5 76 TrajT8Q.g_76 TrajT8Q.c_76 TrajF8Q_19_0.f_76 TrajF8Q_19_P.f_76 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 76 TrajT8Q.g_76 TrajT8Q.c_76 TrajF8Q_19_0.f_76 TrajF8Q_19_P.f_76 keys_5 (by decide) TrajT8Q.g_76_eq TrajT8Q.c_76_eq TrajF8Q_19_0.f_76_eq TrajF8Q_19_P.f_76_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(77, 53)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_6 77 TrajT8Q.g_77 TrajT8Q.c_77 TrajF8Q_19_0.f_77 TrajF8Q_19_P.f_77 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 77 TrajT8Q.g_77 TrajT8Q.c_77 TrajF8Q_19_0.f_77 TrajF8Q_19_P.f_77 keys_6 (by decide) TrajT8Q.g_77_eq TrajT8Q.c_77_eq TrajF8Q_19_0.f_77_eq TrajF8Q_19_P.f_77_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(78, 54)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk10.dpTab (fun _ => 0) 8 19 457 sl_7 78 TrajT8Q.g_78 TrajT8Q.c_78 TrajF8Q_19_0.f_78 TrajF8Q_19_P.f_78 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 78 TrajT8Q.g_78 TrajT8Q.c_78 TrajF8Q_19_0.f_78 TrajF8Q_19_P.f_78 keys_7 (by decide) TrajT8Q.g_78_eq TrajT8Q.c_78_eq TrajF8Q_19_0.f_78_eq TrajF8Q_19_P.f_78_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := by
  rw [rem_8_nil]; intro c hc; nomatch hc
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 8 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 15 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 21 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 22 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 21 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 15 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 11 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk10.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 4 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh10Internal

theorem ordCh10_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk10.certs, OrdCellCertOK sharedGridsExt chunk10.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch10 (OrdCh10Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
