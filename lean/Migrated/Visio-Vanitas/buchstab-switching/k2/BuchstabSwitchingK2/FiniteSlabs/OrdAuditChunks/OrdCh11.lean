import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_19_P_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh11Internal

def rem_0 : List FiniteCellCert := chunk11.certs
def sl_0 : List FiniteCellCert := rem_0.take 3
def rem_1 : List FiniteCellCert := rem_0.drop 3
def sl_1 : List FiniteCellCert := rem_1.take 7
def rem_2 : List FiniteCellCert := rem_1.drop 7
def sl_2 : List FiniteCellCert := rem_2.take 7
def rem_3 : List FiniteCellCert := rem_2.drop 7
def sl_3 : List FiniteCellCert := rem_3.take 19
def rem_4 : List FiniteCellCert := rem_3.drop 19
def sl_4 : List FiniteCellCert := rem_4.take 11
def rem_5 : List FiniteCellCert := rem_4.drop 11
def sl_5 : List FiniteCellCert := rem_5.take 10
def rem_6 : List FiniteCellCert := rem_5.drop 10
def sl_6 : List FiniteCellCert := rem_6.take 11
def rem_7 : List FiniteCellCert := rem_6.drop 11
def sl_7 : List FiniteCellCert := rem_7.take 6
def rem_8 : List FiniteCellCert := rem_7.drop 6
def sl_8 : List FiniteCellCert := rem_8.take 5
def rem_9 : List FiniteCellCert := rem_8.drop 5
def sl_9 : List FiniteCellCert := rem_9.take 8
def rem_10 : List FiniteCellCert := rem_9.drop 8
def sl_10 : List FiniteCellCert := rem_10.take 8
def rem_11 : List FiniteCellCert := rem_10.drop 8
def sl_11 : List FiniteCellCert := rem_11.take 3
def rem_12 : List FiniteCellCert := rem_11.drop 3
def sl_12 : List FiniteCellCert := rem_12.take 4
def rem_13 : List FiniteCellCert := rem_12.drop 4
def sl_13 : List FiniteCellCert := rem_13.take 4
def rem_14 : List FiniteCellCert := rem_13.drop 4
def sl_14 : List FiniteCellCert := rem_14.take 2
def rem_15 : List FiniteCellCert := rem_14.drop 2
theorem rem_15_nil : rem_15 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(78, 54)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab (fun _ => 0) 8 19 457 sl_0 78 TrajT8Q.g_78 TrajT8Q.c_78 TrajF8Q_19_0.f_78 TrajF8Q_19_P.f_78 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 78 TrajT8Q.g_78 TrajT8Q.c_78 TrajF8Q_19_0.f_78 TrajF8Q_19_P.f_78 keys_0 (by decide) TrajT8Q.g_78_eq TrajT8Q.c_78_eq TrajF8Q_19_0.f_78_eq TrajF8Q_19_P.f_78_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(79, 55)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 19 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab (fun _ => 0) 8 19 457 sl_1 79 TrajT8Q.g_79 TrajT8Q.c_79 TrajF8Q_19_0.f_79 TrajF8Q_19_P.f_79 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 79 TrajT8Q.g_79 TrajT8Q.c_79 TrajF8Q_19_0.f_79 TrajF8Q_19_P.f_79 keys_1 (by decide) TrajT8Q.g_79_eq TrajT8Q.c_79_eq TrajF8Q_19_0.f_79_eq TrajF8Q_19_P.f_79_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(79, 56)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_2 79 TrajT8LF.g_79 TrajT8LF.c_79 TrajF8LF_19_0.f_79 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 79 TrajT8LF.g_79 TrajT8LF.c_79 TrajF8LF_19_0.f_79 keys_2 (by decide) TrajT8LF.g_79_eq TrajT8LF.c_79_eq TrajF8LF_19_0.f_79_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(80, 57)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_3 80 TrajT8LF.g_80 TrajT8LF.c_80 TrajF8LF_19_0.f_80 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 80 TrajT8LF.g_80 TrajT8LF.c_80 TrajF8LF_19_0.f_80 keys_3 (by decide) TrajT8LF.g_80_eq TrajT8LF.c_80_eq TrajF8LF_19_0.f_80_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(81, 58)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_4 81 TrajT8LF.g_81 TrajT8LF.c_81 TrajF8LF_19_0.f_81 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 81 TrajT8LF.g_81 TrajT8LF.c_81 TrajF8LF_19_0.f_81 keys_4 (by decide) TrajT8LF.g_81_eq TrajT8LF.c_81_eq TrajF8LF_19_0.f_81_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(82, 59)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_5 82 TrajT8LF.g_82 TrajT8LF.c_82 TrajF8LF_19_0.f_82 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 82 TrajT8LF.g_82 TrajT8LF.c_82 TrajF8LF_19_0.f_82 keys_5 (by decide) TrajT8LF.g_82_eq TrajT8LF.c_82_eq TrajF8LF_19_0.f_82_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(83, 60)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_6 83 TrajT8LF.g_83 TrajT8LF.c_83 TrajF8LF_19_0.f_83 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 83 TrajT8LF.g_83 TrajT8LF.c_83 TrajF8LF_19_0.f_83 keys_6 (by decide) TrajT8LF.g_83_eq TrajT8LF.c_83_eq TrajF8LF_19_0.f_83_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(84, 61)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_7 84 TrajT8LF.g_84 TrajT8LF.c_84 TrajF8LF_19_0.f_84 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 84 TrajT8LF.g_84 TrajT8LF.c_84 TrajF8LF_19_0.f_84 keys_7 (by decide) TrajT8LF.g_84_eq TrajT8LF.c_84_eq TrajF8LF_19_0.f_84_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(85, 62)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_8 85 TrajT8LF.g_85 TrajT8LF.c_85 TrajF8LF_19_0.f_85 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 85 TrajT8LF.g_85 TrajT8LF.c_85 TrajF8LF_19_0.f_85 keys_8 (by decide) TrajT8LF.g_85_eq TrajT8LF.c_85_eq TrajF8LF_19_0.f_85_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(86, 63)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_9 86 TrajT8LF.g_86 TrajT8LF.c_86 TrajF8LF_19_0.f_86 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 86 TrajT8LF.g_86 TrajT8LF.c_86 TrajF8LF_19_0.f_86 keys_9 (by decide) TrajT8LF.g_86_eq TrajT8LF.c_86_eq TrajF8LF_19_0.f_86_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(87, 64)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_10 87 TrajT8LF.g_87 TrajT8LF.c_87 TrajF8LF_19_0.f_87 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 87 TrajT8LF.g_87 TrajT8LF.c_87 TrajF8LF_19_0.f_87 keys_10 (by decide) TrajT8LF.g_87_eq TrajT8LF.c_87_eq TrajF8LF_19_0.f_87_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(88, 65)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_11 88 TrajT8LF.g_88 TrajT8LF.c_88 TrajF8LF_19_0.f_88 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 88 TrajT8LF.g_88 TrajT8LF.c_88 TrajF8LF_19_0.f_88 keys_11 (by decide) TrajT8LF.g_88_eq TrajT8LF.c_88_eq TrajF8LF_19_0.f_88_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(89, 66)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_12 89 TrajT8LF.g_89 TrajT8LF.c_89 TrajF8LF_19_0.f_89 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 89 TrajT8LF.g_89 TrajT8LF.c_89 TrajF8LF_19_0.f_89 keys_12 (by decide) TrajT8LF.g_89_eq TrajT8LF.c_89_eq TrajF8LF_19_0.f_89_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(90, 67)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_13 90 TrajT8LF.g_90 TrajT8LF.c_90 TrajF8LF_19_0.f_90 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 90 TrajT8LF.g_90 TrajT8LF.c_90 TrajF8LF_19_0.f_90 keys_13 (by decide) TrajT8LF.g_90_eq TrajT8LF.c_90_eq TrajF8LF_19_0.f_90_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(91, 68)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk11.dpTab 8 19 561 sl_14 91 TrajT8LF.g_91 TrajT8LF.c_91 TrajF8LF_19_0.f_91 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch11 91 TrajT8LF.g_91 TrajT8LF.c_91 TrajF8LF_19_0.f_91 keys_14 (by decide) TrajT8LF.g_91_eq TrajT8LF.c_91_eq TrajF8LF_19_0.f_91_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := by
  rw [rem_15_nil]; intro c hc; nomatch hc
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 4 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 4 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 8 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 8 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 5 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 6 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 11 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 10 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 11 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 19 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 7 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 7 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk11.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh11Internal

theorem ordCh11_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk11.certs, OrdCellCertOK sharedGridsExt chunk11.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch11 (OrdCh11Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
