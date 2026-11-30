import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8LF_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8LF_19_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_G_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh12Internal

def rem_0 : List FiniteCellCert := chunk12.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 3
def rem_2 : List FiniteCellCert := rem_1.drop 3
def sl_2 : List FiniteCellCert := rem_2.take 2
def rem_3 : List FiniteCellCert := rem_2.drop 2
def sl_3 : List FiniteCellCert := rem_3.take 3
def rem_4 : List FiniteCellCert := rem_3.drop 3
def sl_4 : List FiniteCellCert := rem_4.take 3
def rem_5 : List FiniteCellCert := rem_4.drop 3
def sl_5 : List FiniteCellCert := rem_5.take 2
def rem_6 : List FiniteCellCert := rem_5.drop 2
def sl_6 : List FiniteCellCert := rem_6.take 3
def rem_7 : List FiniteCellCert := rem_6.drop 3
def sl_7 : List FiniteCellCert := rem_7.take 18
def rem_8 : List FiniteCellCert := rem_7.drop 18
def sl_8 : List FiniteCellCert := rem_8.take 10
def rem_9 : List FiniteCellCert := rem_8.drop 10
def sl_9 : List FiniteCellCert := rem_9.take 9
def rem_10 : List FiniteCellCert := rem_9.drop 9
def sl_10 : List FiniteCellCert := rem_10.take 11
def rem_11 : List FiniteCellCert := rem_10.drop 11
def sl_11 : List FiniteCellCert := rem_11.take 10
def rem_12 : List FiniteCellCert := rem_11.drop 10
def sl_12 : List FiniteCellCert := rem_12.take 11
def rem_13 : List FiniteCellCert := rem_12.drop 11
def sl_13 : List FiniteCellCert := rem_13.take 9
def rem_14 : List FiniteCellCert := rem_13.drop 9
theorem rem_14_nil : rem_14 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(91, 68)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_0 91 TrajT8LF.g_91 TrajT8LF.c_91 TrajF8LF_19_0.f_91 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 91 TrajT8LF.g_91 TrajT8LF.c_91 TrajF8LF_19_0.f_91 keys_0 (by decide) TrajT8LF.g_91_eq TrajT8LF.c_91_eq TrajF8LF_19_0.f_91_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(92, 69)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_1 92 TrajT8LF.g_92 TrajT8LF.c_92 TrajF8LF_19_0.f_92 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 92 TrajT8LF.g_92 TrajT8LF.c_92 TrajF8LF_19_0.f_92 keys_1 (by decide) TrajT8LF.g_92_eq TrajT8LF.c_92_eq TrajF8LF_19_0.f_92_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(93, 70)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_2 93 TrajT8LF.g_93 TrajT8LF.c_93 TrajF8LF_19_0.f_93 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 93 TrajT8LF.g_93 TrajT8LF.c_93 TrajF8LF_19_0.f_93 keys_2 (by decide) TrajT8LF.g_93_eq TrajT8LF.c_93_eq TrajF8LF_19_0.f_93_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(94, 71)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_3 94 TrajT8LF.g_94 TrajT8LF.c_94 TrajF8LF_19_0.f_94 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 94 TrajT8LF.g_94 TrajT8LF.c_94 TrajF8LF_19_0.f_94 keys_3 (by decide) TrajT8LF.g_94_eq TrajT8LF.c_94_eq TrajF8LF_19_0.f_94_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(95, 72)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_4 95 TrajT8LF.g_95 TrajT8LF.c_95 TrajF8LF_19_0.f_95 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 95 TrajT8LF.g_95 TrajT8LF.c_95 TrajF8LF_19_0.f_95 keys_4 (by decide) TrajT8LF.g_95_eq TrajT8LF.c_95_eq TrajF8LF_19_0.f_95_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(96, 73)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_5 96 TrajT8LF.g_96 TrajT8LF.c_96 TrajF8LF_19_0.f_96 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 96 TrajT8LF.g_96 TrajT8LF.c_96 TrajF8LF_19_0.f_96 keys_5 (by decide) TrajT8LF.g_96_eq TrajT8LF.c_96_eq TrajF8LF_19_0.f_96_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(97, 74)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 8 19 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkLinFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 19 561 sl_6 97 TrajT8LF.g_97 TrajT8LF.c_97 TrajF8LF_19_0.f_97 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkLinFoldSweepCerts_sound (by decide) noPruned_ch12 97 TrajT8LF.g_97 TrajT8LF.c_97 TrajF8LF_19_0.f_97 keys_6 (by decide) TrajT8LF.g_97_eq TrajT8LF.c_97_eq TrajF8LF_19_0.f_97_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(98, 75)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_7 98 TrajT8L.g_98 TrajT8L.c_98 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 98 TrajT8L.g_98 TrajT8L.c_98 keys_7 TrajT8L.g_98_eq TrajT8L.c_98_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(99, 76)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_8 99 TrajT8L.g_99 TrajT8L.c_99 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 99 TrajT8L.g_99 TrajT8L.c_99 keys_8 TrajT8L.g_99_eq TrajT8L.c_99_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(102, 77)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_9 102 TrajT8L.g_102 TrajT8L.c_102 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 102 TrajT8L.g_102 TrajT8L.c_102 keys_9 TrajT8L.g_102_eq TrajT8L.c_102_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(103, 78)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_10 103 TrajT8L.g_103 TrajT8L.c_103 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 103 TrajT8L.g_103 TrajT8L.c_103 keys_10 TrajT8L.g_103_eq TrajT8L.c_103_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(104, 79)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_11 104 TrajT8L.g_104 TrajT8L.c_104 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 104 TrajT8L.g_104 TrajT8L.c_104 keys_11 TrajT8L.g_104_eq TrajT8L.c_104_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(105, 80)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_12 105 TrajT8L.g_105 TrajT8L.c_105 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 105 TrajT8L.g_105 TrajT8L.c_105 keys_12 TrajT8L.g_105_eq TrajT8L.c_105_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(106, 81)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk12.dpTab 8 982 WeightMode.linear sl_13 106 TrajT8L.g_106 TrajT8L.c_106 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) noPruned_ch12 106 TrajT8L.g_106 TrajT8L.c_106 keys_13 TrajT8L.g_106_eq TrajT8L.c_106_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := by
  rw [rem_14_nil]; intro c hc; nomatch hc
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 9 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 11 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 10 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 11 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 9 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 10 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 18 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 3 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk12.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh12Internal

theorem ordCh12_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk12.certs, OrdCellCertOK sharedGridsExt chunk12.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch12 (OrdCh12Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
