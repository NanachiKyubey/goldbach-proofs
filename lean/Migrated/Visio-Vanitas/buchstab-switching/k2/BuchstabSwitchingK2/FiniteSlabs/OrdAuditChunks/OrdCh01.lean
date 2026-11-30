import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT16_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF16_47_P_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_G_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8Q_C_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_0_Ch0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajF8Q_47_P_Ch0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh01Internal

def rem_0 : List FiniteCellCert := chunk01.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 5
def rem_2 : List FiniteCellCert := rem_1.drop 5
def sl_2 : List FiniteCellCert := rem_2.take 6
def rem_3 : List FiniteCellCert := rem_2.drop 6
def sl_3 : List FiniteCellCert := rem_3.take 5
def rem_4 : List FiniteCellCert := rem_3.drop 5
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
def sl_11 : List FiniteCellCert := rem_11.take 2
def rem_12 : List FiniteCellCert := rem_11.drop 2
def sl_12 : List FiniteCellCert := rem_12.take 2
def rem_13 : List FiniteCellCert := rem_12.drop 2
def sl_13 : List FiniteCellCert := rem_13.take 5
def rem_14 : List FiniteCellCert := rem_13.drop 5
def sl_14 : List FiniteCellCert := rem_14.take 5
def rem_15 : List FiniteCellCert := rem_14.drop 5
def sl_15 : List FiniteCellCert := rem_15.take 5
def rem_16 : List FiniteCellCert := rem_15.drop 5
def sl_16 : List FiniteCellCert := rem_16.take 6
def rem_17 : List FiniteCellCert := rem_16.drop 6
def sl_17 : List FiniteCellCert := rem_17.take 5
def rem_18 : List FiniteCellCert := rem_17.drop 5
def sl_18 : List FiniteCellCert := rem_18.take 5
def rem_19 : List FiniteCellCert := rem_18.drop 5
def sl_19 : List FiniteCellCert := rem_19.take 30
def rem_20 : List FiniteCellCert := rem_19.drop 30
def sl_20 : List FiniteCellCert := rem_20.take 2
def rem_21 : List FiniteCellCert := rem_20.drop 2
theorem rem_21_nil : rem_21 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(65, 0)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_0 65 TrajT16.g_65 TrajT16.c_65 TrajF16_47_0.f_65 TrajF16_47_P.f_65 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 65 TrajT16.g_65 TrajT16.c_65 TrajF16_47_0.f_65 TrajF16_47_P.f_65 keys_0 (by decide) TrajT16.g_65_eq TrajT16.c_65_eq TrajF16_47_0.f_65_eq TrajF16_47_P.f_65_eq sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(66, 1)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_1 66 TrajT16.g_66 TrajT16.c_66 TrajF16_47_0.f_66 TrajF16_47_P.f_66 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 66 TrajT16.g_66 TrajT16.c_66 TrajF16_47_0.f_66 TrajF16_47_P.f_66 keys_1 (by decide) TrajT16.g_66_eq TrajT16.c_66_eq TrajF16_47_0.f_66_eq TrajF16_47_P.f_66_eq sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(67, 2)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_2 67 TrajT16.g_67 TrajT16.c_67 TrajF16_47_0.f_67 TrajF16_47_P.f_67 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 67 TrajT16.g_67 TrajT16.c_67 TrajF16_47_0.f_67 TrajF16_47_P.f_67 keys_2 (by decide) TrajT16.g_67_eq TrajT16.c_67_eq TrajF16_47_0.f_67_eq TrajF16_47_P.f_67_eq sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(68, 3)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_3 68 TrajT16.g_68 TrajT16.c_68 TrajF16_47_0.f_68 TrajF16_47_P.f_68 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 68 TrajT16.g_68 TrajT16.c_68 TrajF16_47_0.f_68 TrajF16_47_P.f_68 keys_3 (by decide) TrajT16.g_68_eq TrajT16.c_68_eq TrajF16_47_0.f_68_eq TrajF16_47_P.f_68_eq sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(69, 4)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_4 69 TrajT16.g_69 TrajT16.c_69 TrajF16_47_0.f_69 TrajF16_47_P.f_69 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 69 TrajT16.g_69 TrajT16.c_69 TrajF16_47_0.f_69 TrajF16_47_P.f_69 keys_4 (by decide) TrajT16.g_69_eq TrajT16.c_69_eq TrajF16_47_0.f_69_eq TrajF16_47_P.f_69_eq sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(70, 5)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_5 70 TrajT16.g_70 TrajT16.c_70 TrajF16_47_0.f_70 TrajF16_47_P.f_70 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 70 TrajT16.g_70 TrajT16.c_70 TrajF16_47_0.f_70 TrajF16_47_P.f_70 keys_5 (by decide) TrajT16.g_70_eq TrajT16.c_70_eq TrajF16_47_0.f_70_eq TrajF16_47_P.f_70_eq sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(71, 6)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_6 71 TrajT16.g_71 TrajT16.c_71 TrajF16_47_0.f_71 TrajF16_47_P.f_71 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 71 TrajT16.g_71 TrajT16.c_71 TrajF16_47_0.f_71 TrajF16_47_P.f_71 keys_6 (by decide) TrajT16.g_71_eq TrajT16.c_71_eq TrajF16_47_0.f_71_eq TrajF16_47_P.f_71_eq sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(72, 7)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_7 72 TrajT16.g_72 TrajT16.c_72 TrajF16_47_0.f_72 TrajF16_47_P.f_72 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 72 TrajT16.g_72 TrajT16.c_72 TrajF16_47_0.f_72 TrajF16_47_P.f_72 keys_7 (by decide) TrajT16.g_72_eq TrajT16.c_72_eq TrajF16_47_0.f_72_eq TrajF16_47_P.f_72_eq sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(73, 8)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_8 73 TrajT16.g_73 TrajT16.c_73 TrajF16_47_0.f_73 TrajF16_47_P.f_73 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 73 TrajT16.g_73 TrajT16.c_73 TrajF16_47_0.f_73 TrajF16_47_P.f_73 keys_8 (by decide) TrajT16.g_73_eq TrajT16.c_73_eq TrajF16_47_0.f_73_eq TrajF16_47_P.f_73_eq sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(74, 9)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_9 74 TrajT16.g_74 TrajT16.c_74 TrajF16_47_0.f_74 TrajF16_47_P.f_74 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 74 TrajT16.g_74 TrajT16.c_74 TrajF16_47_0.f_74 TrajF16_47_P.f_74 keys_9 (by decide) TrajT16.g_74_eq TrajT16.c_74_eq TrajF16_47_0.f_74_eq TrajF16_47_P.f_74_eq sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(75, 10)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_10 75 TrajT16.g_75 TrajT16.c_75 TrajF16_47_0.f_75 TrajF16_47_P.f_75 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 75 TrajT16.g_75 TrajT16.c_75 TrajF16_47_0.f_75 TrajF16_47_P.f_75 keys_10 (by decide) TrajT16.g_75_eq TrajT16.c_75_eq TrajF16_47_0.f_75_eq TrajF16_47_P.f_75_eq sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(76, 11)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 16 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid16 chunk01.dpTab sharedTreeMaxLogTab.get 16 47 461 sl_11 76 TrajT16.g_76 TrajT16.c_76 TrajF16_47_0.f_76 TrajF16_47_P.f_76 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 76 TrajT16.g_76 TrajT16.c_76 TrajF16_47_0.f_76 TrajF16_47_P.f_76 keys_11 (by decide) TrajT16.g_76_eq TrajT16.c_76_eq TrajF16_47_0.f_76_eq TrajF16_47_P.f_76_eq sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(37, 12)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_12 37 TrajT8Q.g_37 TrajT8Q.c_37 TrajF8Q_47_0.f_37 TrajF8Q_47_P.f_37 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 37 TrajT8Q.g_37 TrajT8Q.c_37 TrajF8Q_47_0.f_37 TrajF8Q_47_P.f_37 keys_12 (by decide) TrajT8Q.g_37_eq TrajT8Q.c_37_eq TrajF8Q_47_0.f_37_eq TrajF8Q_47_P.f_37_eq sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(38, 13)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_13 38 TrajT8Q.g_38 TrajT8Q.c_38 TrajF8Q_47_0.f_38 TrajF8Q_47_P.f_38 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 38 TrajT8Q.g_38 TrajT8Q.c_38 TrajF8Q_47_0.f_38 TrajF8Q_47_P.f_38 keys_13 (by decide) TrajT8Q.g_38_eq TrajT8Q.c_38_eq TrajF8Q_47_0.f_38_eq TrajF8Q_47_P.f_38_eq sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(39, 14)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_14 39 TrajT8Q.g_39 TrajT8Q.c_39 TrajF8Q_47_0.f_39 TrajF8Q_47_P.f_39 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 39 TrajT8Q.g_39 TrajT8Q.c_39 TrajF8Q_47_0.f_39 TrajF8Q_47_P.f_39 keys_14 (by decide) TrajT8Q.g_39_eq TrajT8Q.c_39_eq TrajF8Q_47_0.f_39_eq TrajF8Q_47_P.f_39_eq sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(40, 15)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_15 40 TrajT8Q.g_40 TrajT8Q.c_40 TrajF8Q_47_0.f_40 TrajF8Q_47_P.f_40 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 40 TrajT8Q.g_40 TrajT8Q.c_40 TrajF8Q_47_0.f_40 TrajF8Q_47_P.f_40 keys_15 (by decide) TrajT8Q.g_40_eq TrajT8Q.c_40_eq TrajF8Q_47_0.f_40_eq TrajF8Q_47_P.f_40_eq sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(41, 16)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_16 41 TrajT8Q.g_41 TrajT8Q.c_41 TrajF8Q_47_0.f_41 TrajF8Q_47_P.f_41 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 41 TrajT8Q.g_41 TrajT8Q.c_41 TrajF8Q_47_0.f_41 TrajF8Q_47_P.f_41 keys_16 (by decide) TrajT8Q.g_41_eq TrajT8Q.c_41_eq TrajF8Q_47_0.f_41_eq TrajF8Q_47_P.f_41_eq sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(42, 17)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_17 42 TrajT8Q.g_42 TrajT8Q.c_42 TrajF8Q_47_0.f_42 TrajF8Q_47_P.f_42 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 42 TrajT8Q.g_42 TrajT8Q.c_42 TrajF8Q_47_0.f_42 TrajF8Q_47_P.f_42 keys_17 (by decide) TrajT8Q.g_42_eq TrajT8Q.c_42_eq TrajF8Q_47_0.f_42_eq TrajF8Q_47_P.f_42_eq sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(43, 18)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_18 43 TrajT8Q.g_43 TrajT8Q.c_43 TrajF8Q_47_0.f_43 TrajF8Q_47_P.f_43 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 43 TrajT8Q.g_43 TrajT8Q.c_43 TrajF8Q_47_0.f_43 TrajF8Q_47_P.f_43 keys_18 (by decide) TrajT8Q.g_43_eq TrajT8Q.c_43_eq TrajF8Q_47_0.f_43_eq TrajF8Q_47_P.f_43_eq sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(44, 19)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_19 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_19 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(44, 19)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 8 47 WeightMode.quad k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkQuadFoldSweepCerts sharedGridsExt SharedDataInternal.sharedGrid8 chunk01.dpTab sharedTreeMaxLogTab.get 8 47 457 sl_20 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  checkQuadFoldSweepCerts_sound (by decide) 44 TrajT8Q.g_44 TrajT8Q.c_44 TrajF8Q_47_0.f_44 TrajF8Q_47_P.f_44 keys_20 (by decide) TrajT8Q.g_44_eq TrajT8Q.c_44_eq TrajF8Q_47_0.f_44_eq TrajF8Q_47_P.f_44_eq sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := by
  rw [rem_21_nil]; intro c hc; nomatch hc
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 30 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 6 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 3 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 3 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 3 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 2 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 3 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 6 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 5 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh01Internal

theorem ordCh01_valid : ∀ c ∈ chunk01.certs, OrdCellCertOK sharedGridsExt chunk01.dpTab sharedTreeMaxLogTab.get c :=
  OrdCh01Internal.rem_0_ok

end BuchstabSwitchingK2.FiniteSlabs
