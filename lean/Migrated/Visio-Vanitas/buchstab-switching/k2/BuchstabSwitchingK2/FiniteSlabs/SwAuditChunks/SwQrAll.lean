import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_09
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_10
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_12
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_13
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_14
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_15
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_16
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_17
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTreeOfChunk : Nat → MapTree (QrCertSpec × Nat)
  | 1 => qrTree_01 | 2 => qrTree_02 | 3 => qrTree_03 | 4 => qrTree_04
  | 5 => qrTree_05 | 6 => qrTree_06 | 7 => qrTree_07 | 8 => qrTree_08
  | 9 => qrTree_09 | 10 => qrTree_10 | 11 => qrTree_11 | 12 => qrTree_12
  | 13 => qrTree_13 | 14 => qrTree_14 | 15 => qrTree_15 | 16 => qrTree_16
  | 17 => qrTree_17 | 18 => qrTree_18 | _ => MapTree.empty

def chunkQrTabOf : Nat → QrTab
  | 1 => chunk01.qrTab | 2 => chunk02.qrTab | 3 => chunk03.qrTab | 4 => chunk04.qrTab
  | 5 => chunk05.qrTab | 6 => chunk06.qrTab | 7 => chunk07.qrTab | 8 => chunk08.qrTab
  | 9 => chunk09.qrTab | 10 => chunk10.qrTab | 11 => chunk11.qrTab | 12 => chunk12.qrTab
  | 13 => chunk13.qrTab | 14 => chunk14.qrTab | 15 => chunk15.qrTab | 16 => chunk16.qrTab
  | 17 => chunk17.qrTab | 18 => chunk18.qrTab | _ => chunk01.qrTab

theorem qrTreeOfChunk_ok (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    (qrTreeOfChunk k).allAt (fun idx p =>
      match (chunkQrTabOf k).get idx with
      | some qr => checkQrEntryFast p.1 p.2 qr
      | none => false) 0 1 = true := by
  match k with
  | 1 => exact qrTree_01_ok | 2 => exact qrTree_02_ok | 3 => exact qrTree_03_ok
  | 4 => exact qrTree_04_ok | 5 => exact qrTree_05_ok | 6 => exact qrTree_06_ok
  | 7 => exact qrTree_07_ok | 8 => exact qrTree_08_ok | 9 => exact qrTree_09_ok
  | 10 => exact qrTree_10_ok | 11 => exact qrTree_11_ok | 12 => exact qrTree_12_ok
  | 13 => exact qrTree_13_ok | 14 => exact qrTree_14_ok | 15 => exact qrTree_15_ok
  | 16 => exact qrTree_16_ok | 17 => exact qrTree_17_ok | 18 => exact qrTree_18_ok
  | 0 => contradiction
  | _ + 19 => exfalso; lia

theorem qrTreeOfChunk_get_ok {k idx : Nat} {sp : QrCertSpec} {mp : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 18)
    (hget : (qrTreeOfChunk k).get idx = some (sp, mp)) :
    ∃ qr, (chunkQrTabOf k).get idx = some qr ∧ checkQrEntryFast sp mp qr = true := by
  have h := MapTree.get_of_allAt_root (qrTreeOfChunk_ok k hk1 hk2) hget
  cases hq : (chunkQrTabOf k).get idx with
  | none => simp [hq] at h
  | some qr => simp [hq] at h; exact ⟨qr, rfl, h⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
