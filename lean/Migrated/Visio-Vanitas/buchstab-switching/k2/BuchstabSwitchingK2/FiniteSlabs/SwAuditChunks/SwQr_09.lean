import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_09_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_09_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_09 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨67, 8⟩, ⟨30761, 1600⟩, ⟨123, 4⟩, ⟨2611, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, true, true⟩, 146)) qrTree_09_A qrTree_09_B

theorem qrTree_09_ok :
    qrTree_09.allAt (fun idx p => match chunk09.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_09_A_ok qrTree_09_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
