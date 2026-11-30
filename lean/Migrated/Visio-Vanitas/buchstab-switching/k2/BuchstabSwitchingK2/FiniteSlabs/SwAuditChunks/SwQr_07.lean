import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_07_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_07_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_07 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨15, 2⟩, ⟨55293, 3200⟩, ⟨111, 4⟩, ⟨4711, 128⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, true, true⟩, 146)) qrTree_07_A qrTree_07_B

theorem qrTree_07_ok :
    qrTree_07.allAt (fun idx p => match chunk07.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_07_A_ok qrTree_07_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
