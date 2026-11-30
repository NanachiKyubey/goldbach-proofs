import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_16_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_16_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_16 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨109, 4⟩, ⟨12659, 200⟩, ⟨94, 1⟩, ⟨260251, 2000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_16_A qrTree_16_B

theorem qrTree_16_ok :
    qrTree_16.allAt (fun idx p => match chunk16.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_16_A_ok qrTree_16_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
