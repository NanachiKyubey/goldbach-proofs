import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_14_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_14_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_14 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨129, 8⟩, ⟨15117, 400⟩, ⟨225, 4⟩, ⟨76313, 1000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_14_A qrTree_14_B

theorem qrTree_14_ok :
    qrTree_14.allAt (fun idx p => match chunk14.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_14_A_ok qrTree_14_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
