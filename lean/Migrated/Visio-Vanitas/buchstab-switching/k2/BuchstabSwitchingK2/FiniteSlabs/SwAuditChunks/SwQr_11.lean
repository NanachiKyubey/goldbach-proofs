import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_11_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_11_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_11 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨39, 4⟩, ⟨9111, 400⟩, ⟨71, 2⟩, ⟨761, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qrTree_11_A qrTree_11_B

theorem qrTree_11_ok :
    qrTree_11.allAt (fun idx p => match chunk11.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_11_A_ok qrTree_11_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
