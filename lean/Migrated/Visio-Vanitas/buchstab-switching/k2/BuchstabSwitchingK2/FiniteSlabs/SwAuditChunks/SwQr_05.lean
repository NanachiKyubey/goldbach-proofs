import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_05_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_05_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_05 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨25, 4⟩, ⟨1121, 80⟩, ⟨93, 4⟩, ⟨487, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) qrTree_05_A qrTree_05_B

theorem qrTree_05_ok :
    qrTree_05.allAt (fun idx p => match chunk05.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_05_A_ok qrTree_05_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
