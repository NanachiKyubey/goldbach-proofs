import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_06_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_06_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_06 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨29, 4⟩, ⟨13333, 800⟩, ⟨213, 8⟩, ⟨1131, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) qrTree_06_A qrTree_06_B

theorem qrTree_06_ok :
    qrTree_06.allAt (fun idx p => match chunk06.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_06_A_ok qrTree_06_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
