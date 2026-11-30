import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_08_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_08_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_08 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨8, 1⟩, ⟨58513, 3200⟩, ⟨59, 2⟩, ⟨4995, 128⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, true, true⟩, 146)) qrTree_08_A qrTree_08_B

theorem qrTree_08_ok :
    qrTree_08.allAt (fun idx p => match chunk08.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_08_A_ok qrTree_08_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
