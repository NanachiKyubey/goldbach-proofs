import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_12_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_12_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_12 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨91, 8⟩, ⟨335413, 12500⟩, ⟨165, 4⟩, ⟨55563, 1000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_12_A qrTree_12_B

theorem qrTree_12_ok :
    qrTree_12.allAt (fun idx p => match chunk12.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_12_A_ok qrTree_12_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
