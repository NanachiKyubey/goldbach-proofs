import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_13_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_13_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_13 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨53, 4⟩, ⟨778451, 25000⟩, ⟨93, 2⟩, ⟨63063, 1000⟩, ⟨0, 1⟩, ⟨1, 100⟩, false, false, false⟩, 0)) qrTree_13_A qrTree_13_B

theorem qrTree_13_ok :
    qrTree_13.allAt (fun idx p => match chunk13.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel) qrTree_13_A_ok qrTree_13_B_ok

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
