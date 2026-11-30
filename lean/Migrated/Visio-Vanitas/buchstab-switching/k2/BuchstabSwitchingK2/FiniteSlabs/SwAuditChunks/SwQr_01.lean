import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_01_AA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_01_AB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_01_BA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_01_BB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_01 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨65, 16⟩, ⟨53, 8⟩, ⟨243, 16⟩, ⟨623, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217))
    (MapTree.node (some (⟨⟨53, 8⟩, ⟨561, 64⟩, ⟨243, 16⟩, ⟨291, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qrTree_01_AA qrTree_01_AB)
    (MapTree.node (some (⟨⟨561, 64⟩, ⟨681, 64⟩, ⟨243, 16⟩, ⟨2191, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qrTree_01_BA qrTree_01_BB)

theorem qrTree_01_ok :
    qrTree_01.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel)
    (MapTree.allAt_node (by decide +kernel) qrTree_01_AA_ok qrTree_01_AB_ok)
    (MapTree.allAt_node (by decide +kernel) qrTree_01_BA_ok qrTree_01_BB_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
