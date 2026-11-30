import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_02_AA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_02_AB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_02_BA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_02_BB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_02 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨215, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218))
    (MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨91, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qrTree_02_AA qrTree_02_AB)
    (MapTree.node (some (⟨⟨33, 2⟩, ⟨18, 1⟩, ⟨165, 8⟩, ⟨171, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qrTree_02_BA qrTree_02_BB)

theorem qrTree_02_ok :
    qrTree_02.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel)
    (MapTree.allAt_node (by decide +kernel) qrTree_02_AA_ok qrTree_02_AB_ok)
    (MapTree.allAt_node (by decide +kernel) qrTree_02_BA_ok qrTree_02_BB_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
