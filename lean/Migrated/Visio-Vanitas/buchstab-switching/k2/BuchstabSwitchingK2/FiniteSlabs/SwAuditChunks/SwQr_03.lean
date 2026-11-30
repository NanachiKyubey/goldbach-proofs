import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_03_AA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_03_AB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_03_BA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQr_03_BB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def qrTree_03 : MapTree (QrCertSpec × Nat) :=
  MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨167, 8⟩, ⟨1743, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218))
    (MapTree.node (some (⟨⟨593, 48⟩, ⟨47, 3⟩, ⟨167, 8⟩, ⟨4571, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qrTree_03_AA qrTree_03_AB)
    (MapTree.node (some (⟨⟨47, 3⟩, ⟨583, 32⟩, ⟨167, 8⟩, ⟨4253, 192⟩, ⟨245, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qrTree_03_BA qrTree_03_BB)

theorem qrTree_03_ok :
    qrTree_03.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 0 1 = true :=
  MapTree.allAt_node (by decide +kernel)
    (MapTree.allAt_node (by decide +kernel) qrTree_03_AA_ok qrTree_03_AB_ok)
    (MapTree.allAt_node (by decide +kernel) qrTree_03_BA_ok qrTree_03_BB_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
