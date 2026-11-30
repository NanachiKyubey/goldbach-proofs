import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_09_AA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_09_AB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_09_BA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_09_BB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_09 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨2879, 32⟩, ⟨123, 4⟩, ⟨2611, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) (MapTree.node (some ((⟨2879, 32⟩, ⟨123, 4⟩, ⟨2611, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_09_AA envTree_09_AB) (MapTree.node (some ((⟨2879, 32⟩, ⟨2611, 64⟩, ⟨1627, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_09_BA envTree_09_BB))

theorem envTree_09_ok :
    envTree_09.allAt (fun idx p => match chunk09.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_09_AA_ok envTree_09_AB_ok) (MapTree.allAt_node (by decide +kernel) envTree_09_BA_ok envTree_09_BB_ok))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
