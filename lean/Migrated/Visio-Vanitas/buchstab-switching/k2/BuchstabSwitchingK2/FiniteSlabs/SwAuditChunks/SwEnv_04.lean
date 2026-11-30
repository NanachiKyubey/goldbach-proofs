import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_04_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_04 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨1001, 16⟩, ⟨87, 4⟩, ⟨909, 32⟩, ⟨1, 100⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨1001, 16⟩, ⟨87, 4⟩, ⟨909, 32⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨1001, 16⟩, ⟨4673, 160⟩, ⟨561, 16⟩, ⟨4, 5⟩, ⟨4, 5⟩), 9)) envTree_04_AAA envTree_04_AAB) (MapTree.node (some ((⟨1001, 16⟩, ⟨4673, 160⟩, ⟨561, 16⟩, ⟨4, 5⟩, ⟨4, 5⟩), 12)) envTree_04_ABA envTree_04_ABB)) (MapTree.node (some ((⟨1001, 16⟩, ⟨87, 4⟩, ⟨909, 32⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) (MapTree.node (some ((⟨1001, 16⟩, ⟨4673, 160⟩, ⟨561, 16⟩, ⟨4, 5⟩, ⟨4, 5⟩), 6)) envTree_04_BAA envTree_04_BAB) (MapTree.node (some ((⟨1001, 16⟩, ⟨87, 4⟩, ⟨39699, 1600⟩, ⟨1, 100⟩, ⟨4, 5⟩), 9)) envTree_04_BBA envTree_04_BBB)))

theorem envTree_04_ok :
    envTree_04.allAt (fun idx p => match chunk04.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_04_AAA_ok envTree_04_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_04_ABA_ok envTree_04_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_04_BAA_ok envTree_04_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_04_BBA_ok envTree_04_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
