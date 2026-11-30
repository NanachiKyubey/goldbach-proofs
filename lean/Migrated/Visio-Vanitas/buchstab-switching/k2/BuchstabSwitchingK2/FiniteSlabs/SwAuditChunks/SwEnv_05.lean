import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_05_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_05 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨537, 8⟩, ⟨93, 4⟩, ⟨487, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) (MapTree.node (some ((⟨537, 8⟩, ⟨93, 4⟩, ⟨487, 16⟩, ⟨3, 100⟩, ⟨3, 100⟩), 9)) (MapTree.node (some ((⟨537, 8⟩, ⟨487, 16⟩, ⟨301, 8⟩, ⟨1, 100⟩, ⟨1, 2⟩), 9)) envTree_05_AAA envTree_05_AAB) (MapTree.node (some ((⟨537, 8⟩, ⟨487, 16⟩, ⟨301, 8⟩, ⟨1, 100⟩, ⟨1, 2⟩), 12)) envTree_05_ABA envTree_05_ABB)) (MapTree.node (some ((⟨537, 8⟩, ⟨93, 4⟩, ⟨487, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) (MapTree.node (some ((⟨537, 8⟩, ⟨487, 16⟩, ⟨301, 8⟩, ⟨1, 100⟩, ⟨1, 2⟩), 6)) envTree_05_BAA envTree_05_BAB) (MapTree.node (some ((⟨537, 8⟩, ⟨93, 4⟩, ⟨4249, 160⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) envTree_05_BBA envTree_05_BBB)))

theorem envTree_05_ok :
    envTree_05.allAt (fun idx p => match chunk05.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_05_AAA_ok envTree_05_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_05_ABA_ok envTree_05_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_05_BAA_ok envTree_05_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_05_BBA_ok envTree_05_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
