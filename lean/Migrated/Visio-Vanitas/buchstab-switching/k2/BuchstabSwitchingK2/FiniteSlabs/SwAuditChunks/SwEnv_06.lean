import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_06_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_06 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨1247, 16⟩, ⟨213, 8⟩, ⟨1131, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) (MapTree.node (some ((⟨1247, 16⟩, ⟨213, 8⟩, ⟨1131, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) (MapTree.node (some ((⟨1247, 16⟩, ⟨213, 8⟩, ⟨1131, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) envTree_06_AAA envTree_06_AAB) (MapTree.node (some ((⟨1247, 16⟩, ⟨1131, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_06_ABA envTree_06_ABB)) (MapTree.node (some ((⟨1247, 16⟩, ⟨213, 8⟩, ⟨1131, 32⟩, ⟨3, 100⟩, ⟨3, 100⟩), 6)) (MapTree.node (some ((⟨1247, 16⟩, ⟨1131, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_06_BAA envTree_06_BAB) (MapTree.node (some ((⟨1247, 16⟩, ⟨1131, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) envTree_06_BBA envTree_06_BBB)))

theorem envTree_06_ok :
    envTree_06.allAt (fun idx p => match chunk06.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_06_AAA_ok envTree_06_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_06_ABA_ok envTree_06_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_06_BAA_ok envTree_06_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_06_BBA_ok envTree_06_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
