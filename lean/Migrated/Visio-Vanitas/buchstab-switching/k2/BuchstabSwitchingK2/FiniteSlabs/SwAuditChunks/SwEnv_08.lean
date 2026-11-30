import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_08_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_08 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨5507, 64⟩, ⟨59, 2⟩, ⟨4995, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) (MapTree.node (some ((⟨5507, 64⟩, ⟨59, 2⟩, ⟨4995, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) (MapTree.node (some ((⟨5507, 64⟩, ⟨4995, 128⟩, ⟨3107, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_08_AAA envTree_08_AAB) (MapTree.node (some ((⟨5507, 64⟩, ⟨4995, 128⟩, ⟨3107, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) envTree_08_ABA envTree_08_ABB)) (MapTree.node (some ((⟨5507, 64⟩, ⟨59, 2⟩, ⟨4995, 128⟩, ⟨1, 100⟩, ⟨1, 100⟩), 12)) (MapTree.node (some ((⟨5507, 64⟩, ⟨4995, 128⟩, ⟨3107, 64⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_08_BAA envTree_08_BAB) (MapTree.node (some ((⟨5507, 64⟩, ⟨59, 2⟩, ⟨216837, 6400⟩, ⟨1, 100⟩, ⟨1, 100⟩), 9)) envTree_08_BBA envTree_08_BBB)))

theorem envTree_08_ok :
    envTree_08.allAt (fun idx p => match chunk08.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_08_AAA_ok envTree_08_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_08_ABA_ok envTree_08_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_08_BAA_ok envTree_08_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_08_BBA_ok envTree_08_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
