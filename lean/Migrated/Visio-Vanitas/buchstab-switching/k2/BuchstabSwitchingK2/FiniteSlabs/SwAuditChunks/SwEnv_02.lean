import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_02_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_02 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨237, 4⟩, ⟨165, 8⟩, ⟨215, 8⟩, ⟨1, 100⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨237, 4⟩, ⟨165, 8⟩, ⟨215, 8⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨237, 4⟩, ⟨1107, 40⟩, ⟨265, 8⟩, ⟨4, 5⟩, ⟨4, 5⟩), 9)) envTree_02_AAA envTree_02_AAB) (MapTree.node (some ((⟨237, 4⟩, ⟨1107, 40⟩, ⟨265, 8⟩, ⟨4, 5⟩, ⟨4, 5⟩), 12)) envTree_02_ABA envTree_02_ABB)) (MapTree.node (some ((⟨237, 4⟩, ⟨165, 8⟩, ⟨215, 8⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) (MapTree.node (some ((⟨237, 4⟩, ⟨1107, 40⟩, ⟨265, 8⟩, ⟨4, 5⟩, ⟨4, 5⟩), 6)) envTree_02_BAA envTree_02_BAB) (MapTree.node (some ((⟨237, 4⟩, ⟨165, 8⟩, ⟨91, 4⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) envTree_02_BBA envTree_02_BBB)))

theorem envTree_02_ok :
    envTree_02.allAt (fun idx p => match chunk02.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_02_AAA_ok envTree_02_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_02_ABA_ok envTree_02_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_02_BAA_ok envTree_02_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_02_BBA_ok envTree_02_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
