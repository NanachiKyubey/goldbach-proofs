import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_AAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_AAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_ABA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_ABB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_BAA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_BAB
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_BBA
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_03_BBB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_03 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨1919, 32⟩, ⟨167, 8⟩, ⟨1743, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨1919, 32⟩, ⟨167, 8⟩, ⟨1743, 64⟩, ⟨1, 40⟩, ⟨4, 5⟩), 9)) (MapTree.node (some ((⟨1919, 32⟩, ⟨8971, 320⟩, ⟨1075, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩), 9)) envTree_03_AAA envTree_03_AAB) (MapTree.node (some ((⟨1919, 32⟩, ⟨8971, 320⟩, ⟨1075, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩), 12)) envTree_03_ABA envTree_03_ABB)) (MapTree.node (some ((⟨1919, 32⟩, ⟨167, 8⟩, ⟨1743, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) (MapTree.node (some ((⟨1919, 32⟩, ⟨8971, 320⟩, ⟨1075, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩), 6)) envTree_03_BAA envTree_03_BAB) (MapTree.node (some ((⟨1919, 32⟩, ⟨167, 8⟩, ⟨4571, 192⟩, ⟨1, 100⟩, ⟨4, 5⟩), 12)) envTree_03_BBA envTree_03_BBB)))

theorem envTree_03_ok :
    envTree_03.allAt (fun idx p => match chunk03.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_03_AAA_ok envTree_03_AAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_03_ABA_ok envTree_03_ABB_ok)) (MapTree.allAt_node (by decide +kernel) (MapTree.allAt_node (by decide +kernel) envTree_03_BAA_ok envTree_03_BAB_ok) (MapTree.allAt_node (by decide +kernel) envTree_03_BBA_ok envTree_03_BBB_ok)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
