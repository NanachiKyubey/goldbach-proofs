import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_13_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_13_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_13 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨1115, 8⟩, ⟨93, 2⟩, ⟨63063, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)) envTree_13_A envTree_13_B)

theorem envTree_13_ok :
    envTree_13.allAt (fun idx p => match chunk13.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_13_A_ok envTree_13_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
