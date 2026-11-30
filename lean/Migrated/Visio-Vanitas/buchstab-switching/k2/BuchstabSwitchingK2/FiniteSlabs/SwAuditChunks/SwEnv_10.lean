import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_10_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_10_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_10 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨1527, 16⟩, ⟨129, 4⟩, ⟨1385, 32⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_10_A envTree_10_B)

theorem envTree_10_ok :
    envTree_10.allAt (fun idx p => match chunk10.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_10_A_ok envTree_10_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
