import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_15_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_15_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_15 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨409, 2⟩, ⟨269, 4⟩, ⟨185001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)) envTree_15_A envTree_15_B)

theorem envTree_15_ok :
    envTree_15.allAt (fun idx p => match chunk15.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_15_A_ok envTree_15_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
