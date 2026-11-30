import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_16_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_16_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_16 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨575, 2⟩, ⟨94, 1⟩, ⟨260251, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)) envTree_16_A envTree_16_B)

theorem envTree_16_ok :
    envTree_16.allAt (fun idx p => match chunk16.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_16_A_ok envTree_16_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
