import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_11_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_11_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_11 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨839, 8⟩, ⟨71, 2⟩, ⟨761, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩), 6)) envTree_11_A envTree_11_B)

theorem envTree_11_ok :
    envTree_11.allAt (fun idx p => match chunk11.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_11_A_ok envTree_11_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
