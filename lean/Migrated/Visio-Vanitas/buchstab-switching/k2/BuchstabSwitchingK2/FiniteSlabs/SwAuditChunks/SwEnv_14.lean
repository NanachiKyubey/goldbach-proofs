import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_14_A
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnv_14_B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def envTree_14 : MapTree (EnvWin × Nat) := (MapTree.node (some ((⟨675, 4⟩, ⟨225, 4⟩, ⟨76313, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩), 3)) envTree_14_A envTree_14_B)

theorem envTree_14_ok :
    envTree_14.allAt (fun idx p => match chunk14.envTab.get idx with | some e => checkEnvFast4 p.2 p.1 e | none => false) 0 1 = true :=
  (MapTree.allAt_node (by decide +kernel) envTree_14_A_ok envTree_14_B_ok)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
