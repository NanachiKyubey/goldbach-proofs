import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk18.certs.drop 0).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel
private theorem gd_1 : ((chunk18.certs.drop 12).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel
private theorem gd_2 : ((chunk18.certs.drop 24).take 12).all (checkCellDisjointAndBnd 18) = true := by decide +kernel

theorem groupDisjoint_18_ok : ∀ c ∈ chunk18.certs, checkCellDisjointAndBnd 18 c = true := by
  have h0 : ∀ c ∈ chunk18.certs.drop 0, checkCellDisjointAndBnd 18 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (fun _ hc => by rw [show chunk18.certs.drop 36 = [] from rfl] at hc; cases hc))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
