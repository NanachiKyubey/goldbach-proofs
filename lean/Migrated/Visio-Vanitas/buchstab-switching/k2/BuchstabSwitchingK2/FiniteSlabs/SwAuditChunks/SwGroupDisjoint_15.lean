import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk15.certs.drop 0).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_1 : ((chunk15.certs.drop 12).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_2 : ((chunk15.certs.drop 24).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_3 : ((chunk15.certs.drop 36).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_4 : ((chunk15.certs.drop 48).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_5 : ((chunk15.certs.drop 60).take 12).all (checkCellDisjointAndBnd 15) = true := by decide +kernel
private theorem gd_6 : ((chunk15.certs.drop 72).take 2).all (checkCellDisjointAndBnd 15) = true := by decide +kernel

theorem groupDisjoint_15_ok : ∀ c ∈ chunk15.certs, checkCellDisjointAndBnd 15 c = true := by
  have h0 : ∀ c ∈ chunk15.certs.drop 0, checkCellDisjointAndBnd 15 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_5) (list_drop_mem_split 72 2 (List.all_eq_true.mp gd_6) (fun _ hc => by rw [show chunk15.certs.drop 74 = [] from rfl] at hc; cases hc))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
