import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk16.certs.drop 0).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_1 : ((chunk16.certs.drop 12).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_2 : ((chunk16.certs.drop 24).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_3 : ((chunk16.certs.drop 36).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_4 : ((chunk16.certs.drop 48).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_5 : ((chunk16.certs.drop 60).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_6 : ((chunk16.certs.drop 72).take 12).all (checkCellDisjointAndBnd 16) = true := by decide +kernel
private theorem gd_7 : ((chunk16.certs.drop 84).take 6).all (checkCellDisjointAndBnd 16) = true := by decide +kernel

theorem groupDisjoint_16_ok : ∀ c ∈ chunk16.certs, checkCellDisjointAndBnd 16 c = true := by
  have h0 : ∀ c ∈ chunk16.certs.drop 0, checkCellDisjointAndBnd 16 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_6) (list_drop_mem_split 84 6 (List.all_eq_true.mp gd_7) (fun _ hc => by rw [show chunk16.certs.drop 90 = [] from rfl] at hc; cases hc)))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
