import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk06.certs.drop 0).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_1 : ((chunk06.certs.drop 12).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_2 : ((chunk06.certs.drop 24).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_3 : ((chunk06.certs.drop 36).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_4 : ((chunk06.certs.drop 48).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_5 : ((chunk06.certs.drop 60).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_6 : ((chunk06.certs.drop 72).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_7 : ((chunk06.certs.drop 84).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_8 : ((chunk06.certs.drop 96).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_9 : ((chunk06.certs.drop 108).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_10 : ((chunk06.certs.drop 120).take 12).all (checkCellDisjointAndBnd 6) = true := by decide +kernel
private theorem gd_11 : ((chunk06.certs.drop 132).take 5).all (checkCellDisjointAndBnd 6) = true := by decide +kernel

theorem groupDisjoint_06_ok : ∀ c ∈ chunk06.certs, checkCellDisjointAndBnd 6 c = true := by
  have h0 : ∀ c ∈ chunk06.certs.drop 0, checkCellDisjointAndBnd 6 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_10) (list_drop_mem_split 132 5 (List.all_eq_true.mp gd_11) (fun _ hc => by rw [show chunk06.certs.drop 137 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
