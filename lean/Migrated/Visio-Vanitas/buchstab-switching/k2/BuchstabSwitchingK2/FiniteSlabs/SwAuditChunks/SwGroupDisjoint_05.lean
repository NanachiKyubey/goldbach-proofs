import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk05.certs.drop 0).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_1 : ((chunk05.certs.drop 12).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_2 : ((chunk05.certs.drop 24).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_3 : ((chunk05.certs.drop 36).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_4 : ((chunk05.certs.drop 48).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_5 : ((chunk05.certs.drop 60).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_6 : ((chunk05.certs.drop 72).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_7 : ((chunk05.certs.drop 84).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_8 : ((chunk05.certs.drop 96).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_9 : ((chunk05.certs.drop 108).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_10 : ((chunk05.certs.drop 120).take 12).all (checkCellDisjointAndBnd 5) = true := by decide +kernel
private theorem gd_11 : ((chunk05.certs.drop 132).take 11).all (checkCellDisjointAndBnd 5) = true := by decide +kernel

theorem groupDisjoint_05_ok : ∀ c ∈ chunk05.certs, checkCellDisjointAndBnd 5 c = true := by
  have h0 : ∀ c ∈ chunk05.certs.drop 0, checkCellDisjointAndBnd 5 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_8) (list_drop_mem_split 108 12 (List.all_eq_true.mp gd_9) (list_drop_mem_split 120 12 (List.all_eq_true.mp gd_10) (list_drop_mem_split 132 11 (List.all_eq_true.mp gd_11) (fun _ hc => by rw [show chunk05.certs.drop 143 = [] from rfl] at hc; cases hc)))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
