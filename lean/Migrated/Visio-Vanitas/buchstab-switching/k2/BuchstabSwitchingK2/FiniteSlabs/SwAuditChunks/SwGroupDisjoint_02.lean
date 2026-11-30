import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwGroupDisjointCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gd_0 : ((chunk02.certs.drop 0).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_1 : ((chunk02.certs.drop 12).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_2 : ((chunk02.certs.drop 24).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_3 : ((chunk02.certs.drop 36).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_4 : ((chunk02.certs.drop 48).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_5 : ((chunk02.certs.drop 60).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_6 : ((chunk02.certs.drop 72).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_7 : ((chunk02.certs.drop 84).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_8 : ((chunk02.certs.drop 96).take 12).all (checkCellDisjointAndBnd 2) = true := by decide +kernel
private theorem gd_9 : ((chunk02.certs.drop 108).take 10).all (checkCellDisjointAndBnd 2) = true := by decide +kernel

theorem groupDisjoint_02_ok : ∀ c ∈ chunk02.certs, checkCellDisjointAndBnd 2 c = true := by
  have h0 : ∀ c ∈ chunk02.certs.drop 0, checkCellDisjointAndBnd 2 c = true :=
    (list_drop_mem_split 0 12 (List.all_eq_true.mp gd_0) (list_drop_mem_split 12 12 (List.all_eq_true.mp gd_1) (list_drop_mem_split 24 12 (List.all_eq_true.mp gd_2) (list_drop_mem_split 36 12 (List.all_eq_true.mp gd_3) (list_drop_mem_split 48 12 (List.all_eq_true.mp gd_4) (list_drop_mem_split 60 12 (List.all_eq_true.mp gd_5) (list_drop_mem_split 72 12 (List.all_eq_true.mp gd_6) (list_drop_mem_split 84 12 (List.all_eq_true.mp gd_7) (list_drop_mem_split 96 12 (List.all_eq_true.mp gd_8) (list_drop_mem_split 108 10 (List.all_eq_true.mp gd_9) (fun _ hc => by rw [show chunk02.certs.drop 118 = [] from rfl] at hc; cases hc)))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
