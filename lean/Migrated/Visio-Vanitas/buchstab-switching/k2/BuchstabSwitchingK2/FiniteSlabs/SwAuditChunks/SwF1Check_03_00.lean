import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem gt_0 : ((chunk03.certs.drop 0).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_1 : ((chunk03.certs.drop 20).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_2 : ((chunk03.certs.drop 40).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_3 : ((chunk03.certs.drop 60).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_4 : ((chunk03.certs.drop 80).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_5 : ((chunk03.certs.drop 100).take 20).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel
private theorem gt_6 : ((chunk03.certs.drop 120).take 12).all (fun c => checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by decide +kernel

theorem swF1Check_03_00_ok : ∀ c ∈ chunk03.certs, CellSmoothedF1Valid inv128Val 3 c := by
  have hgt0 : ∀ c ∈ chunk03.certs.drop 0, (checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true :=
    (list_drop_mem_split 0 20 (List.all_eq_true.mp gt_0) (list_drop_mem_split 20 20 (List.all_eq_true.mp gt_1) (list_drop_mem_split 40 20 (List.all_eq_true.mp gt_2) (list_drop_mem_split 60 20 (List.all_eq_true.mp gt_3) (list_drop_mem_split 80 20 (List.all_eq_true.mp gt_4) (list_drop_mem_split 100 20 (List.all_eq_true.mp gt_5) (list_drop_mem_split 120 12 (List.all_eq_true.mp gt_6) (fun _ hc => by rw [show chunk03.certs.drop 132 = [] from rfl] at hc; cases hc))))))))
  have hgt : ∀ c ∈ chunk03.certs, (checkCellGuardsF1 3 c && checkCellAllTrans 3 c) = true := by
    simpa only [List.drop_zero] using hgt0
  intro c hc
  have h := (Bool.and_eq_true _ _).mp (hgt c hc)
  exact cellSmoothedF1Valid_of_all_trans (swCellCheck_03_ok c hc) h.1 h.2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
