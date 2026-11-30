import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompExtraCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem d_0 : ((chunk13.certs.drop 0).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_1 : ((chunk13.certs.drop 8).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_2 : ((chunk13.certs.drop 16).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_3 : ((chunk13.certs.drop 24).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_4 : ((chunk13.certs.drop 32).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_5 : ((chunk13.certs.drop 40).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_6 : ((chunk13.certs.drop 48).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_7 : ((chunk13.certs.drop 56).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_8 : ((chunk13.certs.drop 64).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_9 : ((chunk13.certs.drop 72).take 8).all (checkCellDecompExtraPure 13) = true := by decide +kernel
private theorem d_10 : ((chunk13.certs.drop 80).take 7).all (checkCellDecompExtraPure 13) = true := by decide +kernel

theorem decompExtraPure_13_ok : ∀ c ∈ chunk13.certs, checkCellDecompExtraPure 13 c = true := by
  have h0 : ∀ c ∈ chunk13.certs.drop 0, checkCellDecompExtraPure 13 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp d_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp d_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp d_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp d_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp d_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp d_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp d_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp d_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp d_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp d_9) (list_drop_mem_split 80 7 (List.all_eq_true.mp d_10) (fun _ hc => by rw [show chunk13.certs.drop 87 = [] from rfl] at hc; cases hc))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
