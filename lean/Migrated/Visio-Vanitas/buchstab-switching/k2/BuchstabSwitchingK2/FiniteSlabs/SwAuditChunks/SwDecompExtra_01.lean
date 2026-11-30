import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompExtraCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem d_0 : ((chunk01.certs.drop 0).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_1 : ((chunk01.certs.drop 8).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_2 : ((chunk01.certs.drop 16).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_3 : ((chunk01.certs.drop 24).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_4 : ((chunk01.certs.drop 32).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_5 : ((chunk01.certs.drop 40).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_6 : ((chunk01.certs.drop 48).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_7 : ((chunk01.certs.drop 56).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_8 : ((chunk01.certs.drop 64).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_9 : ((chunk01.certs.drop 72).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_10 : ((chunk01.certs.drop 80).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_11 : ((chunk01.certs.drop 88).take 8).all (checkCellDecompExtraPure 1) = true := by decide +kernel
private theorem d_12 : ((chunk01.certs.drop 96).take 6).all (checkCellDecompExtraPure 1) = true := by decide +kernel

theorem decompExtraPure_01_ok : ∀ c ∈ chunk01.certs, checkCellDecompExtraPure 1 c = true := by
  have h0 : ∀ c ∈ chunk01.certs.drop 0, checkCellDecompExtraPure 1 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp d_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp d_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp d_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp d_3) (list_drop_mem_split 32 8 (List.all_eq_true.mp d_4) (list_drop_mem_split 40 8 (List.all_eq_true.mp d_5) (list_drop_mem_split 48 8 (List.all_eq_true.mp d_6) (list_drop_mem_split 56 8 (List.all_eq_true.mp d_7) (list_drop_mem_split 64 8 (List.all_eq_true.mp d_8) (list_drop_mem_split 72 8 (List.all_eq_true.mp d_9) (list_drop_mem_split 80 8 (List.all_eq_true.mp d_10) (list_drop_mem_split 88 8 (List.all_eq_true.mp d_11) (list_drop_mem_split 96 6 (List.all_eq_true.mp d_12) (fun _ hc => by rw [show chunk01.certs.drop 102 = [] from rfl] at hc; cases hc))))))))))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
