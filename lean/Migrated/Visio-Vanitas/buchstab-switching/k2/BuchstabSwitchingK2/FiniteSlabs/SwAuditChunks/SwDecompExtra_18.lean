import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompExtraCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem d_0 : ((chunk18.certs.drop 0).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem d_1 : ((chunk18.certs.drop 8).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem d_2 : ((chunk18.certs.drop 16).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem d_3 : ((chunk18.certs.drop 24).take 8).all (checkCellDecompExtraPure 18) = true := by decide +kernel
private theorem d_4 : ((chunk18.certs.drop 32).take 4).all (checkCellDecompExtraPure 18) = true := by decide +kernel

theorem decompExtraPure_18_ok : ∀ c ∈ chunk18.certs, checkCellDecompExtraPure 18 c = true := by
  have h0 : ∀ c ∈ chunk18.certs.drop 0, checkCellDecompExtraPure 18 c = true :=
    (list_drop_mem_split 0 8 (List.all_eq_true.mp d_0) (list_drop_mem_split 8 8 (List.all_eq_true.mp d_1) (list_drop_mem_split 16 8 (List.all_eq_true.mp d_2) (list_drop_mem_split 24 8 (List.all_eq_true.mp d_3) (list_drop_mem_split 32 4 (List.all_eq_true.mp d_4) (fun _ hc => by rw [show chunk18.certs.drop 36 = [] from rfl] at hc; cases hc))))))
  simpa only [List.drop_zero] using h0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
