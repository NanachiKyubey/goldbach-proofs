import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_104 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 104).take 1) = true := by decide +kernel
private theorem c_105 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 105).take 1) = true := by decide +kernel
private theorem c_106 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 106).take 1) = true := by decide +kernel
private theorem c_107 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 107).take 1) = true := by decide +kernel

theorem swF1Check_11_26_ok : ∀ c ∈ (chunk11.certs.drop 104).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 104 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_104) (list_take_mem_split 105 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_105) (list_take_mem_split 106 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_106) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_107))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
