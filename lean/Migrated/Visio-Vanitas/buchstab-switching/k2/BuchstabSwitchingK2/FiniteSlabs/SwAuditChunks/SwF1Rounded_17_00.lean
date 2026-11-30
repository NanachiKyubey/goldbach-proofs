import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 0).take 1) = true := by decide +kernel
private theorem c_1 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 1).take 1) = true := by decide +kernel
private theorem c_2 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 2).take 1) = true := by decide +kernel
private theorem c_3 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 3).take 1) = true := by decide +kernel

theorem swF1Rounded_17_00_ok : ∀ c ∈ (chunk17.certs.drop 0).take 4, CellSmoothedF1RoundedValid inv128Val 17 c :=
  (list_take_mem_split 0 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_2) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
