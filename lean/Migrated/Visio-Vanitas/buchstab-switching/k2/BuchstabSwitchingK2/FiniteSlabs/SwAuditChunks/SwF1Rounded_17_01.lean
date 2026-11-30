import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 4).take 1) = true := by decide +kernel
private theorem c_5 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 5).take 1) = true := by decide +kernel
private theorem c_6 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 6).take 1) = true := by decide +kernel
private theorem c_7 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 7).take 1) = true := by decide +kernel

theorem swF1Rounded_17_01_ok : ∀ c ∈ (chunk17.certs.drop 4).take 4, CellSmoothedF1RoundedValid inv128Val 17 c :=
  (list_take_mem_split 4 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_6) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
