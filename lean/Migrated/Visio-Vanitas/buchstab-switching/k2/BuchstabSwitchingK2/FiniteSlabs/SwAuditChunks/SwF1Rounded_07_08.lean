import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_128 : checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 128).take 1) = true := by decide +kernel
private theorem c_129 : checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 129).take 1) = true := by decide +kernel
private theorem c_130 : checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 130).take 1) = true := by decide +kernel
private theorem c_131 : checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 131).take 1) = true := by decide +kernel

theorem swF1Rounded_07_08_ok : ∀ c ∈ (chunk07.certs.drop 128).take 4, CellSmoothedF1RoundedValid inv128Val 7 c :=
  (list_take_mem_split 128 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_128) (list_take_mem_split 129 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_129) (list_take_mem_split 130 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_130) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_131))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
