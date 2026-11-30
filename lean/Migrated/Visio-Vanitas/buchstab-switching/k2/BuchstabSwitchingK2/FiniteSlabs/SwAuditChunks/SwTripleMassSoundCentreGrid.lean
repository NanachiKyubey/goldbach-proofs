import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundAssembly
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundArith
set_option autoImplicit false
set_option Elab.async false
namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem profileGrid_mul_div (n : ℕ) {d f : ℕ} (hd : 0 < d) (hdf : d ∣ f) :
    n*f/d = n*(f/d) := by
  obtain ⟨t,rfl⟩ := hdf
  rw [show n*(d*t) = n*t*d by ring,Nat.mul_div_cancel _ hd, Nat.mul_div_cancel_left _ hd]

theorem profileGrid_real (n : ℕ) {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (hdf : d ∣ f) :
    ((n*f/d : ℕ) : ℝ) / (f : ℝ) = (n : ℝ) / (d : ℝ) := by
  obtain ⟨t,rfl⟩ := hdf
  have ht := Nat.pos_of_mul_pos_left hf
  rw [show n*(d*t) = n*t*d by ring,Nat.mul_div_cancel _ hd]
  push_cast
  field_simp

theorem profileGrid_upper {n d f m : ℕ} (hd : 0 < d) (hn : n ≤ m*d) :
    n*f/d ≤ m*f := by
  have h := Nat.div_le_div_right (Nat.mul_le_mul_right f hn) (c:=d)
  rwa [Nat.mul_right_comm m d f,Nat.mul_div_cancel _ hd] at h

theorem profileGrid_lower {n d f m : ℕ} (hd : 0 < d) (hn : m*d ≤ n) :
    m*f ≤ n*f/d := by
  have h := Nat.div_le_div_right (Nat.mul_le_mul_right f hn) (c:=d)
  rwa [Nat.mul_right_comm m d f,Nat.mul_div_cancel _ hd] at h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
