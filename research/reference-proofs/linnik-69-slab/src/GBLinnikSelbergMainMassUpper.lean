import GBLinnikSelbergAPExplicit

namespace GBLinnikSelbergMainMassUpper
open GBLinnikSelbergAPExplicit GBLinnikSelbergFiniteMellin GBLinnikSelbergMainMass

theorem mainMass_le {N h : ℕ} (hh : h≤N) :
    mainMass N h ≤ ((3:ℝ)/8)*N := by
  have h0 : 0 ≤ shift N h := by unfold shift; positivity
  have h1 : shift N h≤1 := by
    by_cases hn : N=0
    · simp [shift,hn]
    · unfold shift
      exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).2 (by exact_mod_cast hh)
  rw [mainMass,mul_comm ((3:ℝ)/8)]
  exact mul_le_mul_of_nonneg_left (truncated_mass_upper h0 h1) (Nat.cast_nonneg _)

#print axioms mainMass_le
end GBLinnikSelbergMainMassUpper
