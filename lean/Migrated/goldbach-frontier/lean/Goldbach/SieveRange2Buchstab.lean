import Goldbach.SieveRange2BuchstabAuxEndpoint
import Goldbach.SieveRange2BuchstabAuxSign

namespace Goldbach

open SieveRange2Buchstab

theorem sr2_delay_of : sr2_delay :=
  ⟨omega_continuousOn, fun _ => omega_initial, fun _ => omega_delay, fun _ => omega_mul_hasDerivAt⟩

theorem sr2_buchstab_bounds_of : sr2_buchstab_bounds :=
  ⟨omega_coarse, omega_enclosure.1, omega_enclosure.2, mark_enclosure.1, mark_enclosure.2⟩

theorem sr2_positive_of : sr2_positive := by
  intro t ht
  have h₀ : 0 < sr2T₀ := by norm_num [sr2T₀]
  have ht₀ : 0 < t := h₀.trans_le ht.1
  have hU₃ : 3 ≤ 1 / t := (le_div_iff₀ ht₀).2 (by linarith [ht.2])
  have hU₀ : 1 / t ≤ 1 / sr2T₀ := one_div_le_one_div_of_le h₀ ht.1
  rw [t_mul_b_eq ht₀]
  by_cases hU₄ : 1 / t ≤ 4
  · exact (by norm_num : 1 / (10 : ℝ)^16 ≤ 1 / 30).trans (sign_small hU₃ hU₄)
  have hEnd : 1 / (10 : ℝ)^16 ≤ sr2Omega (1 / sr2T₀) - sr2MarkIntegral (1 / sr2T₀) := by
    have hlo := sr2_buchstab_bounds_of.2.1
    have hhi := sr2_buchstab_bounds_of.2.2.2.2
    linarith only [hlo, hhi]
  exact hEnd.trans (sign_antitone (le_of_not_ge hU₄) hU₀ (by norm_num [sr2T₀]))

end Goldbach
