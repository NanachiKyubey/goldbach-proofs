import Goldbach.Linnik5Defs
import Goldbach.LinnikAssemblyAuxCounts

/-!
# Module 5H, part 2: prime powers and the extraction of a representation

* `lk5_prime_powers_of`: at each of the `ℓ⁵` targets `n = N - Σ 2^νᵢ ≤ N` the Mangoldt pair
  count exceeds the prime pair count by at most `4 √N log² N`
  (`LinnikAssembly.goldbachR_sub_primeWeight`, reused from K = 4).
* `Lk5H.target_of_quantitative`: a positive weighted count has a positive term, whose tuple
  `t : Fin 5 → Fin ℓ` supplies the five positive exponents and whose prime filter supplies the
  two primes.
-/

namespace Goldbach

open Finset Filter Linnik Linnik5

/-- Removal of the proper prime powers, for every `N ≥ 1`. -/
theorem lk5_prime_powers_of : lk5_prime_powers := by
  intro N hN
  have key := fun t : Fin 5 → Fin (ell N) =>
    LinnikAssembly.goldbachR_sub_primeWeight (n := N - powSum t) hN (Nat.sub_le _ _)
  unfold mangoldtCount primeCount tuples
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun t _ => (key t).1, ?_⟩
  calc ∑ t : Fin 5 → Fin (ell N), (goldbachR (N - powSum t) - primeWeight (N - powSum t))
      ≤ ∑ _t : Fin 5 → Fin (ell N), 4 * Real.sqrt N * Real.log N ^ 2 :=
        sum_le_sum fun t _ => (key t).2
    _ = (ell N : ℝ) ^ 5 * 4 * Real.sqrt N * Real.log N ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

namespace Lk5H

/-- Two primes and five positive powers of two, from the explicit weighted lower bound. -/
theorem target_of_quantitative (hq : lk5_quantitative) (hc : lk_cutoff) : lk5_target := by
  intro H
  obtain ⟨N₁, hN₁⟩ := (hq H).2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hc.1.eventually_ge_atTop 1)
  refine ⟨max (max N₁ N₂) 1, fun N hN hev => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₁ N hN₁' hev
  have hell : 1 ≤ ell N := hN₂ N hN₂'
  have hscale : 0 < scale5 N := by
    unfold scale5
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 : (0 : ℝ) < ell N := by exact_mod_cast hell
    positivity
  have hpos : primeCount N 5 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) hscale) hbound).ne'
  unfold primeCount tuples at hpos
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpos
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpn⟩, hpp, hqp⟩ := hp
  refine ⟨p, N - powSum t - p, (t 0).val + 1, (t 1).val + 1, (t 2).val + 1, (t 3).val + 1,
    (t 4).val + 1, hpp, hqp, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hsum : powSum t = 2 ^ ((t 0).val + 1) + 2 ^ ((t 1).val + 1) + 2 ^ ((t 2).val + 1) +
      2 ^ ((t 3).val + 1) + 2 ^ ((t 4).val + 1) := by
    unfold powSum
    rw [Fin.sum_univ_five]
  generalize 2 ^ ((t 0).val + 1) = a₁ at hsum ⊢
  generalize 2 ^ ((t 1).val + 1) = a₂ at hsum ⊢
  generalize 2 ^ ((t 2).val + 1) = a₃ at hsum ⊢
  generalize 2 ^ ((t 3).val + 1) = a₄ at hsum ⊢
  generalize 2 ^ ((t 4).val + 1) = a₅ at hsum ⊢
  generalize powSum t = s at hsum hpn ⊢
  omega

end Lk5H

end Goldbach
