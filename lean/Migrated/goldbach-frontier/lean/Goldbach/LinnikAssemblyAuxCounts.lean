import Goldbach.LinnikDefs

/-!
# Module H, part 2: prime powers and the extraction of a representation

* `lk_prime_powers_of`: at every target `n = N - Σ 2^νᵢ ≤ N` the Mangoldt pair count differs
  from the prime pair count only by pairs containing a proper prime power, which cost at most
  `4 √N log² N` (`Exc.pair_sum_le`, with the injective reflection `j ↦ n - j`).
* `target_of_quantitative`: a positive weighted count has a positive term, whose tuple supplies the
  four positive exponents and whose prime filter supplies the two primes.
-/

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

/-- At one target the Mangoldt pair count exceeds the prime pair count only through pairs
with a proper prime power. -/
lemma goldbachR_sub_primeWeight {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
    0 ≤ goldbachR n - primeWeight n ∧
      goldbachR n - primeWeight n ≤ 4 * Real.sqrt N * Real.log N ^ 2 := by
  have hsplit : goldbachR n =
      (∑ j ∈ (Icc 1 (n - 1)).filter (fun j => j.Prime ∧ (n - j).Prime),
          ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j)) +
        ∑ j ∈ (Icc 1 (n - 1)).filter (fun j => ¬ (j.Prime ∧ (n - j).Prime)),
          ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) := by
    unfold goldbachR
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hprime : (∑ j ∈ (Icc 1 (n - 1)).filter (fun j => j.Prime ∧ (n - j).Prime),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j)) =
        primeWeight n := by
    unfold primeWeight
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjp, hqp⟩ := (mem_filter.mp hj).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hjp,
      ArithmeticFunction.vonMangoldt_apply_prime hqp]
  have hrest_nonneg : 0 ≤ ∑ j ∈ (Icc 1 (n - 1)).filter (fun j => ¬ (j.Prime ∧ (n - j).Prime)),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) :=
    sum_nonneg fun j _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hrest : ∑ j ∈ (Icc 1 (n - 1)).filter (fun j => ¬ (j.Prime ∧ (n - j).Prime)),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) ≤
        4 * Real.sqrt N * Real.log N ^ 2 := by
    apply Exc.pair_sum_le hN _ (fun j => n - j)
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      show 0 < n - j ∧ n - j ≤ N
      omega
    · intro j hj k hk hjk
      have hj' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hj)).1).2
      have hk' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hk)).1).2
      change n - j = n - k at hjk
      omega
    · exact fun j hj => (mem_filter.mp hj).2
  rw [hsplit, hprime]
  constructor <;> linarith

end LinnikAssembly

open LinnikAssembly

/-- Removal of the proper prime powers, for every `N ≥ 1`. -/
theorem lk_prime_powers_of : lk_prime_powers := by
  intro N hN
  have key := fun t : Fin 4 → Fin (ell N) =>
    goldbachR_sub_primeWeight (n := N - powSum t) hN (Nat.sub_le _ _)
  unfold mangoldtCount primeCount tuples
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun t _ => (key t).1, ?_⟩
  calc ∑ t : Fin 4 → Fin (ell N), (goldbachR (N - powSum t) - primeWeight (N - powSum t))
      ≤ ∑ _t : Fin 4 → Fin (ell N), 4 * Real.sqrt N * Real.log N ^ 2 :=
        sum_le_sum fun t _ => (key t).2
    _ = (ell N : ℝ) ^ 4 * 4 * Real.sqrt N * Real.log N ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

/-- Two primes and four positive powers of two, from the explicit weighted lower bound.
`lk_target_of` (in `Goldbach.LinnikAssembly`) discharges `lk_quantitative` by
`lk_quantitative_of`. -/
theorem LinnikAssembly.target_of_quantitative (hq : lk_quantitative) (hc : lk_cutoff) :
    lk_target := by
  intro H J
  obtain ⟨N₁, hN₁⟩ := (hq H J).2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hc.1.eventually_ge_atTop 1)
  refine ⟨max (max N₁ N₂) 1, fun N hN hev => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₁ N hN₁' hev
  have hell : 1 ≤ ell N := hN₂ N hN₂'
  have hscale : 0 < scale N := by
    unfold scale
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 : (0 : ℝ) < ell N := by exact_mod_cast hell
    positivity
  have hpos : primeCount N 4 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) hscale) hbound).ne'
  unfold primeCount tuples at hpos
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpos
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpn⟩, hpp, hqp⟩ := hp
  refine ⟨p, N - powSum t - p, (t 0).val + 1, (t 1).val + 1, (t 2).val + 1, (t 3).val + 1,
    hpp, hqp, by omega, by omega, by omega, by omega, ?_⟩
  have hsum : powSum t = 2 ^ ((t 0).val + 1) + 2 ^ ((t 1).val + 1) + 2 ^ ((t 2).val + 1) +
      2 ^ ((t 3).val + 1) := by
    unfold powSum
    rw [Fin.sum_univ_four]
  generalize 2 ^ ((t 0).val + 1) = a at hsum ⊢
  generalize 2 ^ ((t 1).val + 1) = b at hsum ⊢
  generalize 2 ^ ((t 2).val + 1) = c at hsum ⊢
  generalize 2 ^ ((t 3).val + 1) = d at hsum ⊢
  generalize powSum t = s at hsum hpn ⊢
  omega

end Goldbach
