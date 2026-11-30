import Mathlib

open Finset ArithmeticFunction

namespace NonPrimePairEstimate

private noncomputable def remainderWeight (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

private theorem weight_nonneg (k : ℕ) : 0 ≤ remainderWeight k := by
  by_cases h : k.Prime <;> simp [remainderWeight, h, vonMangoldt_nonneg]

private theorem weight_sum (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    ∑ k ∈ range (N + 1), remainderWeight k ≤ 2 * Real.sqrt N * Real.log N := by
  have h : (∑ k ∈ range (N + 1), remainderWeight k) =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
      Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), sum_filter]
    simp [remainderWeight]
  exact h.le.trans (Chebyshev.psi_sub_theta_le hN)

private theorem log_bound {k N : ℕ} (hk : k ≤ N) : vonMangoldt k ≤ Real.log N := by
  refine vonMangoldt_le_log.trans ?_
  by_cases hz : k = 0
  · simpa [hz] using Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hk)

theorem uniform_bound {m N : ℕ} (hm : m ≤ N) (hN : 1 ≤ (N : ℝ)) :
    (∑ k ∈ range (m + 1) with ¬(k.Prime ∧ (m-k).Prime),
       vonMangoldt k * vonMangoldt (m-k)) ≤ 4 * Real.sqrt N * (Real.log N)^2 := by
  have hlog := Real.log_natCast_nonneg N
  have hsum : (∑ k ∈ range (m+1), remainderWeight k) ≤ 2 * Real.sqrt N * Real.log N :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
      (fun k _ _ => weight_nonneg k)).trans (weight_sum N hN)
  have hreflect : (∑ k ∈ range (m+1), remainderWeight (m-k)) =
      ∑ k ∈ range (m+1), remainderWeight k := by
    simpa using sum_range_reflect remainderWeight (m+1)
  calc
    _ ≤ ∑ k ∈ range (m+1) with ¬(k.Prime ∧ (m-k).Prime),
          (remainderWeight k + remainderWeight (m-k)) * Real.log N := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkm, hbad⟩ := mem_filter.mp hk
      have hkN := (Nat.le_of_lt_succ (mem_range.mp hkm)).trans hm
      by_cases hp : k.Prime
      · have hq : ¬(m-k).Prime := fun h => hbad ⟨hp,h⟩
        simpa [remainderWeight, hp, hq, mul_comm] using
          mul_le_mul_of_nonneg_right (log_bound hkN) (vonMangoldt_nonneg (n := m-k))
      · calc
          _ ≤ vonMangoldt k * Real.log N := mul_le_mul_of_nonneg_left
            (log_bound ((Nat.sub_le m k).trans hm)) vonMangoldt_nonneg
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hlog
            simpa only [remainderWeight, ite_eq_right hp, le_add_iff_nonneg_right] using
              weight_nonneg (m-k)
    _ ≤ ∑ k ∈ range (m+1), (remainderWeight k + remainderWeight (m-k)) * Real.log N :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun k _ _ => mul_nonneg (add_nonneg (weight_nonneg _) (weight_nonneg _)) hlog)
    _ = ((∑ k ∈ range (m+1), remainderWeight k) +
         ∑ k ∈ range (m+1), remainderWeight k) * Real.log N := by
      rw [← sum_mul, sum_add_distrib, hreflect]
    _ ≤ ((2 * Real.sqrt N * Real.log N) + (2 * Real.sqrt N * Real.log N)) * Real.log N :=
      mul_le_mul_of_nonneg_right (add_le_add hsum hsum) hlog
    _ = _ := by ring

end NonPrimePairEstimate

open Filter in
theorem Conjectures.Cuts.Task990a0f725bfe3c136845d7d8 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∀ x6 ≤ x4, ∑ x8 ∈ Finset.range (x4 - x6 + (1 : ℕ)) with ¬(Nat.Prime x8 ∧ Nat.Prime (x4 - x6 - x8)), ArithmeticFunction.vonMangoldt x8 * ArithmeticFunction.vonMangoldt (x4 - x6 - x8) ≤ x1 * ↑x4) := by
  intro ε hε
  have hl := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1/2 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [hl.bound (show 0 < ε/4 by positivity), eventually_ge_atTop (1 : ℕ)] with N hlog hN
  intro s _
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ ε/4 * ‖(N : ℝ) ^ (1/2 : ℝ)‖ at hlog
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  calc
    _ ≤ 4 * Real.sqrt N * (Real.log N)^2 :=
      NonPrimePairEstimate.uniform_bound (Nat.sub_le N s) (by exact_mod_cast hN)
    _ ≤ 4 * Real.sqrt N * (ε/4 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε * N := by
      rw [show 4 * Real.sqrt N * (ε/4 * Real.sqrt N) = ε * (Real.sqrt N)^2 by ring,
        Real.sq_sqrt (Nat.cast_nonneg N)]
