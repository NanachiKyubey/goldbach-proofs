import Goldbach.GeneralAsymptotic

/-! Many ordered prime pairs outside a sparse dyadic set. -/

namespace Goldbach

open Finset GeneralTargets
open scoped Classical

namespace GeneralTargets

/-- The prime weights are bounded by `log n`, and nonprime contributions by the prime-power tail. -/
theorem goldbachR_le_primePairs {n : ℕ} (hn : 1 ≤ n) :
    goldbachR n ≤ (primePairs n : ℝ) * Real.log n ^ 2 + 4 * Real.sqrt n * Real.log n ^ 2 := by
  let I := Icc 1 (n - 1)
  let both (j : ℕ) : Prop := j.Prime ∧ (n - j).Prime
  let weight (j : ℕ) : ℝ :=
    ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j)
  have hlog := Real.log_natCast_nonneg n
  have hΛ (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : ArithmeticFunction.vonMangoldt j ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hj) (Nat.cast_le.mpr hjn))
  have hsubset : I.filter both ⊆ (Icc 1 n).filter both := by
    apply filter_subset_filter
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨h₁, by omega⟩
  have hprime : ∑ j ∈ I.filter both, weight j ≤ (primePairs n : ℝ) * Real.log n ^ 2 := calc
    _ ≤ ∑ _j ∈ I.filter both, Real.log n ^ 2 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      rw [pow_two]
      exact mul_le_mul (hΛ j (by omega) (by omega)) (hΛ (n - j) (by omega) (by omega))
        ArithmeticFunction.vonMangoldt_nonneg hlog
    _ = ((I.filter both).card : ℝ) * Real.log n ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsubset)) (sq_nonneg _)
  have hnonprime : ∑ j ∈ I.filter (fun j => ¬both j), weight j ≤ 4 * Real.sqrt n * Real.log n ^ 2 := by
    apply Exc.pair_sum_le hn (I.filter (fun j => ¬both j)) (fun j => n - j)
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      omega
    · intro j hj k hk hjk
      have hj' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hj)).1).2
      have hk' := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hk)).1).2
      change n - j = n - k at hjk
      omega
    · exact fun j hj => (mem_filter.mp hj).2
  calc
    goldbachR n = (∑ j ∈ I.filter both, weight j) + ∑ j ∈ I.filter (fun j => ¬both j), weight j :=
      (sum_filter_add_sum_filter_not I both weight).symm
    _ ≤ _ := add_le_add hprime hnonprime

private lemma prime_power_tail {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (hnY : n ≤ Y X)
    (hbudget : 32 * L X ^ 2 ≤ x X ^ (1 / 2 : ℝ)) :
    4 * Real.sqrt n * Real.log n ^ 2 ≤ x X / 4 := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hroot : Real.sqrt n ≤ 2 * Real.sqrt (x X) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hnY)).trans (PowerSavingGap.sqrt_Y_le X)
  have hn₂ : (n : ℝ) ≤ 2 * x X := by rw [← PowerSavingGap.cast_Y]; exact_mod_cast hnY
  have hlog : Real.log n ≤ L X := by
    have h := PowerSavingShell.one_add_log_le_L hn hn₂
    linarith only [h]
  have hprod : (32 * L X ^ 2) * Real.sqrt (x X) ≤ x X := calc
    _ = (32 * L X ^ 2) * x X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ ≤ x X ^ (1 : ℝ) := scaled_rpow_le hx (by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact hbudget)
    _ = _ := Real.rpow_one _
  calc
    _ ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by gcongr
    _ ≤ _ := by nlinarith only [hprod]

end GeneralTargets

/-- Under Dirichlet GRH, all but `O(X^θ)` of the even numbers in `[X, 2X]` have
at least `n / (4 * log n ^ 2)` ordered representations as a sum of two primes. -/
theorem goldbach_many_representations_third (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : 1 / 3 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n =>
        Even n ∧ (primePairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨loss, hloss, C, hC, herror⟩ := goldbach_asymptotic_third H θ hθ
  obtain ⟨Xa, _, ha⟩ := ps_log_budget_of 4 loss 0 hloss
  obtain ⟨Xb, _, hb⟩ := ps_log_budget_of 32 (1 / 2) 2 (by norm_num)
  obtain ⟨Xc, _, hc⟩ := ps_log_budget_of 2 (1 / 3) 0 (by norm_num)
  let B (X : ℕ) := (Icc X (2 * X)).filter fun n =>
    Even n ∧ (primePairs n : ℝ) < (n : ℝ) / (4 * Real.log n ^ 2)
  apply dyadic_bound_of_eventually (B := B) (X₁ := max Xa (max Xb Xc))
    (fun _ => filter_subset _ _) (by linarith only [hθ]) hC
  intro X hX hlarge
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hsaving : x X ^ (1 - loss) ≤ x X / 4 := by
    have hscale : 4 * x X ^ (1 - loss) ≤ x X ^ (1 : ℝ) := by
      apply scaled_rpow_le hx
      rw [show 1 - (1 - loss) = loss by ring]
      simpa using ha X (by omega)
    rw [Real.rpow_one] at hscale
    linarith only [hscale]
  have hcut : 2 ≤ Q₀ X := Nat.le_floor (by simpa using hc X (by omega))
  have hsub : B X ⊆ (Icc X (2 * X)).filter (fun n =>
      (X : ℝ) ^ (1 - loss) < |goldbachR n - (n : ℝ) * singularTrunc ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ n|) := by
    intro n hn
    obtain ⟨hrange, heven, hsmall⟩ := mem_filter.mp hn
    have hnX := (mem_Icc.mp hrange).1
    have hnY : n ≤ Y X := (mem_Icc.mp hrange).2
    have hn₀ : 0 < n := by omega
    have hnX' : x X ≤ (n : ℝ) := Nat.cast_le.mpr hnX
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    refine mem_filter.mpr ⟨hrange, ?_⟩
    by_contra! hgood
    change |goldbachR n - (n : ℝ) * singularTrunc (Q₀ X) n| ≤ x X ^ (1 - loss) at hgood
    have hsing := mul_le_mul_of_nonneg_left (singularTrunc_ge_one hcut heven hn₀) hnpos.le
    have hlower : 3 / 4 * (n : ℝ) ≤ goldbachR n := by
      linarith only [(abs_le.mp hgood).1, hsing, hsaving, hnX']
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsmall' := (lt_div_iff₀ (show 0 < 4 * Real.log (n : ℝ) ^ 2 by positivity)).mp hsmall
    have htail := prime_power_tail hX hn₀ hnY (by simpa using hb X (by omega))
    have hupper : goldbachR n < (n : ℝ) / 2 := by
      nlinarith only [goldbachR_le_primePairs hn₀, hsmall', htail, hnX']
    linarith only [hlower, hupper, hnpos]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (herror X hX)

end Goldbach
