import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

-- child 1 en: On square blocks, bound the sum of deterministic Bernoulli Laplace products using candidate primes from k through half of k squared, for all sufficiently large intensities.
-- child 1 zh: 在平方块内只使用从 k 到 k 平方一半的候选素数。对所有充分大的抽样强度，估计各目标的确定性伯努利拉普拉斯乘积之和。
-- child 2 en: At arbitrarily large intensities, bound the centered absolute moments of the truncated block sum at twice the next binary logarithm of k, on the block decay scale.
-- child 2 zh: 对任意给定的正强度下限，选一个不低于它的固定强度，在平方块衰减尺度上控制截断总和的中心绝对矩，矩阶为 k 的二进制对数下取整加一后乘二。

set_option maxHeartbeats 1200000 in
theorem Conjectures.Cuts.Cut994b567c3db89c665d544da3
    (laplace : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      let w := fun p : ℕ => Set.projIcc (0 : ℝ) 1 zero_le_one
        (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))
      let W := (Finset.Ioc (k^2) ((k+1)^2)).filter Even
      let T := fun n : ℕ => (Finset.Icc k (k^2/2)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      (∑ n ∈ W, ∏ p ∈ T n, (1 - (1 - Real.exp (-1)) * (w p : ℝ))) ≤
        A * ((2 * (k : ℝ) + 1) / (Real.log (↑(k^2) : ℝ))^3))
    (moment : ∀ K₀ : ℝ, 0 < K₀ → ∃ K : ℝ, K₀ ≤ K ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      let P := Measure.infinitePi fun p : ℕ => bernoulliMeasure true false
        (Set.projIcc (0 : ℝ) 1 zero_le_one
          (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ)))
      let Z := fun u : ℕ → Bool =>
        ∑ n ∈ (Finset.Ioc (k^2) ((k+1)^2)).filter Even,
          Real.exp (-(((Finset.Icc k (k^2/2)).filter
            (fun p => (Nat.Prime p ∧ Nat.Prime (n-p)) ∧ u p = true)).card : ℝ))
      let m := 2 * (Nat.log 2 k + 1)
      (∫ u, |Z u - (∫ v, Z v ∂P)|^m ∂P) ≤
        (D * ((2 * (k : ℝ) + 1) / (Real.log (↑(k^2) : ℝ))^3))^m) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ᵐ (x2 : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi fun (x2 : ℕ) => ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x1 * Real.log ↑x2 * Real.log (Real.log ↑x2) / ↑x2)),       ∃ (x3 : ℝ),         (0 : ℝ) < x3 ∧           ∃ (x4 : ℕ),             ∀ (x5 : ℕ),               x4 ≤ x5 →                 have x7 : ℕ → ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.Icc (1 : ℕ) x7 | (Nat.Prime x8 ∧ x2 x8 = Bool.true) ∧ Nat.Prime (x7 - x8)}.card;                 ∑ x8 ∈ Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)) with Even x8, Real.exp (-↑(x7 x8)) ≤ x3 * ((2 : ℝ) * ↑x5 + (1 : ℝ)) / Real.log ↑(x5 ^ (2 : ℕ)) ^ (3 : ℕ)) := by
  classical
  obtain ⟨K₀, hK₀, hLaplace⟩ := laplace
  obtain ⟨K, hK, D, hD, hMoment⟩ := moment K₀ hK₀
  obtain ⟨A, hA, hLaplace⟩ := hLaplace K hK
  let w := fun p : ℕ => Set.projIcc (0 : ℝ) 1 zero_le_one
    (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))
  let μ := fun p => bernoulliMeasure true false (w p)
  let P := Measure.infinitePi μ
  let W := fun k : ℕ => (Finset.Ioc (k^2) ((k+1)^2)).filter Even
  let T := fun k n : ℕ => (Finset.Icc k (k^2/2)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
  let z := fun k n (u : ℕ → Bool) =>
    Real.exp (-(((T k n).filter (fun p => u p = true)).card : ℝ))
  let Z := fun k (u : ℕ → Bool) => ∑ n ∈ W k, z k n u
  let mean := fun k => ∫ u, Z k u ∂P
  let b := fun k : ℕ => (2 * (k : ℝ) + 1) / (Real.log (↑(k^2) : ℝ))^3
  let m := fun k : ℕ => 2 * (Nat.log 2 k + 1)
  let g := fun v : Bool => if v = true then Real.exp (-1) else 1
  have hg : Measurable g := measurable_of_countable _
  have hfactor (k n : ℕ) (u : ℕ → Bool) : z k n u = ∏ p ∈ T k n, g (u p) := by
    have hcount : (((T k n).filter (fun p => u p = true)).card : ℝ) =
        ∑ p ∈ T k n, if u p = true then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    change Real.exp (-(((T k n).filter (fun p => u p = true)).card : ℝ)) = _
    rw [hcount, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : u p = true <;> simp [g, hp]
  have hzMeas (k n : ℕ) : Measurable (z k n) := by
    have heq : z k n = fun u => ∏ p ∈ T k n, g (u p) := funext (hfactor k n)
    rw [heq]
    exact Finset.measurable_fun_prod _ (fun p _ => hg.comp (measurable_pi_apply p))
  have hzPos (k n : ℕ) (u : ℕ → Bool) : 0 ≤ z k n u := (Real.exp_pos _).le
  have hzBound (k n : ℕ) (u : ℕ → Bool) : z k n u ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hzInt (k n : ℕ) : Integrable (z k n) P := by
    apply Integrable.of_bound (C := 1) (hzMeas k n).aestronglyMeasurable
    exact ae_of_all _ (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hzPos k n u)]
      exact hzBound k n u)
  have hZMeas (k : ℕ) : Measurable (Z k) :=
    Finset.measurable_fun_sum _ (fun n _ => hzMeas k n)
  have hZPos (k : ℕ) (u : ℕ → Bool) : 0 ≤ Z k u :=
    Finset.sum_nonneg (fun n _ => hzPos k n u)
  have hZBound (k : ℕ) (u : ℕ → Bool) : Z k u ≤ ((W k).card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := W k) (fun n _ => hzBound k n u))
  have hMarginal (p : ℕ) : (∫ u, g (u p) ∂P) =
      1 - (1 - Real.exp (-1)) * (w p : ℝ) := by
    change (∫ u, g ((fun v : ℕ → Bool => v p) u) ∂Measure.infinitePi μ) = _
    rw [← integral_map (measurable_pi_apply p).aemeasurable hg.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    change (∫ v, g v ∂bernoulliMeasure true false (w p)) = _
    rw [integral_bernoulliMeasure]
    simp [g]
    ring
  have hExpectedPenalty (k n : ℕ) : (∫ u, z k n u ∂P) =
      ∏ p ∈ T k n, (1 - (1 - Real.exp (-1)) * (w p : ℝ)) := by
    let S := T k n
    have hind := (iIndepFun_infinitePi (P := μ) (fun _ => hg)).precomp
      (Subtype.val_injective (p := fun p => p ∈ S))
    calc
      _ = ∫ u, ∏ p : S, g (u p) ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ (fun u => (hfactor k n u).trans
          (Finset.prod_coe_sort S (fun p => g (u p))).symm)
      _ = ∏ p : S, ∫ u, g (u p) ∂P := hind.integral_fun_prod_eq_prod_integral
        (fun p => (hg.comp (measurable_pi_apply p.val)).aestronglyMeasurable)
      _ = _ := by
        simp only [hMarginal]
        exact Finset.prod_coe_sort (T k n)
          (fun p => 1 - (1 - Real.exp (-1)) * (w p : ℝ))
  have hMeanFormula (k : ℕ) : mean k =
      ∑ n ∈ W k, ∏ p ∈ T k n, (1 - (1 - Real.exp (-1)) * (w p : ℝ)) := by
    change (∫ u, ∑ n ∈ W k, z k n u ∂P) = _
    rw [integral_finsetSum _ (fun n _ => hzInt k n)]
    exact Finset.sum_congr rfl (fun n _ => hExpectedPenalty k n)
  have hMean : ∀ᶠ k in atTop, mean k ≤ A * b k := by
    filter_upwards [hLaplace] with k hk
    rw [hMeanFormula]
    exact hk
  let F := fun k (u : ℕ → Bool) => |Z k u - mean k| ^ m k
  have hFInt (k : ℕ) : Integrable (F k) P := by
    have hMeas : Measurable (F k) := ((hZMeas k).sub_const _).abs.pow_const _
    apply Integrable.of_bound
      (C := (((W k).card : ℝ) + |mean k|) ^ m k) hMeas.aestronglyMeasurable
    refine ae_of_all _ (fun u => ?_)
    change ‖|Z k u - mean k| ^ m k‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      |Z k u - mean k| ≤ |Z k u - 0| + |0 - mean k| := abs_sub_le _ _ _
      _ = Z k u + |mean k| := by simp [abs_of_nonneg (hZPos k u)]
      _ ≤ _ := add_le_add (hZBound k u) le_rfl
  have hCentered : ∀ᶠ k in atTop, (∫ u, F k u ∂P) ≤ (D * b k) ^ m k := by
    filter_upwards [hMoment] with k hk
    simpa only [F, Z, z, W, T, mean, P, μ, w, b, m, Finset.filter_filter] using hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hMean.and hCentered)
  let bad (k : ℕ) : Set (ℕ → Bool) :=
    if max N 2 ≤ k then {u | (A + 2 * D) * b k < Z k u} else ∅
  have hTail (k : ℕ) : P (bad k) ≤ ENNReal.ofReal (1 / (k : ℝ)^2) := by
    by_cases hk : max N 2 ≤ k
    · have hk₂ : 2 ≤ k := (le_max_right ..).trans hk
      have hkR : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hb : 0 < b k := by
        have hkSq : 1 < k^2 := by nlinarith
        have hl : 0 < Real.log (↑(k^2) : ℝ) := Real.log_pos (by exact_mod_cast hkSq)
        dsimp [b]
        positivity
      have hDb : 0 < D * b k := mul_pos hD hb
      have ht : 0 < 2 * (D * b k) := by positivity
      have hMeanK := (hN k ((le_max_left ..).trans hk)).1
      have hMomentK := (hN k ((le_max_left ..).trans hk)).2
      have hSub : bad k ⊆ {u | (2 * (D * b k)) ^ m k ≤ F k u} := by
        intro u hu
        have hu' : (A + 2 * D) * b k < Z k u := by simpa only [bad, ite_eq_left hk, Set.mem_ofPred_eq] using hu
        have hdiff : 2 * (D * b k) ≤ Z k u - mean k := by nlinarith
        exact pow_le_pow_left₀ ht.le (hdiff.trans (le_abs_self _)) _
      have hMarkov := mul_meas_ge_le_integral_of_nonneg
        (μ := P) (f := F k) (ae_of_all _ (fun u => pow_nonneg (abs_nonneg _) _))
        (hFInt k) ((2 * (D * b k)) ^ m k)
      have hReal : P.real (bad k) ≤ 1 / (k : ℝ)^2 := by
        calc
          _ ≤ (D * b k)^m k / (2 * (D * b k))^m k := by
            apply (le_div_iff₀ (pow_pos ht _)).2
            rw [mul_comm]
            exact ((mul_le_mul_of_nonneg_left (measureReal_mono hSub)
              (pow_nonneg ht.le _)).trans hMarkov).trans hMomentK
          _ = 1 / (2 : ℝ)^m k := by
            rw [mul_pow (2 : ℝ) (D * b k), div_mul_eq_div_div_swap,
              div_self (pow_ne_zero _ hDb.ne')]
          _ ≤ _ := by
            apply one_div_le_one_div_of_le (pow_pos hkR _)
            have hlog : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by
              exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
            change (k : ℝ)^2 ≤ (2 : ℝ)^(2 * (Nat.log 2 k + 1))
            rw [Nat.mul_comm 2, pow_mul]
            exact pow_le_pow_left₀ hkR.le hlog 2
      simpa only [ofReal_measureReal (measure_ne_top P (bad k))] using
        ENNReal.ofReal_le_ofReal hReal
    · simp only [bad, ite_eq_right hk, measure_empty, zero_le]
  have hSeries : (∑' k : ℕ, P (bad k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hTail)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))]
    exact ENNReal.ofReal_ne_top
  refine ⟨K, hK₀.trans_le hK, ?_⟩
  filter_upwards [ae_finite_setOfPred_mem hSeries] with u hu
  obtain ⟨M, hM⟩ := hu.bddAbove
  refine ⟨A + 2 * D, by positivity, max (max N 2) (M + 1), ?_⟩
  intro k hk
  have hkN : max N 2 ≤ k := (le_max_left ..).trans hk
  have hk₂ : 2 ≤ k := (le_max_right ..).trans hkN
  have hGood : Z k u ≤ (A + 2 * D) * b k := by
    by_contra! h
    have hBad : u ∈ bad k := by simpa only [bad, ite_eq_left hkN, Set.mem_ofPred_eq] using h
    have hUpper : k ≤ M := hM hBad
    have hLower : M + 1 ≤ k := (le_max_right ..).trans hk
    omega
  change (∑ n ∈ W k, Real.exp (-(((Finset.Icc 1 n).filter
    (fun p => (Nat.Prime p ∧ u p = true) ∧ Nat.Prime (n-p))).card : ℝ))) ≤ _
  have hTruncate : (∑ n ∈ W k, Real.exp (-(((Finset.Icc 1 n).filter
    (fun p => (Nat.Prime p ∧ u p = true) ∧ Nat.Prime (n-p))).card : ℝ))) ≤ Z k u := by
    apply Finset.sum_le_sum
    intro n hn
    have hkn : k^2 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hSubset : (T k n).filter (fun p => u p = true) ⊆
        (Finset.Icc 1 n).filter (fun p => (Nat.Prime p ∧ u p = true) ∧ Nat.Prime (n-p)) := by
      intro p hp
      obtain ⟨hp, hu⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, hPrime, hComplement⟩ := Finset.mem_filter.mp hp
      obtain ⟨hLow, hHigh⟩ := Finset.mem_Icc.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨hPrime, hu⟩, hComplement⟩
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast Finset.card_le_card hSubset))
  simpa only [b, mul_div_assoc] using hTruncate.trans hGood
