import Mathlib
import Conjectures.Goldbach.MixedB13ShortEvenMean

/- The high and low projection bounds come from pipa12344's proof of
L-goldbach-mixed-b13-short-even-mean, incorporating Qmhou's work in PR 4211.
Here the arc mask is held fixed before applying those projection bounds. -/

open Finset Filter Topology MeasureTheory GoldbachTransitionSquare TypeTwoDiagonal
open B13LocalProjection B13LowSectors B13ShortFreeze B13LeftOverlap B13WindowBudgets B13ExactProof

noncomputable section

private def fixedCoefficient (n m : ℕ) : ℂ :=
  coefficient (deep n) (fun t => frozenSpectrum n false n t * frozenSpectrum n true n t) m

private theorem fixedCoefficient_partition (n M R j : ℕ) :
    let f := fun t => frozenSpectrum n false n t * frozenSpectrum n true n t
    fixedCoefficient n (n + 2 * j) =
      movingCoefficient ((highRegion M R n).indicator f) (fun _ => 0) n (2 * j) +
        ∑ i ∈ shellIndices R,
          movingCoefficient ((lowRegion M R n i).indicator f) (fun _ => 0) n (2 * j) := by
  intro f
  have hf : Integrable f unitMeasure := continuous_unit_integrable
    ((frozenSpectrum_continuous ..).mul (frozenSpectrum_continuous ..))
  have hrestrict : fixedCoefficient n (n + 2 * j) =
      movingCoefficient ((supportAt n).indicator f) (fun _ => 0) n (2 * j) := by
    unfold fixedCoefficient coefficient movingCoefficient
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht
    by_cases hd : t ∈ deep n
    · have hm : t ∈ supportAt n := ⟨hd, ht⟩
      simp [f, hd, hm]
    · have hm : t ∉ supportAt n := fun h => hd h.1
      simp [hd, hm]
  rw [hrestrict]
  have hpartition : (supportAt n).indicator f =
      fun t => (highRegion M R n).indicator f t +
        ∑ i ∈ shellIndices R, (lowRegion M R n i).indicator f t :=
    funext (fun t => (sector_partition M R n f t).symm)
  rw [hpartition, movingCoefficient_add
    (hf.indicator (highRegion_measurable ..))
    (integrable_finsetSum _ (fun i _ => hf.indicator (lowRegion_measurable ..))) measurable_const,
    movingCoefficient_sum _ _ (fun i _ => hf.indicator (lowRegion_measurable ..)) measurable_const]

private theorem fixed_window_energy : ∃ C : ℝ, 0 < C ∧ ∀ n H : ℕ,
    2 ^ 64 ≤ n → 0 < n → n ≤ H ^ 2 → H ≤ n →
    (∑ j ∈ Icc 0 H, ‖fixedCoefficient n (n + 2 * j)‖ ^ 2) ≤
      C * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ) := by
  obtain ⟨D, hD, left⟩ := left_regions_mass
  obtain ⟨E, hE, globalMass⟩ := frozenSpectrum_energy_eta
  obtain ⟨K, hK, right⟩ := B13SpectrumBounds.right_on_low_deep
  obtain ⟨P, hP, factor⟩ := projection_factor_payable
  obtain ⟨Q, hQ, counter⟩ := shell_count_sq_payable
  let Ch := (2 * D) * E * P
  let Cl := (K * Real.sqrt (4 * E)) * (K * Real.sqrt D) * P
  have hCh : 0 < Ch := by unfold Ch; positivity
  have hCl : 0 ≤ Cl := by unfold Cl; positivity
  refine ⟨2 * (Ch + Q * Cl), by positivity, ?_⟩
  intro n H hnLarge hn hsqrt hHn
  let M := 4 * H
  let R := localOverlapRadius n
  let S := (Icc 0 H).image (fun j => 2 * j)
  let A := frozenSpectrum n false n
  let B := frozenSpectrum n true n
  let F (t : ℝ) := A t * B t
  let threshold : ℝ → ℕ := fun _ => 0
  have hthreshold : Measurable threshold := measurable_const
  have hH0 : 0 < H := by
    by_contra! h
    have hzero : H = 0 := by omega
    simp [hzero] at hsqrt
    omega
  have hMr : (M : ℝ) = 4 * (H : ℝ) := by simp [M]
  have hM : 0 < M := by unfold M; positivity
  have hn3 : n ≤ 3 * n := by omega
  have hn5 : n ≤ 5 * n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot := half_width_ge_sqrt hsqrt
  have grid : 4 * Real.sqrt (n : ℝ) ≤ M := by rw [hMr]; gcongr
  obtain ⟨hR, hRn, hRpow, hpowR⟩ := rationalCutoff_facts hn
  have hRgamma : (n : ℝ) ^ gamma / 2 ≤ (R : ℝ) := by unfold gamma; linarith
  obtain ⟨k, hk1, hk2⟩ := choose_power_padding hH0
  have hS : S ⊆ range (2 ^ k) := even_sample_offsets_subset hk1
  let high j := movingCoefficient ((highRegion M R n).indicator F) threshold n j
  let lows i j := movingCoefficient ((lowRegion M R n i).indicator F) threshold n j
  have hAcont : Continuous A := frozenSpectrum_continuous ..
  have hBcont : Continuous B := frozenSpectrum_continuous ..
  obtain ⟨hLeftHigh, hLeftLow⟩ := left n n n M n hnLarge le_rfl le_rfl hn3 grid
  have hAMass : (∫ t, ‖A t‖ ^ 2 ∂unitMeasure) ≤ E * (n : ℝ) ^ (1 + eta) := by
    simpa only [A, mass, Set.indicator_univ, eta] using globalMass n n hn hn hn5 false n
  have hBMass : (∫ t, ‖B t‖ ^ 2 ∂unitMeasure) ≤ E * (n : ℝ) ^ (1 + eta) := by
    simpa only [B, mass, Set.indicator_univ, eta] using globalMass n n hn hn hn5 true n
  let cost := 4 * ((k : ℝ) + 1) ^ 2 * (6 * (M : ℝ) + 12 * (1 + 2 * Real.pi * (2 ^ k : ℕ)))
  have hCost : cost ≤ P * (H : ℝ) * (n : ℝ) ^ eta := by
    simpa only [cost, hMr] using factor n H k hH0 hHn (hk2.trans (by omega))
  have hCostM : cost ≤ P * (M : ℝ) * (n : ℝ) ^ eta := hCost.trans (by rw [hMr]; gcongr; linarith)
  have hhigh : (∑ j ∈ S, ‖high j‖ ^ 2) ≤ Ch * (H : ℝ) * (n : ℝ) ^ (2 - gamma + 3 * eta) :=
    B13HighProjection.high_moving_energy_of_radius hM n k (highRegion_measurable ..)
      A B hAcont hBcont threshold hthreshold S hS hnr hD.le hE.le hRgamma hLeftHigh hBMass hCost
  have grid' : 4 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ M := by rwa [← Real.sqrt_eq_rpow]
  have hlow (i : ℕ) (_ : i ∈ shellIndices R) :
      (∑ j ∈ S, ‖lows i j‖ ^ 2) ≤ Cl * (n : ℝ) ^ (2 * beta + 1 + 4 * eta + gamma / 2) := by
    have hsub : lowRegion M R n i ⊆ Set.Ioc 0 1 := fun _ ht => ht.2.2
    have hri : (0 : ℝ) < level R i := by exact_mod_cast positive_level hR i
    have hcap : (level R i : ℝ) ≤ 1 * (n : ℝ) ^ gamma := by
      rw [one_mul, gamma]
      exact (by exact_mod_cast min_le_left R (2 ^ i) : (level R i : ℝ) ≤ R).trans hRpow
    have hpoint t (ht : t ∈ lowRegion M R n i) : ‖B t‖ ≤ K * (n : ℝ) ^ (beta + eta) := by
      have hel : t ∈ low M R := low_mono (min_le_left R (2 ^ i)) (shell_subset _ _ _ ht.1)
      simpa only [B, beta, eta] using right n n n n M R hn le_rfl le_rfl hn3 le_rfl hn5 grid' hRpow t
        ⟨hel, ht.2.1⟩
    have h := B13LowProjection.low_sector_projection n M n k hn hM A B hAcont hBcont
      (lowRegion M R n i) (lowRegion_measurable ..) hsub threshold hthreshold S hS
      (level R i : ℝ) 1 E D K P hri (by norm_num) hE.le hD.le hK.le hP.le
      hcap (region_volume hM) hAMass (hLeftLow i) hpoint hCostM
    simpa only [lows, F, Cl, Real.sqrt_one, mul_one] using h
  have hcard : ((shellIndices R).card : ℝ) ^ 2 ≤ Q * (n : ℝ) ^ eta := by
    apply counter n R _ hn hR (hRn.trans (by omega))
    simp [shellIndices]
  have bound := final_energy_budget S (shellIndices R) high lows hn1 hroot hCh.le hCl hQ.le hcard hhigh hlow
  have hEq : (∑ j ∈ Icc 0 H, ‖fixedCoefficient n (n + 2 * j)‖ ^ 2) =
      ∑ j ∈ S, ‖high j + ∑ i ∈ shellIndices R, lows i j‖ ^ 2 := by
    unfold S
    rw [sum_even_sample_offsets]
    apply sum_congr rfl
    intro j _
    rw [fixedCoefficient_partition n M R j]
  rw [hEq]
  apply bound.trans
  have hExp : (2 : ℝ) - delta = 1011 / 512 := by norm_num [delta]
  rw [hExp]
  gcongr
  linarith

private theorem fixed_short_mean (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T,
      (∑ j ∈ range (n.sqrt + 1), (‖fixedCoefficient n (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ 2) /
        ((n.sqrt + 1 : ℕ) : ℝ) ≤ ε := by
  obtain ⟨C, hC, hEnergy⟩ := fixed_window_energy
  have hlim : Tendsto (fun n : ℕ => (2 * C) * (n : ℝ) ^ (-(13 / 512 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 512)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * C)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_le_const hε)
  refine ⟨max T (2 ^ 64), ?_⟩
  intro n hn
  have hnLarge := (le_max_right _ _).trans hn
  have hn0 : 0 < n := (by decide : 0 < (2 ^ 64 : ℕ)).trans_le hnLarge
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let H := B13ArithmeticShortWindowCover.sqrtSamples n - 1
  obtain ⟨hsqrt, hHn⟩ := B13ArithmeticShortWindowCover.sqrtSamples_half_width n hn0
  have hFloor : n.sqrt ≤ H :=
    (Nat.sqrt_le_sqrt (show n ≤ H ^ 2 from hsqrt)).trans_eq (by simp)
  have hLength : (H : ℝ) + 1 ≤ 2 * ((n.sqrt + 1 : ℕ) : ℝ) := by
    have hH : H ≤ n.sqrt + 1 := by
      have hmono := Nat.sqrt_le_sqrt (Nat.sub_le n 1)
      unfold H B13ArithmeticShortWindowCover.sqrtSamples
      omega
    exact_mod_cast (show H + 1 ≤ 2 * (n.sqrt + 1) by omega)
  have hwin : range (n.sqrt + 1) ⊆ Icc 0 H := fun j hj =>
    mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_of_lt_succ (mem_range.mp hj)).trans hFloor⟩
  have hnorm j : (‖fixedCoefficient n (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ 2 ≤
      ‖fixedCoefficient n (n + 2 * j)‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hnR)
      (pow_le_pow_left₀ hnR.le (by exact_mod_cast (show n ≤ n + 2 * j by omega)) 2)
  have hsum : (∑ j ∈ range (n.sqrt + 1), (‖fixedCoefficient n (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ 2) ≤
      C * ((H : ℝ) + 1) * (n : ℝ) ^ (1011 / 512 : ℝ) / (n : ℝ) ^ 2 := by
    refine (sum_le_sum (fun j _ => hnorm j)).trans ?_
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact (sum_le_sum_of_subset_of_nonneg hwin (fun j _ _ => sq_nonneg _)).trans
      (hEnergy n H hnLarge hn0 hsqrt hHn)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((n.sqrt + 1 : ℕ) : ℝ))).mpr
  refine hsum.trans ?_
  have hnExp : (n : ℝ) ^ (1011 / 512 : ℝ) / (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (-(13 / 512 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hnR]
    norm_num
  calc
    _ = C * ((H : ℝ) + 1) * (n : ℝ) ^ (-(13 / 512 : ℝ)) := by rw [mul_div_assoc, hnExp]
    _ ≤ C * (2 * ((n.sqrt + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(13 / 512 : ℝ)) := by gcongr
    _ = ((2 * C) * (n : ℝ) ^ (-(13 / 512 : ℝ))) * ((n.sqrt + 1 : ℕ) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT n ((le_max_left _ _).trans hn)) (by positivity)

private def taskWeight (n m : ℕ) : ℝ :=
    have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
    have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
    have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
    have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
    have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
    have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => ‖∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x10 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x10 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x10 * x3 (-(↑x8 : ℝ) * x10)) x9‖ / (↑x8 : ℝ);
    x7 n m

private theorem taskWeight_eq (n m : ℕ) :
    taskWeight n m = ‖fixedCoefficient n m‖ / (m : ℝ) := by
  unfold taskWeight fixedCoefficient coefficient
  dsimp only
  rw [frozenSpectrum_eq le_rfl false, frozenSpectrum_eq le_rfl true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  unfold fourierSum band lowMoebiusWeight deep wide cutoffU cutoffL cutoffB topCutoff
    GoldbachTransitionSquare.phase TypeTwoDiagonal.phase
  rw [intervalIntegral.integral_of_le zero_le_one, unitMeasure]

theorem Conjectures.Cuts.Taskd67ea78780998959b43ccfc9 :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
    have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
    have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
    have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
    have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
    have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => ‖∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x10 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x10 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x10 * x3 (-(↑x8 : ℝ) * x10)) x9‖ / (↑x8 : ℝ);
    ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → Even x11 → (∑ x14 ∈ Finset.range (x11.sqrt + (1 : ℕ)), x7 x11 (x11 + (2 : ℕ) * x14) ^ (2 : ℕ)) / (↑(x11.sqrt + (1 : ℕ)) : ℝ) ≤ x8) := by
  dsimp only
  intro ε hε
  obtain ⟨T, h⟩ := fixed_short_mean ε hε
  refine ⟨T, ?_⟩
  intro n hn _
  change (∑ j ∈ range (n.sqrt + 1), (taskWeight n (n + 2 * j)) ^ 2) /
    ((n.sqrt + 1 : ℕ) : ℝ) ≤ ε
  simpa only [taskWeight_eq] using h n hn

end
