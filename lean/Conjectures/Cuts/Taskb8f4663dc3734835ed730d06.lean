import Mathlib

open Filter Finset
open scoped Topology

-- An odd difference forces the smaller member of a prime pair to be two.
-- The Euler product is positive by the summable logarithm criterion.

theorem Conjectures.Cuts.Taskb8f4663dc3734835ed730d06 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x4.sqrt < x5 → x5 < x4 → ¬Even x5 → ↑{x11 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x11 ∧ x11 + x5 ≤ x4 ∧ Nat.Prime (x11 + x5)}.card ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x11 : ℕ), if Nat.Prime x11 ∧ (2 : ℕ) < x11 then (1 : ℝ) - (1 : ℝ) / (↑x11 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ↑x4 * ∏ x11 ∈ x5.primeFactors with (2 : ℕ) < x11, (↑x11 - (1 : ℝ)) / (↑x11 - (2 : ℝ))) / Real.log ↑x4 ^ (2 : ℕ)) := by
  intro ε hε
  let loss (p : ℕ) : ℝ :=
    if p.Prime ∧ 2 < p then -(1 / ((p : ℝ) - 1)^2) else 0
  let C : ℝ := ∏' p : ℕ, (1 + loss p)
  have hterm (p : ℕ) : 0 < 1 + loss p := by
    dsimp [loss]
    split_ifs with hp
    · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      have hsq : 1 < ((p : ℝ)-1)^2 := by nlinarith [sq_nonneg ((p : ℝ)-3)]
      have h := (div_lt_one (show (0 : ℝ) < ((p : ℝ)-1)^2 by positivity)).mpr hsq
      linarith
    · norm_num
  have hsum : Summable loss := by
    have hs : Summable (fun p : ℕ => (4 : ℝ) / (p : ℝ)^2) := by
      simpa only [div_eq_mul_inv] using
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
    refine hs.of_norm_bounded (fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p.Prime ∧ 2 < p
    · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hm : (p : ℝ)/2 ≤ (p : ℝ)-1 := by linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)/2) hm 2
      simp only [loss, ite_eq_left hp, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((p : ℝ)-1)^2)]
      apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)).mpr
      nlinarith only [hsq]
    · simp only [loss, ite_eq_right hp, abs_zero]
      positivity
  have hC : 0 < C := by
    dsimp only [C]
    rw [← Real.rexp_tsum_eq_tprod hterm (Real.summable_log_one_add_of_summable hsum)]
    positivity
  have hprod :
      (∏' p : ℕ, if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ)-1)^2 else 1) = C := by
    unfold C
    apply tprod_congr
    intro p
    by_cases hp : p.Prime ∧ 2 < p <;> simp [loss, hp, sub_eq_add_neg]
  let K : ℝ := ((283/50 : ℝ) + ε) * C
  have hK : 0 < K := by dsimp [K]; positivity
  have hevent : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ Real.sqrt K * ‖(n : ℝ)^(1/2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).bound (Real.sqrt_pos.2 hK))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  refine ⟨max T 2, ?_⟩
  intro n h hn hh _ _ ho
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hbound := hT n ((le_max_left _ _).trans hn)
  rw [Real.norm_eq_abs, abs_of_pos hlog, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hbound
  have hsquare := pow_le_pow_left₀ hlog.le hbound 2
  rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (by positivity)] at hsquare
  let good := (Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ n ∧ Nat.Prime (p+h))
  have hg : good ⊆ {2} := by
    intro p hp
    obtain ⟨hp', _, hph⟩ := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_singleton]
    rcases hp'.eq_two_or_odd' with h2 | hopp
    · exact h2
    · have heven := hopp.add_odd (Nat.not_even_iff_odd.mp ho)
      rcases hph.eq_two_or_odd' with h2 | hodd
      · have := hp'.two_le
        omega
      · exact ((Nat.not_even_iff_odd.mpr hodd) heven).elim
  have hcard : good.card ≤ 1 := by simpa using Finset.card_le_card hg
  let localFactor : ℝ := ∏ p ∈ h.primeFactors with 2 < p, ((p : ℝ)-1)/((p : ℝ)-2)
  have hfac : 1 ≤ localFactor := by
    dsimp only [localFactor]
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply (le_div_iff₀ (sub_pos.mpr hp')).mpr
    linarith
  change (good.card : ℝ) ≤
    (((283/50 : ℝ)+ε) * (∏' p : ℕ, if p.Prime ∧ 2<p then (1 : ℝ)-1/((p:ℝ)-1)^2 else 1) *
      (n : ℝ) * localFactor) / Real.log (n : ℝ)^2
  rw [hprod]
  change (good.card : ℝ) ≤ K * (n : ℝ) * localFactor / Real.log (n : ℝ)^2
  calc
    (good.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    _ ≤ K * (n : ℝ) * localFactor / Real.log (n : ℝ)^2 := (le_div_iff₀ (by positivity)).mpr <| by
      rw [one_mul]
      exact hsquare.trans (le_mul_of_one_le_right (by positivity) hfac)
