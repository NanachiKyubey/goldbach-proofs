import MellinRichWindows
import MellinZetaStrip

namespace Goldbach

open Finset Filter GoldbachBridge.GRHTransfer
open scoped Classical

private theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))

private theorem window_log_square_le {x : ℝ} (hx : 4 ≤ x) :
    (1 + Real.log (4 * x)) ^ 2 ≤ 9 * Real.log x ^ 2 := by
  have hlog : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsum : 1 + Real.log (4 * x) ≤ 3 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith : x ≠ 0)]
    linarith only [one_le_log_four, hlog]
  have hnonneg : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  calc (1 + Real.log (4 * x)) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hnonneg]) hsum 2
    _ = 9 * Real.log x ^ 2 := by ring

private theorem eventually_window_width_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, A * (1 + Real.log (4 * (X : ℝ))) ^ 2 ≤ (X : ℝ) := by
  have hsmall : ∀ᶠ t : ℝ in atTop, ‖Real.log t ^ 2‖ ≤ (1 / (9 * A)) * ‖t‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (4 : ℕ)]
    with X hX hX4
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg X)] at hX
  calc A * (1 + Real.log (4 * (X : ℝ))) ^ 2 ≤ A * (9 * Real.log (X : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (window_log_square_le (by exact_mod_cast hX4)) hA.le
    _ = (9 * A) * Real.log (X : ℝ) ^ 2 := by ring
    _ ≤ (9 * A) * ((1 / (9 * A)) * (X : ℝ)) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = X := by field_simp

/-- Under the Riemann hypothesis for Dirichlet L-functions, every interval
`(x, x + C * (log x)^2]` with sufficiently large real `x` contains at least
`c * (log x)^2` distinct even sums of two primes, for fixed `C, c > 0`. -/
theorem goldbach_window_positive_proportion (H : DirichletLZerosOnLine) :
    ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
      c * Real.log x ^ 2 ≤ (((Ioc ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).filter fun n =>
        Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n).card : ℝ) := by
  obtain ⟨A, hA, hmean⟩ := mellin_log_square_prime_pair_mean (mellin_strip_from_dirichlet H)
  obtain ⟨κ, b, hκ, hb, hdensity⟩ :=
    mellin_goldbach_density_of_mean mellin_pair_mean_constant_pos
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (hmean.and (hdensity.and ((eventually_window_width_le A hApos).and
      (eventually_ge_atTop (4 : ℕ)))))
  refine ⟨9 * A + 1, κ, x₀, by positivity, hκ, fun x hx => ?_⟩
  let X := ⌊x⌋₊
  obtain ⟨hmeanX, hdensityX, hfit, hX4⟩ := hx₀ X (Nat.le_floor hx)
  have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hXpos : 0 < (X : ℝ) := by linarith only [hX4r]
  have hXx : (X : ℝ) ≤ x := Nat.floor_le ((Nat.cast_nonneg x₀).trans hx)
  have hxX : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogX : 1 ≤ Real.log (X : ℝ) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hX4r)
  have hlog_mono : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log hXpos hXx
  have hlog1 : 1 ≤ Real.log x := hlogX.trans hlog_mono
  have hlog_upper : Real.log x ≤ 1 + Real.log (4 * (X : ℝ)) := by
    have hlog := Real.log_le_log (hXpos.trans_le hXx)
      (show x ≤ 4 * (X : ℝ) by linarith only [hxX, hX4r])
    linarith only [hlog]

  let h := ⌈A * (1 + Real.log (4 * (X : ℝ))) ^ 2⌉₊
  have hwide : A * (1 + Real.log (4 * (X : ℝ))) ^ 2 ≤ (h : ℝ) := Nat.le_ceil _
  have hhX : h ≤ X := Nat.ceil_le.mpr hfit
  have hbase : (1 + Real.log (4 * (X : ℝ))) ^ 2 ≤ (h : ℝ) :=
    (le_mul_of_one_le_left (sq_nonneg _) hA).trans hwide
  have hwindow_lower : Real.log x ^ 2 ≤ (h : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans hlog1) hlog_upper 2).trans hbase
  have hwindow_upper : (h : ℝ) ≤ (9 * A + 1) * Real.log x ^ 2 := calc
    (h : ℝ) ≤ A * (1 + Real.log (4 * (X : ℝ))) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hApos.le (sq_nonneg _))).le
    _ ≤ A * (9 * Real.log x ^ 2) + Real.log x ^ 2 := by
      apply add_le_add _ (one_le_pow₀ hlog1)
      apply mul_le_mul_of_nonneg_left _ hApos.le
      exact (window_log_square_le hX4r).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hlogX) hlog_mono 2) (by norm_num))
    _ = (9 * A + 1) * Real.log x ^ 2 := by ring
  have hright : X + h ≤ ⌊x + (9 * A + 1) * Real.log x ^ 2⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_add] using add_le_add hXx hwindow_upper

  have hcount := hdensityX h hbase hhX (hmeanX h hwide hhX)
  have hthreshold : 0 < b * (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
    div_pos (mul_pos hb hXpos) (sq_pos_of_pos (zero_lt_one.trans_le hlogX))
  refine (mul_le_mul_of_nonneg_left hwindow_lower hκ.le).trans (hcount.trans ?_)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hXn, hnh, heven, hpairs⟩ := mellin_mem_multiplicity_targets.mp hn
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.cast_pos.mp (hthreshold.trans_le hpairs))
  obtain ⟨hpp, hqp, _, _, hsum⟩ := mellin_central_pair_spec hXn.le hp
  exact mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hXn, hnh.trans hright⟩, heven, p, n - p, hpp, hqp, hsum⟩

end Goldbach
