import Mathlib
import Conjectures.Goldbach.DeepPrimeMovingDiagonal

open Filter GoldbachTransitionSquare

private theorem core_envelope {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y)
    (hs : y^2 ≤ x) (hc : y^5 ≤ x^2) :
    x / Real.sqrt y + x^(4/5:ℝ) + Real.sqrt (x*y) ≤ 3*(x/Real.sqrt y) := by
  have hx0 : 0 < x := by linarith
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hroot : Real.sqrt y ≤ x^(1/5:ℝ) := by
    apply (pow_le_pow_iff_left₀ hr.le (Real.rpow_nonneg hx0.le _) (by decide : (10:ℕ) ≠ 0)).mp
    calc
      (Real.sqrt y)^10 = ((Real.sqrt y)^2)^5 := by ring
      _ = y^5 := by rw [Real.sq_sqrt hy.le]
      _ ≤ x^2 := hc
      _ = (x^(1/5:ℝ))^10 := by
        rw [← Real.rpow_mul_natCast hx0.le]
        norm_num
  have hmid : x^(4/5:ℝ) ≤ x/Real.sqrt y := by
    apply (le_div_iff₀ hr).mpr
    calc
      x^(4/5:ℝ) * Real.sqrt y ≤ x^(4/5:ℝ) * x^(1/5:ℝ) :=
        mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx0.le _)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  have hlast : Real.sqrt (x*y) ≤ x/Real.sqrt y := by
    apply (le_div_iff₀ hr).mpr
    calc
      Real.sqrt (x*y) * Real.sqrt y = Real.sqrt (x*y*y) :=
        (Real.sqrt_mul (mul_nonneg hx0.le hy.le) y).symm
      _ ≤ Real.sqrt (x*x) := Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hs hx0.le])
      _ = x := by rw [← sq, Real.sqrt_sq hx0.le]
  linarith

private theorem prime_range_bridge (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ‖∑ m ∈ (Finset.range n).filter Nat.Prime,
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ≤
      ‖fourierSum n ArithmeticFunction.vonMangoldt t‖ +
        2 * Real.sqrt n * Real.log n + Real.log n := by
  classical
  have hend : ‖(GBMoving.w n : ℂ) * phase ((n : ℝ) * t)‖ ≤ Real.log n := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    by_cases hp : n.Prime <;> simp [GBMoving.w, hp, abs_of_nonneg hnlog, hnlog]
  have hdiff : ‖fourierSum n ArithmeticFunction.vonMangoldt t - fourierSum n GBMoving.w t‖ ≤
      2 * Real.sqrt n * Real.log n := by
    simpa only [fourierSum, phase, GBMoving.w, ← Finset.sum_sub_distrib,
      ← sub_mul, ← Complex.ofReal_sub] using GBMoving.mangoldt_pointwise_bridge n (by omega) t
  have hfull := norm_sub_le (fourierSum n ArithmeticFunction.vonMangoldt t)
    (fourierSum n ArithmeticFunction.vonMangoldt t - fourierSum n GBMoving.w t)
  rw [sub_sub_cancel] at hfull
  have htruncate := norm_sub_le (fourierSum n GBMoving.w t)
    ((GBMoving.w n : ℂ) * phase ((n : ℝ) * t))
  have heq : fourierSum n GBMoving.w t - (GBMoving.w n : ℂ) * phase ((n : ℝ) * t) = GBMoving.P n t := by
    simp only [fourierSum, GBMoving.P, Finset.sum_range_succ, add_sub_cancel_right]
  rw [heq] at htruncate
  have hprime : (∑ m ∈ (Finset.range n).filter Nat.Prime,
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) = GBMoving.P n t := by
    rw [Finset.sum_filter]
    unfold GBMoving.P
    apply Finset.sum_congr rfl
    intro m _
    by_cases hp : m.Prime <;> simp [hp, GBMoving.w, phase, ArithmeticFunction.vonMangoldt_apply_prime, mul_assoc]
  rw [hprime]
  linarith only [htruncate, hfull, hdiff, hend]

theorem Conjectures.Cuts.Taskc35ce772e2e8273e327b8eee : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) → x6 ^ (5 : ℕ) ≤ x5 ^ (2 : ℕ) → (↑x5 : ℝ) * x14 ≤ (1 : ℝ) → (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √(↑x6 : ℝ)) := by
  intro S η hη
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogs := ((isLittleO_log_rpow_rpow_atTop (4:ℝ) hη).comp_tendsto ht).bound
    (by norm_num : (0:ℝ) < 1/100000)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound.and hlogs).and
      ((Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1))
  refine ⟨T, ?_⟩
  intro n q hn hn2 a t hq hs ha e _ hc he
  obtain ⟨⟨hv,hl⟩, hL⟩ := hT n hn
  let x : ℝ := n
  let L := Real.log x
  let Z := x / Real.sqrt q
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hx : 0 < x := by linarith
  have hy : 0 < (q:ℝ) := by exact_mod_cast hq
  have hy1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hs' : (q:ℝ)^2 ≤ x := by dsimp [x]; exact_mod_cast hs
  have hc' : (q:ℝ)^5 ≤ x^2 := by dsimp [x]; exact_mod_cast hc
  have hqn : q ≤ n := by nlinarith [sq_nonneg (q:ℤ)]
  have hClose : |t - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hy)).2
    calc
      _ ≤ e*x := mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
      _ ≤ 1 := by simpa only [mul_comm] using he
  have hvq := hv t a q hq (ha.cast.of_isCoprime_of_dvd_left Int.dvd_natAbs_self) hClose hqn
  rw [← GBMoving.sum_vaughan_eq] at hvq
  change ‖fourierSum n ArithmeticFunction.vonMangoldt t‖ ≤
    16200*L^4*(Z + x^(4/5:ℝ) + Real.sqrt (x*q)) at hvq
  have henv := core_envelope hx1 hy hs' hc'
  have hvb := hvq.trans (mul_le_mul_of_nonneg_left henv (by positivity))
  change 1 ≤ L at hL
  change ‖L^(4:ℝ)‖ ≤ 1/100000 * ‖x^η‖ at hl
  have hlog : L^4 ≤ 1/100000*x^η := by
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ L^4),
      abs_of_nonneg (Real.rpow_nonneg hx.le η)] using hl
  have hsr : Real.sqrt x ≤ Z := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hy)).mpr
    calc
      Real.sqrt x * Real.sqrt q ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [x]; exact_mod_cast hqn)) (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx.le
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hZ := hs1.trans hsr
  have hL4 : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 4 by decide)
  have hlogZ := mul_le_mul_of_nonneg_right hlog (le_trans zero_le_one hZ)
  have herror := mul_le_mul hsr hL4 (by linarith : 0 ≤ L) (le_trans zero_le_one hZ)
  have hunit := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ L^4)
  have hb := prime_range_bridge n hn2 t
  change ‖S n t‖ ≤ ‖fourierSum n ArithmeticFunction.vonMangoldt t‖ + 2*Real.sqrt x*L + L at hb
  change 2 * ‖S n t‖ ≤ x^η*x/Real.sqrt q
  rw [mul_div_assoc]
  change 2 * ‖S n t‖ ≤ x^η * Z
  change ‖fourierSum n ArithmeticFunction.vonMangoldt t‖ ≤ 16200*L^4*(3*Z) at hvb
  nlinarith only [hb, hvb, herror, hunit, hL4, hlogZ, mul_nonneg (sq_nonneg (L^2)) (le_trans zero_le_one hZ)]
