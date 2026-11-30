import Mathlib
import Conjectures.Goldbach.CircleCoefficient
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.ExplicitPsiSubTheta

open Finset MeasureTheory

namespace GoldbachFixed105

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

noncomputable def poly (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (w k : ℂ) * gbPhase ((k : ℝ) * t)

noncomputable def integrand (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  poly n w t ^ 2 * gbPhase (-(n : ℝ) * t)

def arcs (n : ℕ) : Set ℝ :=
  {t | ∃ (q a : ℕ) (z : ℤ), 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q ∧
    |t - ((a : ℝ) / q + (z : ℝ))| ≤ 105 / ((q : ℝ) * n)}

def major (n : ℕ) : Set ℝ := Set.Icc 0 1 ∩ arcs n

private lemma range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (h : f 0 = 0) (n : ℕ) :
    (∑ k ∈ range (n + 1), f k) = ∑ k ∈ Icc 1 n, f k := by
  have indices : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [indices, sum_insert (by simp), h, zero_add]

private lemma weight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  by_cases h : k.Prime
  · simpa [primeWeight, h] using Real.log_nonneg (by exact_mod_cast h.one_le : (1 : ℝ) ≤ k)
  · simp [primeWeight, h]

private lemma weight_le (k : ℕ) : primeWeight k ≤ ArithmeticFunction.vonMangoldt k := by
  by_cases h : k.Prime
  · simp [primeWeight, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [primeWeight, h]

private lemma weight_sum (n : ℕ) :
    (∑ k ∈ range (n + 1), primeWeight k) = Chebyshev.theta n := by
  rw [range_sum _ (by simp [primeWeight])]
  simpa [primeWeight, sum_filter] using
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev (n : ℝ)

private lemma mangoldt_sum (n : ℕ) :
    (∑ k ∈ range (n + 1), ArithmeticFunction.vonMangoldt k) = Chebyshev.psi n := by
  rw [range_sum _ (by simp)]
  simpa using Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev (n : ℝ)

private lemma log_four : Real.log 4 ≤ (7 / 5 : ℝ) := by
  rw [Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

private lemma log_window {n : ℕ} (hn : 0 < n) (hu : n ≤ 10 ^ 19) : Real.log n ≤ 45 := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ 64 := by
    exact_mod_cast hu.trans (by decide : 10 ^ 19 ≤ (2 : ℕ) ^ 64)
  have h := Real.log_le_log (by exact_mod_cast hn) hpow
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private lemma power_mass {n : ℕ} (hn : 4000000000000000000 < n) (hu : n ≤ 10 ^ 19) :
    Chebyshev.psi n - Chebyshev.theta n ≤ (3 / 2 : ℝ) * Real.sqrt n := by
  have hnR : (4000000000000000000 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx : (2 : ℝ) ≤ n := by linarith
  have hlog := log_window (by omega) hu
  have hroot : 1000 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hbase : (1000 : ℝ) ^ 6 ≤ n := by norm_num; linarith
    have h := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ (1 / 6 : ℝ) by norm_num)
    have he : ((1000 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = 1000 := by
      simpa only [one_div, Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (x := (1000 : ℝ)) (n := 6) (by norm_num) (by decide))
    rwa [he] at h
  have hc := Real.rpow_nonneg hn0 (1 / 3 : ℝ)
  have hr : (n : ℝ) ^ (1 / 3 : ℝ) * 1000 ≤ Real.sqrt n := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hroot hc
      _ = Real.sqrt n := by
        rw [← Real.rpow_add (by linarith : 0 < (n : ℝ)), Real.sqrt_eq_rpow]
        norm_num
  calc
    _ ≤ Real.log 4 * Real.sqrt n + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n :=
      (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx).2
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right log_four (Real.sqrt_nonneg (n : ℝ)),
        mul_le_mul_of_nonneg_left hlog hc, Real.sqrt_nonneg (n : ℝ)]

private lemma norm_phase (x : ℝ) : ‖gbPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma poly_continuous (n : ℕ) (w : ℕ → ℝ) : Continuous (poly n w) := by
  unfold poly gbPhase
  fun_prop

private lemma integrand_continuous (n : ℕ) (w : ℕ → ℝ) : Continuous (integrand n w) := by
  unfold integrand
  exact ((poly_continuous n w).pow 2).mul (by unfold gbPhase; fun_prop)

private lemma poly_difference {n : ℕ} (hn : 4000000000000000000 < n) (hu : n ≤ 10 ^ 19)
    (t : ℝ) : ‖poly n ArithmeticFunction.vonMangoldt t - poly n primeWeight t‖ ≤
      (3 / 2 : ℝ) * Real.sqrt n := by
  unfold poly
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n + 1), ‖(ArithmeticFunction.vonMangoldt k : ℂ) * gbPhase ((k : ℝ) * t) -
        (primeWeight k : ℂ) * gbPhase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (n + 1), (ArithmeticFunction.vonMangoldt k - primeWeight k) := by
      apply sum_congr rfl
      intro k _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_phase, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (weight_le k))]
    _ = Chebyshev.psi n - Chebyshev.theta n := by rw [sum_sub_distrib, mangoldt_sum, weight_sum]
    _ ≤ _ := power_mass hn hu

private lemma prime_energy {n : ℕ} (hn : 0 < n) (hu : n ≤ 10 ^ 19) :
    (∫ t in Set.Icc (0 : ℝ) 1, ‖poly n primeWeight t‖ ^ 2) ≤ 63 * (n : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hpars := Conjectures.Goldbach.ContinuousParseval n primeWeight
  change (∫ t in (0 : ℝ)..1, ‖poly n primeWeight t‖ ^ 2) = _ at hpars
  rw [hpars]
  calc
    _ ≤ ∑ k ∈ range (n + 1), 45 * primeWeight k := by
      refine sum_le_sum fun k hk => ?_
      have hkn : k ≤ n := by simpa using mem_range.mp hk
      have hw : primeWeight k ≤ 45 := by
        by_cases hp : k.Prime
        · simp only [primeWeight, hp, ↓reduceIte]
          exact (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hkn)).trans
            (log_window hn hu)
        · simp [primeWeight, hp]
      nlinarith [mul_le_mul_of_nonneg_right hw (weight_nonneg k)]
    _ = 45 * Chebyshev.theta n := by rw [← mul_sum, weight_sum]
    _ ≤ _ := by
      have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      nlinarith [mul_le_mul_of_nonneg_right log_four (Nat.cast_nonneg n)]

/-- Orthogonality turns the full-circle difference into the difference of two nonnegative convolutions ordered term by term. -/
private lemma full_difference_nonneg (n : ℕ) :
    0 ≤ (∫ t in Set.Icc (0 : ℝ) 1, integrand n ArithmeticFunction.vonMangoldt t -
        integrand n primeWeight t).re := by
  have circle (w : ℕ → ℝ) : (∫ t in Set.Icc (0 : ℝ) 1, integrand n w t) =
      ((∑ k ∈ range (n + 1), w k * w (n-k) : ℝ) : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact Conjectures.Goldbach.CircleCoefficient n w
  rw [integral_sub (integrand_continuous n _).integrableOn_Icc
    (integrand_continuous n _).integrableOn_Icc, circle, circle, Complex.sub_re]
  simp only [Complex.ofReal_re, sub_nonneg]
  exact sum_le_sum fun k _ =>
    mul_le_mul (weight_le k) (weight_le (n-k)) (weight_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

private lemma major_measurable (n : ℕ) : MeasurableSet (major n) := by
  apply measurableSet_Icc.inter
  simp only [arcs, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun z => ?_
  have keep (b : Prop) (f : ℝ → Prop) (hf : MeasurableSet {t | f t}) :
      MeasurableSet {t | b ∧ f t} := by
    by_cases hb : b <;> simp [hb, hf]
  apply keep
  apply keep
  apply keep
  apply keep
  exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet

/-- Each denominator contributes at most its number of grid points times the arc width. One extra interval covers the wrapped endpoint. -/
private lemma major_volume {n : ℕ} (hn : 105 < n) : volume.real (major n) ≤ 22500 / (n : ℝ) := by
  classical
  have hnR : (105 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let W (q a : ℕ) := Set.Icc ((a : ℝ) / q - 105 / ((q : ℝ) * n))
                             ((a : ℝ) / q + 105 / ((q : ℝ) * n))
  let grid (q : ℕ) := ⋃ a ∈ range q, W q a
  let ends := Set.Icc (1 - 105 / (n : ℝ)) (1 + 105 / (n : ℝ))
  let cover := ends ∪ ⋃ q ∈ Icc 1 105, grid q
  have covers : major n ⊆ cover := by
    rintro t ⟨⟨ht0, ht1⟩, q, a, z, hq, hQ, ha, _, hdist⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    let m : ℤ := (a : ℤ) + (q : ℤ) * z
    have hmcast : (m : ℝ) = a + (q : ℝ) * z := by simp [m]
    have hmcenter : (m : ℝ) / q = (a : ℝ) / q + z := by rw [hmcast]; field_simp
    rw [← hmcenter] at hdist
    have hscaled : |(q : ℝ) * t - m| < 1 := by
      have heq : (q : ℝ) * (t - (m : ℝ) / q) = q * t - m := by field_simp
      rw [← heq, abs_mul, abs_of_pos hqR]
      calc
        _ ≤ (q : ℝ) * (105 / ((q : ℝ) * n)) := mul_le_mul_of_nonneg_left hdist hqR.le
        _ = 105 / (n : ℝ) := by field_simp
        _ < 1 := (div_lt_one hn0).mpr hnR
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hscaled
    have hm0 : 0 ≤ m := by
      have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith)
      omega
    have hmq : m ≤ (q : ℤ) := by
      have : m < (q : ℤ) + 1 := by
        exact_mod_cast (show (m : ℝ) < (q : ℝ) + 1 by
          nlinarith [mul_le_mul_of_nonneg_left ht1 hqR.le])
      omega
    by_cases hlast : m = (q : ℤ)
    · apply Or.inl
      have heq : (m : ℝ) / q = 1 := by simp [hlast, hqR.ne']
      rw [heq] at hdist
      have hh : 105 / ((q : ℝ) * n) ≤ 105 / (n : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) hn0
        have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith [mul_le_mul_of_nonneg_right h1 hn0.le]
      exact ⟨by linarith [(abs_le.mp (hdist.trans hh)).1], by linarith [(abs_le.mp (hdist.trans hh)).2]⟩
    · apply Or.inr
      apply Set.mem_iUnion₂.mpr
      refine ⟨q, mem_Icc.mpr ⟨hq, hQ⟩, Set.mem_iUnion₂.mpr ⟨m.toNat, mem_range.mpr (by omega), ?_⟩⟩
      have hreal : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast (Int.toNat_of_nonneg hm0)
      change (m.toNat : ℝ) / q - _ ≤ t ∧ t ≤ (m.toNat : ℝ) / q + _
      rw [hreal]
      exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  have hcompact : IsCompact cover := by
    refine isCompact_Icc.union ((Icc 1 105).finite_toSet.isCompact_biUnion fun q _ => ?_)
    exact (range q).finite_toSet.isCompact_biUnion fun a _ => isCompact_Icc
  have grid_bound (q : ℕ) (hq : q ∈ Icc 1 105) : volume.real (grid q) ≤ 210 / (n : ℝ) := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hr : (0 : ℝ) ≤ 105 / ((q : ℝ) * n) := by positivity
    calc
      _ ≤ ∑ a ∈ range q, volume.real (W q a) := measureReal_biUnion_finset_le _ _
      _ = ∑ _a ∈ range q, 210 / ((q : ℝ) * n) := by
        apply sum_congr rfl
        intro a _
        unfold W
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      _ = 210 / (n : ℝ) := by simp [nsmul_eq_mul]; field_simp
  calc
    _ ≤ volume.real cover := measureReal_mono covers hcompact.measure_ne_top
    _ ≤ volume.real ends + volume.real (⋃ q ∈ Icc 1 105, grid q) := measureReal_union_le _ _
    _ ≤ 210 / (n : ℝ) + ∑ q ∈ Icc 1 105, volume.real (grid q) := by
      have hend : volume.real ends = 210 / (n : ℝ) := by
        dsimp only [ends]
        have hp : (0 : ℝ) ≤ 105 / n := by positivity
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [hend]
      exact add_le_add_right (measureReal_biUnion_finset_le _ _) _
    _ ≤ 210 / (n : ℝ) + ∑ _q ∈ Icc (1 : ℕ) 105, 210 / (n : ℝ) := by
      have total := sum_le_sum grid_bound
      linarith
    _ ≤ _ := by
      simp [Nat.card_Icc, nsmul_eq_mul]
      field_simp
      norm_num

private lemma on_major {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : Continuous f) (n : ℕ) : IntegrableOn f (major n) :=
  hf.integrableOn_Icc.mono_set Set.inter_subset_left

/-- A quadratic majorant bounds the first moment on the arcs using their length and the full-circle second moment. -/
private lemma prime_L1_major {n : ℕ} (hn : 4000000000000000000 < n) (hu : n ≤ 10 ^ 19) :
    (∫ t in major n, ‖poly n primeWeight t‖) ≤ 1200 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let V : ℝ → ℝ := fun t => ‖poly n primeWeight t‖
  have cv : Continuous V := (poly_continuous n primeWeight).norm
  have cm := major_volume (by omega : 105 < n)
  have energy : (∫ t in major n, V t ^ 2) ≤ 63 * (n : ℝ) := by
    refine le_trans (setIntegral_mono_set ((cv.pow 2).integrableOn_Icc (a := 0) (b := 1))
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => hx.1)) ?_
    exact prime_energy (by omega) hu
  have hc : Continuous (fun t : ℝ => 10 / (n : ℝ) * V t ^ 2) := continuous_const.mul (cv.pow 2)
  have hd : Continuous (fun _ : ℝ => (n : ℝ) / 40) := continuous_const
  calc
    _ ≤ ∫ t in major n, 10 / (n : ℝ) * V t ^ 2 + n / 40 := by
      refine integral_mono (on_major cv n) (on_major (hc.add hd) n) fun t => ?_
      change V t ≤ _
      field_simp
      nlinarith [sq_nonneg (20 * V t - n)]
    _ = 10 / (n : ℝ) * (∫ t in major n, V t ^ 2) + volume.real (major n) * (n / 40) := by
      rw [integral_add (on_major hc n) (on_major hd n), integral_const_mul, setIntegral_const,
        smul_eq_mul]
    _ ≤ 10 / (n : ℝ) * (63 * n) + (22500 / n) * (n / 40) := by gcongr
    _ ≤ 1200 := by field_simp; linarith

private lemma major_error {n : ℕ} (hn : 4000000000000000000 < n) (hu : n ≤ 10 ^ 19) :
    ‖∫ t in major n, integrand n ArithmeticFunction.vonMangoldt t - integrand n primeWeight t‖ ≤
      (n : ℝ) / 500000 := by
  let H : ℝ := (3 / 2 : ℝ) * Real.sqrt n
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hnR : (4000000000000000000 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := (poly_continuous n primeWeight).norm
  have ca : Continuous (fun t : ℝ => 2 * H * ‖poly n primeWeight t‖) := continuous_const.mul hc
  have cb : Continuous (fun _ : ℝ => H ^ 2) := continuous_const
  have cab : Continuous (fun t : ℝ => 2 * H * ‖poly n primeWeight t‖ + H ^ 2) := by
    fun_prop
  have cf := ((integrand_continuous n ArithmeticFunction.vonMangoldt).sub
    (integrand_continuous n primeWeight)).norm
  have hpoint (t : ℝ) :
      ‖integrand n ArithmeticFunction.vonMangoldt t - integrand n primeWeight t‖ ≤
        2 * H * ‖poly n primeWeight t‖ + H ^ 2 := by
    let P := poly n primeWeight t
    let U := poly n ArithmeticFunction.vonMangoldt t - P
    have hu' : ‖U‖ ≤ H := poly_difference hn hu t
    have heq : integrand n ArithmeticFunction.vonMangoldt t - integrand n primeWeight t =
        (2 * P * U + U ^ 2) * gbPhase (-(n : ℝ) * t) := by
      dsimp [P, U, integrand]
      ring
    rw [heq, norm_mul, norm_phase, mul_one]
    calc
      _ ≤ ‖(2 : ℂ) * P * U‖ + ‖U ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖P‖ * ‖U‖ + ‖U‖ ^ 2 := by rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
      _ ≤ _ := by
        rw [mul_right_comm (2 : ℝ) H]
        gcongr
  have cm := major_volume (by omega : 105 < n)
  have hp := prime_L1_major hn hu
  have hsq : H ^ 2 = (9 / 4 : ℝ) * n := by dsimp [H]; rw [mul_pow, Real.sq_sqrt hn0.le]; ring
  have hs : (2000000000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (2000000000 : ℝ) ^ 2 ≤ n by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hlinear : Real.sqrt (n : ℝ) * 2000000000 ≤ n := by
    calc
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hn0.le
  calc
    _ ≤ ∫ t in major n, ‖integrand n ArithmeticFunction.vonMangoldt t -
            integrand n primeWeight t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in major n, 2 * H * ‖poly n primeWeight t‖ + H ^ 2 :=
      integral_mono (on_major cf n) (on_major cab n) hpoint
    _ = 2 * H * (∫ t in major n, ‖poly n primeWeight t‖) + volume.real (major n) * H ^ 2 := by
      rw [integral_add (on_major ca n) (on_major cb n), integral_const_mul, setIntegral_const,
        smul_eq_mul]
    _ ≤ 2 * H * 1200 + (22500 / n) * H ^ 2 := by gcongr
    _ = 3600 * Real.sqrt (n : ℝ) + 50625 := by rw [hsq]; dsimp [H]; field_simp; ring
    _ ≤ _ := by linarith

/-- A lower bound for the prime-only coefficient transfers to the von Mangoldt coefficient after the stated loss. -/
theorem prime_power_loss {n : ℕ} (hn : 4000000000000000000 < n) (hu : n ≤ 10 ^ 19) :
    (∫ t in Set.Icc (0 : ℝ) 1 \ arcs n, integrand n primeWeight t).re - (n : ℝ) / 500000 ≤
      (∫ t in Set.Icc (0 : ℝ) 1 \ arcs n, integrand n ArithmeticFunction.vonMangoldt t).re := by
  let D := Set.Icc (0 : ℝ) 1 \ arcs n
  let F := fun t => integrand n ArithmeticFunction.vonMangoldt t - integrand n primeWeight t
  have cF : Continuous F := (integrand_continuous n _).sub (integrand_continuous n _)
  have hD : D = Set.Icc 0 1 \ major n := by ext t; simp [D, major]
  have split : (∫ t in D, F t) = (∫ t in Set.Icc 0 1, F t) - ∫ t in major n, F t := by
    rw [hD, setIntegral_sdiff (major_measurable n) cF.integrableOn_Icc Set.inter_subset_left]
  have err : (∫ t in major n, F t).re ≤ (n : ℝ) / 500000 :=
    (Complex.re_le_norm _).trans (major_error hn hu)
  have full : 0 ≤ (∫ t in Set.Icc 0 1, F t).re := full_difference_nonneg n
  have hdiff := congrArg Complex.re split
  dsimp only [F] at hdiff
  rw [integral_sub ((integrand_continuous n _).integrableOn_Icc.mono_set Set.sdiff_subset)
    ((integrand_continuous n _).integrableOn_Icc.mono_set Set.sdiff_subset),
    Complex.sub_re, Complex.sub_re] at hdiff
  change (∫ t in D, integrand n primeWeight t).re - (n : ℝ) / 500000 ≤
    (∫ t in D, integrand n ArithmeticFunction.vonMangoldt t).re
  dsimp only [F] at full err
  linarith only [hdiff, full, err]

private lemma poly_prime_Icc (n : ℕ) (t : ℝ) : poly n primeWeight t =
    ∑ k ∈ (Icc 1 n).filter Nat.Prime, (Real.log (k : ℝ) : ℂ) * gbPhase ((k : ℝ) * t) := by
  rw [poly, range_sum _ (by simp [primeWeight]), sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases hp : k.Prime <;> simp [primeWeight, hp]

private lemma poly_mangoldt_Icc (n : ℕ) (t : ℝ) : poly n ArithmeticFunction.vonMangoldt t =
    ∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℂ) * gbPhase ((k : ℝ) * t) :=
  range_sum _ (by simp) n

end GoldbachFixed105

theorem Conjectures.Cuts.Taskbeccd1cdb048569c46f2ba9f :
  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) x3 with Nat.Prime x5, (↑(Real.log (↑x5 : ℝ)) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℤ), (1 : ℕ) ≤ x6 ∧ x6 ≤ (105 : ℕ) ∧ x7 < x6 ∧ x7.Coprime x6 ∧ |x5 - ((↑x7 : ℝ) / (↑x6 : ℝ) + (↑x8 : ℝ))| ≤ (105 : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → x5 ≤ (10 : ℕ) ^ (19 : ℕ) → (∫ (x8 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x4 x5, x3 x5 x8 ^ (2 : ℕ) * x1 (-(↑x5 : ℝ) * x8)).re - (↑x5 : ℝ) / (500000 : ℝ) ≤ (∫ (x8 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x4 x5, x2 x5 x8 ^ (2 : ℕ) * x1 (-(↑x5 : ℝ) * x8)).re) := by
  dsimp only
  intro n hn hcap
  simpa only [GoldbachFixed105.integrand, GoldbachFixed105.poly_prime_Icc,
    GoldbachFixed105.poly_mangoldt_Icc, gbPhase, GoldbachFixed105.arcs] using
    GoldbachFixed105.prime_power_loss hn hcap
