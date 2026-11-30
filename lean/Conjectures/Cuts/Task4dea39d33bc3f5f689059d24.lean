import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑t)

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑t =
      (↑(2 * Real.pi * t) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_half (k : ℕ) :
    phase ((k : ℝ)/2) = (-1 : ℂ)^k := by
  unfold phase
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑((k : ℝ) / 2) =
      k * ((↑Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private theorem phase_shift (k : ℕ) (t : ℝ) :
    phase ((k : ℝ)*(t+1/2)) = phase ((k : ℝ)*t)*(-1 : ℂ)^k := by
  rw [mul_add, mul_one_div, phase_add, phase_half]

private theorem phase_neg (t : ℝ) :
    phase (-t) = (starRingEnd ℂ) (phase t) := by
  unfold phase
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private noncomputable def weight (n k : ℕ) :=
  ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi * (k : ℝ)/(n : ℝ))^2

private noncomputable def A (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ↑(weight n k) * phase ((k : ℝ)*t)

private noncomputable def width (n : ℕ) : ℕ := Nat.log 2 (101*n/800)

private noncomputable def smooth (l k : ℕ) : ℝ :=
  if k = 1 ∨ k = l then 1/3 else if k = 2 ∨ k+1 = l then 2/3 else 1

private noncomputable def B (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j : Fin (width n), ↑(smooth (width n) (j.val+1) / ((width n-2 : ℕ) : ℝ)) *
    phase (↑((2 : ℕ)^(j.val+1))*t)

private noncomputable def shape (n d : ℕ) (t : ℝ) : ℂ :=
  B n t ^ (12-d) * ((B n t - 1/5)/(4/5))^d

private noncomputable def integrand (n d : ℕ) (t : ℝ) : ℝ :=
  (A n t ^ 2 * phase (-((n : ℝ)*t)) * shape n d t).re

private theorem weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by
  unfold weight
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

private theorem weight_le (n k : ℕ) :
    weight n k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold weight
  apply mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
  set z := Real.pi * (k : ℝ) / (n : ℝ)
  calc
    Real.sin z ^ 2 = |Real.sin z| ^ 2 := (sq_abs _).symm
    _ ≤ (1 : ℝ)^2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (Real.abs_sin_le_one z)
    _ = 1 := by norm_num

private theorem bound_A (n : ℕ) (t : ℝ) :
    ‖A n t‖ ≤ (n : ℝ)*Real.log n := by
  unfold A
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖(↑(weight n k) : ℂ) * phase (↑k*t)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_nonneg n k)]
      exact (weight_le n k).trans (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkn)))
    _ = _ := by simp [Nat.card_Icc]

private theorem even_power_count (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => Even k ∧ IsPrimePow k)).card ≤ Nat.log 2 n := by
  classical
  let S := (Finset.Icc 1 n).filter (fun k => Even k ∧ IsPrimePow k)
  let T := Finset.Icc 1 (Nat.log 2 n)
  have hsub : S ⊆ T.image (fun j => (2 : ℕ)^j) := by
    intro k hk
    obtain ⟨hkI, he, hp⟩ := Finset.mem_filter.mp hk
    obtain ⟨p,j,hp,hj,hEq⟩ := hp
    have hpp : Nat.Prime p := Nat.prime_iff.mpr hp
    have hd : 2 ∣ p ^ j := by rw [hEq]; exact even_iff_two_dvd.mp he
    have hp2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
    subst p
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hEq⟩
    exact Nat.le_log_of_pow_le (by decide) (hEq.le.trans (Finset.mem_Icc.mp hkI).2)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [T, Nat.card_Icc]))

private theorem cast_log_bound (n : ℕ) (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h := Real.log_le_log (by positivity) hp
  rwa [Real.log_pow] at h

private theorem bound_A_add (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖A n (t+1/2) + A n t‖ ≤ 2*Real.log n := by
  classical
  let S := (Finset.Icc 1 n).filter (fun k => Even k ∧ IsPrimePow k)
  have hrewrite : A n (t+1/2) + A n t =
      ∑ k ∈ S, (2 : ℂ) * ↑(weight n k) * phase (↑k*t) := by
    unfold A
    rw [← Finset.sum_add_distrib]
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [phase_shift]
    by_cases he : Even k
    · by_cases hp : IsPrimePow k
      · simp only [he.neg_one_pow, mul_one, ite_eq_left (And.intro he hp : Even k ∧ IsPrimePow k)]
        ring
      · have hw : weight n k = 0 := by
          simp [weight, ArithmeticFunction.vonMangoldt_apply, hp]
        simp [hw, hp]
    · have ho := Nat.not_even_iff_odd.mp he
      simp [ho.neg_one_pow, he]
  rw [hrewrite]
  calc
    _ ≤ ∑ k ∈ S, ‖(2 : ℂ) * ↑(weight n k) * phase (↑k*t)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, 2*Real.log 2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨_,he,hp⟩ := Finset.mem_filter.mp hk
      have hw := weight_le n k
      have hbase := (Nat.minFac_eq_two_iff k).mpr (even_iff_two_dvd.mp he)
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hp, hbase] at hw
      simp only [norm_mul, phase_norm, mul_one, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (weight_nonneg n k)]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      norm_num at hw
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = (S.card : ℝ) * (2*Real.log 2) := by simp
    _ ≤ (Nat.log 2 n : ℝ) * (2*Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast even_power_count n) (by positivity)
    _ ≤ _ := by linarith [cast_log_bound n hn]

private theorem smooth_nonneg (l k : ℕ) : 0 ≤ smooth l k := by
  unfold smooth
  split_ifs <;> norm_num

private theorem smooth_le (l k : ℕ) : smooth l k ≤ 1 := by
  unfold smooth
  split_ifs <;> norm_num

private theorem B_bound (n : ℕ) (hn : 10 ≤ width n) (t : ℝ) : ‖B n t‖ ≤ 5/4 := by
  have hn' : (0 : ℝ) < ((width n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < width n - 2 by omega)
  unfold B
  calc
    _ ≤ ∑ j : Fin (width n), ‖(↑(smooth (width n) (j.val+1) / ((width n-2 : ℕ) : ℝ)) : ℂ) *
      phase (↑((2 : ℕ)^(j.val+1))*t)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (width n), 1 / ((width n - 2 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (smooth_nonneg _ _) hn'.le)]
      exact div_le_div_of_nonneg_right (smooth_le _ _) hn'.le
    _ = (width n : ℝ) * (1 / ((width n - 2 : ℕ) : ℝ)) := by simp
    _ ≤ _ := by
      rw [mul_one_div, div_le_iff₀ hn', Nat.cast_sub (by omega : 2 ≤ width n)]
      have h : (10 : ℝ) ≤ width n := by exact_mod_cast hn
      push_cast
      linarith

private theorem B_shift (n : ℕ) (t : ℝ) : B n (t+1/2) = B n t := by
  unfold B
  apply Finset.sum_congr rfl
  intro j _
  have hp : Even ((2 : ℕ) ^ (j.val+1)) :=
    even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero _))
  rw [phase_shift, hp.neg_one_pow, mul_one]

private theorem shape_bound (n d : ℕ) (hn : 10 ≤ width n) (hd : d ≤ 12) (t : ℝ) :
    ‖shape n d t‖ ≤ 4096 := by
  have hB := B_bound n hn t
  have hB' : ‖B n t‖ ≤ 2 := hB.trans (by norm_num)
  have hQ : ‖(B n t - (1 / 5 : ℂ)) / (4 / 5)‖ ≤ 2 := by
    rw [norm_div, show ‖(4/5 : ℂ)‖ = 4/5 by rw [norm_div]; norm_num,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 4/5)]
    have h := norm_sub_le (B n t) (1/5 : ℂ)
    rw [show ‖(1/5 : ℂ)‖ = 1/5 by rw [norm_div]; norm_num] at h
    linarith
  unfold shape
  rw [norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (2 : ℝ)^(12-d) * 2^d :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB' _) (pow_le_pow_left₀ (norm_nonneg _) hQ _)
        (by positivity) (by positivity)
    _ = 4096 := by rw [← pow_add, show 12 - d + d = 12 by omega]; norm_num

private theorem integrand_cont (n d : ℕ) : Continuous (integrand n d) := by
  have ha : Continuous (A n) := by
    unfold A
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      (phase_cont.comp (continuous_const.mul continuous_id)))
  have hb : Continuous (B n) := by
    unfold B
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul
      (phase_cont.comp (continuous_const.mul continuous_id)))
  have hc : Continuous (fun t : ℝ => phase (-((n : ℝ)*t))) :=
    phase_cont.comp ((continuous_const.mul continuous_id).neg)
  have hd : Continuous (shape n d) := by
    unfold shape
    exact (hb.pow _).mul (((hb.sub continuous_const).div_const _).pow _)
  exact Complex.continuous_re.comp (((ha.pow 2).mul hc).mul hd)

private theorem integrand_even (n d : ℕ) (t : ℝ) :
    integrand n d (-t) = integrand n d t := by
  have ha : A n (-t) = (starRingEnd ℂ) (A n t) := by
    simp only [A, map_sum, map_mul, Complex.conj_ofReal, mul_neg, phase_neg]
  have hb : B n (-t) = (starRingEnd ℂ) (B n t) := by
    simp only [B, map_sum, map_mul, Complex.conj_ofReal, mul_neg, phase_neg]
  have hc : phase (-((n : ℝ)*(-t))) = (starRingEnd ℂ) (phase (-((n : ℝ)*t))) := by
    simpa only [mul_neg] using phase_neg (-((n : ℝ)*t))
  have hd : shape n d (-t) = (starRingEnd ℂ) (shape n d t) := by
    simp only [shape, hb, map_mul, map_pow, map_sub, map_div₀, map_ofNat, map_one]
  unfold integrand
  rw [ha, hc, hd]
  simp only [← map_pow, ← map_mul, Complex.conj_re]

private theorem shifted_integrand_error (n d : ℕ) (hn : 0 < n) (he : Even n)
    (hw : 10 ≤ width n) (hd : d ≤ 12) (t : ℝ) :
    |integrand n d (t+1/2) - integrand n d t| ≤ 16384*(n : ℝ)*(Real.log n)^2 := by
  have hc : phase (-((n : ℝ)*(t+1/2))) = phase (-((n : ℝ)*t)) := by
    rw [show -((n : ℝ)*(t+1/2)) = (n : ℝ)*(-t) - (n : ℝ)/2 by ring,
      sub_eq_add_neg, phase_add, phase_neg, phase_half, he.neg_one_pow]
    simp [← neg_mul]
  have hs : shape n d (t+1/2) = shape n d t := by
    simp only [shape, B_shift]
  unfold integrand
  rw [hc, hs, ← Complex.sub_re]
  have heq :
      A n (t+1/2) ^ 2 * phase (-((n : ℝ)*t)) * shape n d t -
      A n t ^ 2 * phase (-((n : ℝ)*t)) * shape n d t =
      (A n (t+1/2) + A n t) * (A n (t+1/2) - A n t) *
        phase (-((n : ℝ)*t)) * shape n d t := by ring
  rw [heq]
  have hsub : ‖A n (t+1/2) - A n t‖ ≤ 2*(n : ℝ)*Real.log n := by
    have h := (norm_sub_le _ _).trans (add_le_add (bound_A n (t+1/2)) (bound_A n t))
    exact h.trans_eq (by ring)
  calc
    _ ≤ ‖(A n (t+1/2) + A n t) * (A n (t+1/2) - A n t) *
        phase (-((n : ℝ)*t)) * shape n d t‖ := Complex.abs_re_le_norm _
    _ ≤ (2*Real.log n) * (2*(n : ℝ)*Real.log n) * 4096 := by
      simp only [norm_mul, phase_norm, mul_one]
      exact mul_le_mul
        (mul_le_mul (bound_A_add n hn t) hsub (norm_nonneg _) (by positivity))
        (shape_bound n d hw hd t) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem log_budget (n : ℕ) (hn : (10:ℝ)^18 ≤ (n : ℝ)) :
    2048 * Real.log (n : ℝ)^2 ≤ (n : ℝ) / 24000 := by
  have hp : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10^18) hn
  have hlog : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos
      (Real.sqrt_pos.2 (Real.sqrt_pos.2 hp))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hp.le] at h
    linarith
  have hs : (786432000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by norm_num) hp.le).2
    exact (show (786432000 : ℝ)^2 ≤ (10:ℝ)^18 by norm_num).trans hn
  have hs' := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (n : ℝ))
  rw [← sq, Real.sq_sqrt hp.le] at hs'
  calc
    _ ≤ 2048 * (4 * Real.sqrt (Real.sqrt (n : ℝ)))^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (Real.log_natCast_nonneg n) (by positivity)).2 hlog)
        (by norm_num)
    _ = 32768 * Real.sqrt (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      ring
    _ ≤ _ := by linarith

theorem Conjectures.Cuts.Task4dea39d33bc3f5f689059d24 :
    ∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4 * Real.sin (Real.pi * ↑x4 / ↑x1) ^ (2 : ℕ);       have x5 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));       have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x5 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x5 then (2 / 3 : ℝ) else (1 : ℝ);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);       have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x4 x9) * x7 (↑x9 * x8);       have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x5, ↑(x6 (↑x10 + (1 : ℕ)) / ↑(x5 - (2 : ℕ))) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);       have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (x8 x11 ^ (2 : ℕ) * x7 (-(↑x1 * x11)) * (x9 x11 ^ ((12 : ℕ) - x10) * ((x9 x11 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x10)).re;       have x11 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x1);       ∀ (x12 : ℕ), (7 : ℕ) ≤ x12 → x12 ≤ (10 : ℕ) → ((1 / 2 : ℝ) * ∫ (x15 : ℝ) in -x11..x11, x10 x12 x15) - ↑x1 / (24000 : ℝ) ≤ ∫ (x15 : ℝ) in (1 / 2 : ℝ) - x11..(1 / 2 : ℝ), x10 x12 x15 := by
  intro n hn he
  dsimp only
  intro d _ hd
  let h : ℝ := 1/(8*(n : ℝ))
  change (1/2 : ℝ) * (∫ x in -h..h, integrand n d x) - (n : ℝ)/24000 ≤
    ∫ x in (1/2 : ℝ)-h..(1/2 : ℝ), integrand n d x
  have hnL : (10^18 : ℕ) ≤ n := by norm_num at hn ⊢; omega
  have hnR : (10:ℝ)^18 ≤ (n : ℝ) := by exact_mod_cast hnL
  have hn0 : 0 < n := by omega
  have hnR0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd12 : d ≤ 12 := hd.trans (by decide)
  have hw : 10 ≤ width n := by
    unfold width
    apply Nat.le_log_of_pow_le (by decide)
    norm_num
    omega
  have hh : 0 ≤ h := by
    dsimp [h]
    positivity
  have hc := integrand_cont n d
  have heq : (∫ x in (0 : ℝ)..h, integrand n d x) = ∫ x in -h..(0 : ℝ), integrand n d x := by
    simpa only [neg_zero, integrand_even] using
      (intervalIntegral.integral_comp_neg (f := integrand n d) (a := (0 : ℝ)) (b := h))
  have hsymm : (1/2 : ℝ) * (∫ x in -h..h, integrand n d x) =
      ∫ x in -h..(0 : ℝ), integrand n d x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (0 : ℝ)) (hc.intervalIntegrable (0 : ℝ) _), heq]
    ring
  have htrans : (∫ x in -h..(0 : ℝ), integrand n d (x+1/2)) =
      ∫ x in (1/2 : ℝ)-h..(1/2 : ℝ), integrand n d x := by
    simpa only [zero_add, sub_eq_add_neg, add_comm (-h)] using
      (intervalIntegral.integral_comp_add_right (f := integrand n d)
        (a := -h) (b := (0 : ℝ)) (1/2))
  let C : ℝ := 16384 * (n : ℝ) * (Real.log n)^2
  have hcshift : Continuous (fun x : ℝ => integrand n d (x+1/2)) :=
    hc.comp (continuous_id.add continuous_const)
  have hmono :
      (∫ x in -h..(0 : ℝ), integrand n d x - C) ≤
        ∫ x in -h..(0 : ℝ), integrand n d (x+1/2) := by
    refine intervalIntegral.integral_mono_on (by linarith) ((hc.sub continuous_const).intervalIntegrable _ _)
      (hcshift.intervalIntegrable _ _) ?_
    intro t _
    have hp := (abs_le.mp (shifted_integrand_error n d hn0 he hw hd12 t)).1
    dsimp [C]
    linarith
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at hmono
  simp only [zero_sub, neg_neg, smul_eq_mul] at hmono
  have hmul : h * C = 2048*(Real.log n)^2 := by
    dsimp [h, C]
    field_simp
    <;> ring
  rw [hmul, htrans] at hmono
  rw [hsymm]
  exact (sub_le_sub_left (log_budget n hnR) _).trans hmono
