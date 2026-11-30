import Mathlib
import Conjectures.Goldbach.FrontierMedcoreModelFloor

namespace Refute93Aux

open Finset MeasureTheory

noncomputable section

def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def S (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ range (n + 1), ((w k : ℝ) : ℂ) * e ((k : ℝ) * t)

def L (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

def Q (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊

def F (n : ℕ) (t : ℝ) : ℂ := S n t ^ 2 * e (-(n : ℝ) * t)

def M (n : ℕ) : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℕ), L n < q ∧ 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
  a.Coprime q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (L n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

def rho (n : ℕ) : ℝ := (L n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ)

def c (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (M n).indicator (F n) t

theorem w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w; split_ifs
  · exact Real.log_natCast_nonneg k
  · exact le_rfl

theorem w_le {k T : ℕ} (h : k ≤ T) : w k ≤ Real.log T := by
  unfold w; split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  · exact Real.log_natCast_nonneg T

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by simp [e]

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

theorem e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

theorem e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem e_cont : Continuous e := by unfold e; fun_prop

theorem S_cont (n : ℕ) : Continuous (S n) := by
  unfold S
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul (e_cont.comp (by fun_prop))

theorem norm_e_sub_one (y : ℝ) : ‖e y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
  have h : e y - 1 = e (y / 2) * (2 * Complex.I * (Real.sin (Real.pi * y) : ℂ)) := by
    have h1 : e y = e (y / 2) * e (y / 2) := by rw [← e_add]; congr 1; ring
    have h2 : e (y / 2) * e (-(y / 2)) = 1 := by rw [← e_add]; simp [e_zero]
    have h3 : e (y / 2) - e (-(y / 2)) = 2 * Complex.I * (Real.sin (Real.pi * y) : ℂ) := by
      unfold e
      rw [show ((2 * Real.pi * (y / 2) : ℝ) : ℂ) * Complex.I = ((Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show ((2 * Real.pi * (-(y / 2)) : ℝ) : ℂ) * Complex.I = -((Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [← h3, mul_sub, h2, h1]
  rw [h, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
  simp

/-- `|sin πy| ≥ 2d` when `y` is at distance at least `d` from all integers. -/
theorem sin_lower (y d : ℝ) (h : ∀ m : ℤ, d ≤ |y - m|) :
    2 * d ≤ |Real.sin (Real.pi * y)| := by
  set m : ℤ := round y
  have h1 : |y - m| ≤ 1 / 2 := abs_sub_round y
  have h2 := h m
  have h3 : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * (y - m))| := by
    rw [show Real.pi * (y - m) = Real.pi * y - m * Real.pi by ring, Real.sin_sub_int_mul_pi]
    rw [abs_mul]; simp
  rw [h3]
  have h4 : Real.sin (Real.pi * |y - m|) ≤ |Real.sin (Real.pi * (y - m))| := by
    rcases abs_cases (y - m) with ⟨hh, _⟩ | ⟨hh, _⟩
    · rw [hh]; exact le_abs_self _
    · rw [hh, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have h5 := Real.mul_le_sin (x := Real.pi * |y - m|) (by positivity) (by nlinarith [Real.pi_pos])
  have h6 : 2 / Real.pi * (Real.pi * |y - m|) = 2 * |y - m| := by field_simp
  linarith

theorem geo (x y d : ℝ) (hd : 0 < d) (h : ∀ m : ℤ, d ≤ |y - m|) (u v : ℕ) :
    ‖∑ j ∈ Ico u v, e (x + (j : ℝ) * y)‖ ≤ 1 / (2 * d) := by
  rcases le_or_gt v u with huv | huv
  · rw [Ico_eq_empty_of_le huv]; simp; positivity
  have h1 : (e y - 1) * ∑ j ∈ Ico u v, e (x + (j : ℝ) * y) = e (x + (v : ℝ) * y) - e (x + (u : ℝ) * y) := by
    rw [mul_sum, ← Finset.sum_Ico_sub (fun j : ℕ => e (x + (j : ℝ) * y)) huv.le]
    refine sum_congr rfl fun j _ => ?_
    rw [sub_mul, one_mul, ← e_add]; congr 2; push_cast; ring
  have h2 : ‖e (x + (v : ℝ) * y) - e (x + (u : ℝ) * y)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_e, norm_e]; norm_num
  rw [← h1, norm_mul, norm_e_sub_one] at h2
  have h3 := sin_lower y d h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (∑ j ∈ Ico u v, e (x + (j : ℝ) * y))]

/-- A convex predicate on `range h` cuts out an interval. -/
theorem convex_Ico (h : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i j k : ℕ, i ≤ j → j ≤ k → k < h → P i → P k → P j) :
    ∃ u v : ℕ, (range h).filter P = Ico u v := by
  rcases ((range h).filter P).eq_empty_or_nonempty with he | hne
  · exact ⟨0, 0, by simpa using he⟩
  · refine ⟨((range h).filter P).min' hne, ((range h).filter P).max' hne + 1, ?_⟩
    have hmin := Finset.min'_mem _ hne
    have hmax := Finset.max'_mem _ hne
    rw [mem_filter, mem_range] at hmin hmax
    ext j
    rw [mem_Ico]
    constructor
    · intro hj
      exact ⟨Finset.min'_le _ _ hj, Nat.lt_succ_of_le (Finset.le_max' _ _ hj)⟩
    · rintro ⟨h1, h2⟩
      rw [mem_filter, mem_range]
      exact ⟨by omega, hP _ j _ h1 (by omega) hmax.1 hmin.2 hmax.2⟩

theorem int_e (m : ℤ) : ∫ t in (0 : ℝ)..1, e ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [e_zero]
  · unfold e
    have hc : (2 * Real.pi * (m : ℝ) : ℂ) * Complex.I ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, this, h2]
    have h1 : ∀ t : ℝ, Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((2 * Real.pi * (m : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
      intro t; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * Real.pi * (m : ℝ) : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [h2]; simp

/-- Coefficient extraction for the product of two real trigonometric polynomials. -/
theorem parseval (s : Finset ℕ) (b : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1, ‖∑ k ∈ s, ((b k : ℝ) : ℂ) * e ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, b k ^ 2 := by
  have h1 : ∀ t : ℝ, ((‖∑ k ∈ s, ((b k : ℝ) : ℂ) * e ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k ∈ s, ∑ l ∈ s, ((b k * b l : ℝ) : ℂ) * e ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    push_cast
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, e_conj]
    rw [show (((k : ℝ) - (l : ℝ)) * t) = (k : ℝ) * t + -((l : ℝ) * t) by ring, e_add]
    ring
  have h2 : ((∫ t in (0 : ℝ)..1, ‖∑ k ∈ s, ((b k : ℝ) : ℂ) * e ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ)
      = ((∑ k ∈ s, b k ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Complex.ofReal_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, int_e]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hl
          rw [ite_eq_right (by omega)]; simp
        · intro h; exact absurd hk h
      · intro l _
        exact (continuous_const.mul (e_cont.comp (by fun_prop))).intervalIntegrable _ _
    · intro k _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (e_cont.comp (by fun_prop))
  exact_mod_cast h2

/-- Goldbach convolution. -/
def r (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), w k * w (n - k)

theorem conv (T n : ℕ) (h : n ≤ T) :
    ∫ t in (0 : ℝ)..1, S T t ^ 2 * e (-(n : ℝ) * t) = ((r n : ℝ) : ℂ) := by
  have h1 : ∀ t : ℝ, S T t ^ 2 * e (-(n : ℝ) * t)
      = ∑ k ∈ range (T + 1), ∑ l ∈ range (T + 1), ((w k * w l : ℝ) : ℂ) * e ((((k : ℤ) + (l : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    unfold S
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun l _ => ?_
    push_cast
    rw [show (((k : ℝ) + (l : ℝ) - (n : ℝ)) * t) = (k : ℝ) * t + ((l : ℝ) * t + -(n : ℝ) * t) by ring, e_add, e_add]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · have h2 : ∀ k ∈ range (T + 1), (∫ t in (0 : ℝ)..1, ∑ l ∈ range (T + 1), ((w k * w l : ℝ) : ℂ) *
        e ((((k : ℤ) + (l : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) = if k ≤ n then ((w k * w (n - k) : ℝ) : ℂ) else 0 := by
      intro k _
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, int_e]
        split_ifs with hk
        · rw [Finset.sum_eq_single (n - k)]
          · rw [ite_eq_left (by omega)]; simp
          · intro l _ hl
            rw [ite_eq_right (by omega)]; simp
          · intro h'; exact absurd (mem_range.2 (by omega)) h'
        · refine Finset.sum_eq_zero fun l _ => ?_
          rw [ite_eq_right (by omega)]; simp
      · intro l _
        exact (continuous_const.mul (e_cont.comp (by fun_prop))).intervalIntegrable _ _
    rw [sum_congr rfl h2, ← sum_filter]
    unfold r
    push_cast
    refine sum_congr ?_ fun k _ => rfl
    ext k; simp only [mem_filter, mem_range]; omega
  · intro k _
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (e_cont.comp (by fun_prop))

theorem M_iff (n : ℕ) (t : ℝ) : t ∈ M n ↔ ∃ (q : ℕ) (a : ℕ), L n < q ∧ 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
    a.Coprime q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ rho n / q := by
  unfold M rho
  simp only [Set.mem_ofPred_eq]
  have h : ∀ q : ℕ, (L n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))
      = (L n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) / q := by
    intro q; rw [div_div, mul_comm (n : ℝ)]
  simp_rw [h]

theorem M_meas (n : ℕ) : MeasurableSet (M n) := by
  unfold M
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.exists fun q => Measurable.exists fun a => ?_
  refine Measurable.and measurable_const (Measurable.and measurable_const (Measurable.and measurable_const
    (Measurable.and measurable_const (Measurable.and measurable_const ?_))))
  refine measurableSet_setOfPred.1 ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem ind_int {A : Set ℝ} (hA : MeasurableSet A) {f : ℝ → ℂ} (hf : Continuous f) :
    IntervalIntegrable (A.indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (hf.intervalIntegrable 0 1)).indicator hA

/-- The arc set is symmetric about `1/2`. -/
theorem M_symm {n : ℕ} {t : ℝ} (h : t ∈ M n) : 1 - t ∈ M n := by
  obtain ⟨q, a, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨q, q - a, h1, h2, h3, Nat.sub_le _ _, ?_, ?_⟩
  · exact (Nat.coprime_self_sub_left h4).2 h5
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [Nat.cast_sub h4, show (1 - t - ((q : ℝ) - a) / q) = -(t - a / q) by field_simp; ring, abs_neg]
    exact h6

theorem S_symm (n : ℕ) (t : ℝ) : S n (1 - t) = (starRingEnd ℂ) (S n t) := by
  unfold S
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, e_conj, show (k : ℝ) * (1 - t) = ((k : ℤ) : ℝ) + -((k : ℝ) * t) by push_cast; ring,
    e_add, e_int, one_mul]

theorem F_symm (n : ℕ) (t : ℝ) : F n (1 - t) = (starRingEnd ℂ) (F n t) := by
  unfold F
  rw [S_symm, map_mul, map_pow, e_conj, show -(n : ℝ) * (1 - t) = ((-(n : ℤ) : ℤ) : ℝ) + -(-(n : ℝ) * t) by push_cast; ring,
    e_add, e_int, one_mul]

theorem c_real (n : ℕ) : (starRingEnd ℂ) (c n) = c n := by
  unfold c
  have h1 : (starRingEnd ℂ) (∫ t in (0 : ℝ)..1, (M n).indicator (F n) t)
      = ∫ t in (0 : ℝ)..1, (starRingEnd ℂ) ((M n).indicator (F n) t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_conj]
  have h2 : ∀ t : ℝ, (starRingEnd ℂ) ((M n).indicator (F n) t) = (M n).indicator (F n) (1 - t) := by
    intro t
    by_cases ht : t ∈ M n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (M_symm ht), F_symm]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem, map_zero]
      intro h
      exact ht (by simpa using M_symm h)
  rw [h1]
  simp_rw [h2]
  rw [intervalIntegral.integral_comp_sub_left (fun t => (M n).indicator (F n) t) 1]
  simp

theorem c_norm {n : ℕ} (h : 0 ≤ (c n).re) : ((‖c n‖ : ℝ) : ℂ) = c n := by
  have h1 : (c n).im = 0 := Complex.conj_eq_iff_im.1 (c_real n)
  have h2 : c n = (((c n).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
  rw [h2, Complex.norm_real, Real.norm_of_nonneg h]

/-- Frozen coefficient. -/
def cs (T n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (M n).indicator (fun t => S T t ^ 2 * e (-(n : ℝ) * t)) t

theorem fT_cont (T n : ℕ) : Continuous (fun t => S T t ^ 2 * e (-(n : ℝ) * t)) :=
  ((S_cont T).pow 2).mul (e_cont.comp (by fun_prop))

theorem S_sub (T n : ℕ) (h : n ≤ T) (t : ℝ) :
    S T t - S n t = ∑ k ∈ Ioc n T, ((w k : ℝ) : ℂ) * e ((k : ℝ) * t) := by
  unfold S
  have : range (T + 1) = range (n + 1) ∪ Ioc n T := by
    ext k; simp only [mem_union, mem_range, mem_Ioc]; omega
  rw [this, sum_union]
  · ring
  · rw [disjoint_left]; intro k; simp only [mem_range, mem_Ioc]; omega

theorem S_add (T n : ℕ) (h : n ≤ T) (t : ℝ) :
    S T t + S n t = ∑ k ∈ range (T + 1), (((if k ≤ n then 2 else 1) * w k : ℝ) : ℂ) * e ((k : ℝ) * t) := by
  have h1 : S n t = ∑ k ∈ range (T + 1), if k ≤ n then ((w k : ℝ) : ℂ) * e ((k : ℝ) * t) else 0 := by
    rw [← sum_filter]
    unfold S
    refine sum_congr ?_ fun k _ => rfl
    ext k; simp only [mem_filter, mem_range]; omega
  rw [h1]
  unfold S
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

theorem sumsq_le (T : ℕ) : ∑ k ∈ range (T + 1), w k ^ 2 ≤ T * Real.log T ^ 2 := by
  rw [sum_range_succ']
  have h0 : w 0 = 0 := by simp [w]
  rw [h0]
  have : ∑ k ∈ range T, w (k + 1) ^ 2 ≤ ∑ k ∈ range T, Real.log T ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    exact pow_le_pow_left₀ (w_nonneg _) (w_le (by have := mem_range.1 hk; omega)) 2
  simp only [sum_const, card_range, nsmul_eq_mul] at this
  linarith

theorem S_l2 (T : ℕ) : ∫ t in (0 : ℝ)..1, ‖S T t‖ ^ 2 ≤ T * Real.log T ^ 2 := by
  unfold S
  rw [parseval]
  exact sumsq_le T

theorem freeze (T n : ℕ) (h : n ≤ T) (lam : ℝ) (hl : 0 < lam) :
    ‖c n - cs T n‖ ≤ lam * ((T - n : ℝ) * Real.log T ^ 2) + (4 * T * Real.log T ^ 2) / lam := by
  unfold c cs
  have hF : Continuous (F n) := fT_cont n n
  rw [← intervalIntegral.integral_sub (ind_int (M_meas n) hF) (ind_int (M_meas n) (fT_cont T n))]
  have hb : ∀ t : ℝ, ‖(M n).indicator (F n) t - (M n).indicator (fun t => S T t ^ 2 * e (-(n : ℝ) * t)) t‖
      ≤ lam * ‖S T t - S n t‖ ^ 2 + ‖S T t + S n t‖ ^ 2 / lam := by
    intro t
    have hnn : 0 ≤ lam * ‖S T t - S n t‖ ^ 2 + ‖S T t + S n t‖ ^ 2 / lam := by positivity
    by_cases ht : t ∈ M n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      unfold F
      rw [← sub_mul, norm_mul, norm_e, mul_one, show S n t ^ 2 - S T t ^ 2 = -((S T t - S n t) * (S T t + S n t)) by ring,
        norm_neg, norm_mul]
      set a := ‖S T t - S n t‖
      set b := ‖S T t + S n t‖
      have h1 : 0 ≤ a := norm_nonneg _
      have h2 : 0 ≤ b := norm_nonneg _
      have h3 : lam * a ^ 2 + b ^ 2 / lam - a * b = ((lam * a - b) ^ 2 + lam * (a * b)) / lam := by
        field_simp; ring
      have h4 : 0 ≤ ((lam * a - b) ^ 2 + lam * (a * b)) / lam := by positivity
      linarith
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simpa using hnn
  have hc1 : Continuous fun t => lam * ‖S T t - S n t‖ ^ 2 :=
    continuous_const.mul ((((S_cont T).sub (S_cont n)).norm).pow 2)
  have hc2 : Continuous fun t => ‖S T t + S n t‖ ^ 2 / lam :=
    ((((S_cont T).add (S_cont n)).norm).pow 2).div_const _
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t _ => hb t) ((hc1.add hc2).intervalIntegrable 0 1)).trans ?_
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  have e1 : ∫ t in (0 : ℝ)..1, ‖S T t - S n t‖ ^ 2 ≤ (T - n : ℝ) * Real.log T ^ 2 := by
    simp_rw [S_sub T n h]
    rw [parseval]
    have : ∑ k ∈ Ioc n T, w k ^ 2 ≤ ∑ k ∈ Ioc n T, Real.log T ^ 2 :=
      sum_le_sum fun k hk => pow_le_pow_left₀ (w_nonneg _) (w_le (mem_Ioc.1 hk).2) 2
    simpa [Nat.cast_sub h] using this
  have e2 : ∫ t in (0 : ℝ)..1, ‖S T t + S n t‖ ^ 2 ≤ 4 * T * Real.log T ^ 2 := by
    simp_rw [S_add T n h]
    rw [parseval]
    have : ∑ k ∈ range (T + 1), ((if k ≤ n then 2 else 1) * w k) ^ 2 ≤ ∑ k ∈ range (T + 1), 4 * w k ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      have := sq_nonneg (w k)
      split_ifs <;> nlinarith
    rw [← mul_sum] at this
    nlinarith [sumsq_le T]
  gcongr

open Classical in
def VM (N h : ℕ) (x t : ℝ) : ℂ :=
  ∑ j ∈ (range h).filter (fun j => t ∈ M (N + 2 * j)), e (-((N + 2 * j : ℕ) : ℝ) * (t - x))

def VA (N h : ℕ) (x t : ℝ) : ℂ := ∑ j ∈ range h, e (-((N + 2 * j : ℕ) : ℝ) * (t - x))

theorem phase_split (n : ℕ) (t x : ℝ) : e (-(n : ℝ) * t) * e ((n : ℝ) * x) = e (-(n : ℝ) * (t - x)) := by
  rw [← e_add]; congr 1; ring

theorem sum_cs (T N h : ℕ) (x : ℝ) :
    ∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x) =
      ∫ t in (0 : ℝ)..1, S T t ^ 2 * VM N h x t := by
  classical
  unfold cs
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    unfold VM
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with ht
    · rw [Set.indicator_of_mem ht, mul_assoc, phase_split]
    · rw [Set.indicator_of_notMem ht]; simp
  · intro j _
    exact (ind_int (M_meas _) (fT_cont T _)).mul_const _

theorem sum_r (T N h : ℕ) (x : ℝ) (hT : N + 2 * h ≤ T + 2) :
    ∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) =
      ∫ t in (0 : ℝ)..1, S T t ^ 2 * VA N h x t := by
  have h1 : ∀ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) =
      ∫ t in (0 : ℝ)..1, S T t ^ 2 * e (-((N + 2 * j : ℕ) : ℝ) * t) * e (((N + 2 * j : ℕ) : ℝ) * x) := by
    intro j hj
    have := mem_range.1 hj
    rw [intervalIntegral.integral_mul_const, conv T _ (by omega)]
  rw [sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    unfold VA
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, phase_split]
  · intro j _
    exact ((fT_cont T _).mul continuous_const).intervalIntegrable _ _

theorem VM_int (T N h : ℕ) (x : ℝ) : IntervalIntegrable (fun t => S T t ^ 2 * VM N h x t) volume 0 1 := by
  classical
  have h1 : (fun t => S T t ^ 2 * VM N h x t) = fun t => ∑ j ∈ range h,
      (M (N + 2 * j)).indicator (fun t => S T t ^ 2 * e (-((N + 2 * j : ℕ) : ℝ) * (t - x))) t := by
    funext t
    unfold VM
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with ht
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]; simp
  rw [h1]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine integrable_finsetSum _ fun j _ => ?_
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 ?_
  exact ind_int (M_meas _) (((S_cont T).pow 2).mul (e_cont.comp (by fun_prop)))

theorem VA_int (T N h : ℕ) (x : ℝ) : IntervalIntegrable (fun t => S T t ^ 2 * VA N h x t) volume 0 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  unfold VA
  refine ((S_cont T).pow 2).mul ?_
  exact continuous_finsetSum _ fun j _ => e_cont.comp (by fun_prop)

theorem weighted (T : ℕ) (V : ℝ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖V t‖ ≤ K) :
    ‖∫ t in (0 : ℝ)..1, S T t ^ 2 * V t‖ ≤ K * (T * Real.log T ^ 2) := by
  have hc : Continuous fun t => K * ‖S T t‖ ^ 2 := continuous_const.mul (((S_cont T).norm).pow 2)
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => K * ‖S T t‖ ^ 2) zero_le_one
    (Filter.Eventually.of_forall fun t ht => ?_) (hc.intervalIntegrable 0 1)).trans ?_
  · rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hV t ht.1.le ht.2) (by positivity)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (S_l2 T) hK

theorem Q_mono {m n : ℕ} (h : m ≤ n) : Q m ≤ Q n := by
  unfold Q
  exact Nat.floor_le_floor (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

/-- Distinct reduced fractions are separated. -/
theorem frac_sep {q q' a a' : ℕ} (hq : 0 < q) (hq' : 0 < q') (ha : a.Coprime q) (ha' : a'.Coprime q')
    (h : |(a : ℝ) / q - (a' : ℝ) / q'| < 1 / ((q : ℝ) * q')) : q = q' ∧ a = a' := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have h1 : (a : ℝ) / q - (a' : ℝ) / q' = (((a : ℤ) * q' - a' * q : ℤ) : ℝ) / (q * q') := by
    push_cast; field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hqr hqr'), div_lt_div_iff_of_pos_right (mul_pos hqr hqr')] at h
  have h2 : |((a : ℤ) * q' - a' * q : ℤ)| < 1 := by exact_mod_cast h
  have h3 : (a : ℤ) * q' - a' * q = 0 := Int.abs_lt_one_iff.1 h2
  have h4 : a * q' = a' * q := by zify; linarith
  have h5 : q ∣ q' := ha.symm.dvd_of_dvd_mul_left ⟨a', by rw [h4, mul_comm]⟩
  have h6 : q' ∣ q := ha'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← h4, mul_comm]⟩
  have h7 := Nat.dvd_antisymm h5 h6
  subst h7
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h4⟩

/-- Standing hypotheses on one block. -/
structure Block (N h : ℕ) (B : ℕ) (eta : ℝ) : Prop where
  lconst : ∀ j, j < h → L (N + 2 * j) = L N
  mono : ∀ i j, i ≤ j → j < h → rho (N + 2 * j) ≤ rho (N + 2 * i)
  small : ∀ j, j < h → rho (N + 2 * j) ≤ eta
  qb : ∀ j, j < h → Q (N + 2 * j) ≤ B
  two : 2 ≤ L N
  eb : 8 * eta * B ≤ 1

theorem arcs_convex {N h B : ℕ} {eta : ℝ} (H : Block N h B eta) (t : ℝ) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k < h) (hi : t ∈ M (N + 2 * i)) (hk' : t ∈ M (N + 2 * k)) : t ∈ M (N + 2 * j) := by
  rw [M_iff] at hi hk' ⊢
  obtain ⟨q, a, h1, h2, h3, h4, h5, h6⟩ := hi
  obtain ⟨q', a', h1', h2', h3', h4', h5', h6'⟩ := hk'
  have hqr : (0 : ℝ) < q := by exact_mod_cast h2
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast h2'
  have hqB : (q : ℝ) ≤ B := by exact_mod_cast h3.trans (H.qb i (by omega))
  have hqB' : (q' : ℝ) ≤ B := by exact_mod_cast h3'.trans (H.qb k hk)
  have he0 : 0 ≤ eta := by
    have h7 : 0 ≤ rho (N + 2 * k) / q' := (abs_nonneg _).trans h6'
    have h8 : 0 ≤ rho (N + 2 * k) := by
      by_contra hc; push Not at hc
      have := div_neg_of_neg_of_pos hc hqr'
      linarith
    exact h8.trans (H.small k hk)
  have heq : q = q' ∧ a = a' := by
    refine frac_sep h2 h2' h5 h5' ?_
    have e1 : |t - (a : ℝ) / q| ≤ eta / q := h6.trans (by have := H.small i (by omega); gcongr)
    have e2 : |t - (a' : ℝ) / q'| ≤ eta / q' := h6'.trans (by have := H.small k hk; gcongr)
    have e3 : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ eta / q + eta / q' := by
      have := abs_sub_le ((a : ℝ) / q) t ((a' : ℝ) / q')
      rw [abs_sub_comm ((a : ℝ) / q) t] at this
      linarith
    refine e3.trans_lt ?_
    rw [div_add_div _ _ hqr.ne' hqr'.ne', div_lt_div_iff_of_pos_right (mul_pos hqr hqr')]
    have := H.eb
    nlinarith
  obtain ⟨rfl, rfl⟩ := heq
  refine ⟨q, a, ?_, h2, h3.trans (Q_mono (by omega)), h4, h5, h6'.trans ?_⟩
  · rw [H.lconst j (by omega), ← H.lconst i (by omega)]; exact h1
  · have := H.mono j k hjk hk
    gcongr

theorem VM_geo {N h B : ℕ} {eta : ℝ} (H : Block N h B eta) (x t d : ℝ) (hd : 0 < d)
    (hm : ∀ m : ℤ, d ≤ |2 * (t - x) - m|) : ‖VM N h x t‖ ≤ 1 / (2 * d) := by
  classical
  obtain ⟨u, v, huv⟩ := convex_Ico h (fun j => t ∈ M (N + 2 * j)) (fun i j k h1 h2 h3 h4 h5 =>
    arcs_convex H t i j k h1 h2 h3 h4 h5)
  unfold VM
  have h0 : (range h).filter (fun j => t ∈ M (N + 2 * j)) = Ico u v := by rw [← huv]
  rw [h0]
  have h1 : ∀ j : ℕ, e (-((N + 2 * j : ℕ) : ℝ) * (t - x)) = e (-(N : ℝ) * (t - x) + (j : ℝ) * (-(2 * (t - x)))) := by
    intro j; congr 1; push_cast; ring
  simp_rw [h1]
  refine geo _ _ d hd (fun m => ?_) u v
  have := hm (-m)
  rw [show -(2 * (t - x)) - (m : ℝ) = -(2 * (t - x) - ((-m : ℤ) : ℝ)) by push_cast; ring, abs_neg]
  exact this

theorem VA_geo (N h : ℕ) (x t d : ℝ) (hd : 0 < d)
    (hm : ∀ m : ℤ, d ≤ |2 * (t - x) - m|) : ‖VA N h x t‖ ≤ 1 / (2 * d) := by
  unfold VA
  rw [range_eq_Ico]
  have h1 : ∀ j : ℕ, e (-((N + 2 * j : ℕ) : ℝ) * (t - x)) = e (-(N : ℝ) * (t - x) + (j : ℝ) * (-(2 * (t - x)))) := by
    intro j; congr 1; push_cast; ring
  simp_rw [h1]
  refine geo _ _ d hd (fun m => ?_) 0 h
  have := hm (-m)
  rw [show -(2 * (t - x)) - (m : ℝ) = -(2 * (t - x) - ((-m : ℤ) : ℝ)) by push_cast; ring, abs_neg]
  exact this

/-- Untwisted block sum over the arcs is tiny. -/
theorem VM_zero {N h B : ℕ} {eta : ℝ} (H : Block N h B eta) (hB : 1 ≤ B) (t : ℝ) : ‖VM N h 0 t‖ ≤ B := by
  classical
  by_cases hne : ∃ j, j < h ∧ t ∈ M (N + 2 * j)
  · obtain ⟨j, hj, ht⟩ := hne
    rw [M_iff] at ht
    obtain ⟨q, a, h1, h2, h3, h4, h5, h6⟩ := ht
    have hqr : (0 : ℝ) < q := by exact_mod_cast h2
    have hqB : (q : ℝ) ≤ B := by exact_mod_cast h3.trans (H.qb j hj)
    have hq3 : 3 ≤ q := by have := H.two; have := H.lconst j hj; omega
    have hs := H.small j hj
    have hbr : (1 : ℝ) ≤ B := by exact_mod_cast hB
    refine (VM_geo H 0 t (1 / (2 * q)) (by positivity) (fun m => ?_)).trans ?_
    · have h7 : 1 / (q : ℝ) ≤ |2 * ((a : ℝ) / q) - m| := by
        have h8 : 2 * ((a : ℝ) / q) - m = ((2 * (a : ℤ) - m * q : ℤ) : ℝ) / q := by push_cast; field_simp
        rw [h8, abs_div, abs_of_pos hqr]
        gcongr
        have h9 : 2 * (a : ℤ) - m * q ≠ 0 := by
          intro h0
          have h10 : (q : ℤ) ∣ 2 * (a : ℤ) := ⟨m, by linarith [mul_comm m (q : ℤ)]⟩
          have h11 : q ∣ 2 * a := by exact_mod_cast h10
          have h12 : q ∣ 2 := (h5.symm).dvd_of_dvd_mul_right h11
          have := Nat.le_of_dvd (by norm_num) h12
          omega
        have h13 := Int.one_le_abs h9
        exact_mod_cast h13
      have h14 : |t - (a : ℝ) / q| ≤ eta / q := h6.trans (by gcongr)
      have h15 : |2 * ((a : ℝ) / q) - m| ≤ |2 * (t - 0) - m| + 2 * |t - (a : ℝ) / q| := by
        have := abs_sub_abs_le_abs_sub (2 * ((a : ℝ) / q) - m) (2 * (t - 0) - m)
        rw [show 2 * ((a : ℝ) / q) - m - (2 * (t - 0) - m) = -(2 * (t - (a : ℝ) / q)) by ring, abs_neg, abs_mul,
          abs_two] at this
        linarith
      have h16 : 2 * (eta / q) ≤ 1 / (2 * q) := by
        rw [show 2 * (eta / q) = (4 * eta) / (2 * q) by field_simp; ring]
        gcongr
        have := H.eb
        by_cases he : 0 ≤ eta
        · nlinarith
        · push Not at he; linarith
      have h17 : 1 / (q : ℝ) = 1 / (2 * q) + 1 / (2 * q) := by field_simp; norm_num
      linarith
    · rw [show 1 / (2 * (1 / (2 * (q : ℝ)))) = q by field_simp]
      exact hqB
  · have h0 : VM N h 0 t = 0 := by
      unfold VM
      rw [filter_false_of_mem]
      · simp
      · intro j hj ht; exact hne ⟨j, mem_range.1 hj, ht⟩
    rw [h0, norm_zero]; positivity

theorem core_mem {n q a : ℕ} {m : ℤ} {t delta : ℝ} (hq : q.Prime) (hq3 : 3 ≤ q) (ha0 : 0 < a) (haq : a < q)
    (hL : L n < q) (hQ : 2 * q ≤ Q n) (hd : 2 * q * delta < 1) (hrho : 2 * q * delta ≤ rho n)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hm : |2 * (t - (a : ℝ) / q) - m| < 2 * delta) : t ∈ M n := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq.pos
  set b : ℤ := 2 * a + m * q with hb
  have h1 : |t - (b : ℝ) / (2 * q)| < delta := by
    have h2 : 2 * (t - (a : ℝ) / q) - m = 2 * (t - (b : ℝ) / (2 * q)) := by
      rw [hb]; push_cast; field_simp; ring
    rw [h2, abs_mul, abs_two] at hm
    linarith
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  have h5 : (b : ℝ) / (2 * q) * (2 * q) = b := by field_simp
  have hb0 : 0 ≤ b := by
    have : (-1 : ℝ) < b := by nlinarith
    have : (-1 : ℤ) < b := by exact_mod_cast this
    omega
  have hb1 : b ≤ 2 * q := by
    have : (b : ℝ) < 2 * q + 1 := by nlinarith
    have : b < 2 * (q : ℤ) + 1 := by exact_mod_cast this
    omega
  have hqb : ¬ (q : ℤ) ∣ b := by
    intro h
    have h6 : (q : ℤ) ∣ 2 * (a : ℤ) := by
      have h7 : (q : ℤ) ∣ m * q := Dvd.intro_left m rfl
      have := dvd_sub h h7
      rwa [hb, add_sub_cancel_right] at this
    have h8 : q ∣ 2 * a := by exact_mod_cast h6
    rcases (hq.dvd_mul).1 h8 with h9 | h9
    · have := Nat.le_of_dvd (by norm_num) h9; omega
    · have := Nat.le_of_dvd ha0 h9; omega
  obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le hb0
  have hqB : ¬ q ∣ B := by rw [hB] at hqb; exact_mod_cast hqb
  rw [hB] at h1 hb1
  have hrad : delta ≤ rho n / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [M_iff]
  rcases Nat.even_or_odd' B with ⟨k, hk | hk⟩
  · refine ⟨q, k, hL, by omega, by omega, by omega, ?_, ?_⟩
    · refine ((Nat.Prime.coprime_iff_not_dvd hq).2 ?_).symm
      intro h; exact hqB (by rw [hk]; exact Dvd.dvd.mul_left h 2)
    · have h6 : (((B : ℕ) : ℤ) : ℝ) / (2 * q) = (k : ℝ) / q := by rw [hk]; push_cast; field_simp
      rw [h6] at h1
      have h7 : rho n / (2 * q) ≤ rho n / q := by
        have h8 : 0 ≤ rho n := by unfold rho; positivity
        apply div_le_div_of_nonneg_left h8 hqr; linarith
      linarith
  · refine ⟨2 * q, B, by omega, by omega, hQ, by omega, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · rw [hk]; exact (Nat.coprime_mul_left_add_left _ _ _).2 (Nat.coprime_one_left 2)
      · exact ((Nat.Prime.coprime_iff_not_dvd hq).2 hqB).symm
    · push_cast at h1 ⊢
      linarith

theorem VD {N h B q a : ℕ} {eta delta : ℝ} (H : Block N h B eta) (hq : q.Prime) (hq3 : 3 ≤ q) (ha0 : 0 < a)
    (haq : a < q) (hL : L N < q) (hQ : 2 * q ≤ Q N) (hdp : 0 < delta) (hd : 2 * q * delta < 1)
    (hrho : ∀ j, j < h → 2 * q * delta ≤ rho (N + 2 * j)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖VA N h ((a : ℝ) / q) t - VM N h ((a : ℝ) / q) t‖ ≤ 1 / (2 * delta) := by
  classical
  by_cases hm : ∀ m : ℤ, 2 * delta ≤ |2 * (t - (a : ℝ) / q) - m|
  · have h1 := VA_geo N h ((a : ℝ) / q) t (2 * delta) (by positivity) hm
    have h2 := VM_geo H ((a : ℝ) / q) t (2 * delta) (by positivity) hm
    have h3 : 1 / (2 * (2 * delta)) + 1 / (2 * (2 * delta)) = 1 / (2 * delta) := by field_simp; norm_num
    exact (norm_sub_le _ _).trans (by linarith)
  · push Not at hm
    obtain ⟨m, hm⟩ := hm
    have h0 : VM N h ((a : ℝ) / q) t = VA N h ((a : ℝ) / q) t := by
      unfold VM VA
      rw [filter_true_of_mem]
      intro j hj
      have hj' := mem_range.1 hj
      refine core_mem hq hq3 ha0 haq ?_ (hQ.trans (Q_mono (by omega))) hd (hrho j hj') ht0 ht1 hm
      rw [H.lconst j hj']; exact hL
    rw [h0, sub_self, norm_zero]; positivity

/-- The block estimate. -/
theorem blockEst {N h B q a T : ℕ} {eta delta lam : ℝ} (H : Block N h B eta) (hB : 1 ≤ B) (hT : T = N + 2 * h)
    (hN : Even N) (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re)
    (hq : q.Prime) (hq3 : 3 ≤ q) (ha0 : 0 < a)
    (haq : a < q) (hL : L N < q) (hQ : 2 * q ≤ Q N) (hdp : 0 < delta) (hd : 2 * q * delta < 1)
    (hrho : ∀ j, j < h → 2 * q * delta ≤ rho (N + 2 * j)) (hlam : 0 < lam) :
    ‖∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * ((a : ℝ) / q))‖ ≤
      (B + 1 / (2 * delta)) * (T * Real.log T ^ 2) +
        2 * (h * (lam * (2 * h * Real.log T ^ 2) + (4 * T * Real.log T ^ 2) / lam)) := by
  set x : ℝ := (a : ℝ) / q
  set E : ℝ := lam * (2 * h * Real.log T ^ 2) + (4 * T * Real.log T ^ 2) / lam with hE
  have hfr : ∀ j ∈ range h, ‖c (N + 2 * j) - cs T (N + 2 * j)‖ ≤ E := by
    intro j hj
    have hj' := mem_range.1 hj
    refine (freeze T (N + 2 * j) (by omega) lam hlam).trans ?_
    have h1 : ((T : ℝ) - ((N + 2 * j : ℕ) : ℝ)) ≤ 2 * h := by
      rw [hT]; push_cast; have : (0 : ℝ) ≤ j := by positivity
      linarith
    have h2 : 0 ≤ Real.log T ^ 2 := sq_nonneg _
    rw [hE]
    gcongr
  have hsumE : ∀ u : ℕ → ℂ, (∀ j, ‖u j‖ = 1) →
      ‖∑ j ∈ range h, c (N + 2 * j) * u j - ∑ j ∈ range h, cs T (N + 2 * j) * u j‖ ≤ h * E := by
    intro u hu
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∑ j ∈ range h, ‖c (N + 2 * j) * u j - cs T (N + 2 * j) * u j‖ ≤ ∑ j ∈ range h, E := by
      refine sum_le_sum fun j hj => ?_
      rw [← sub_mul, norm_mul, hu, mul_one]
      exact hfr j hj
    simpa using this
  have hTl : 0 ≤ (T : ℝ) * Real.log T ^ 2 := by positivity
  -- untwisted
  have hA : ‖∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * 0)‖ ≤ B * (T * Real.log T ^ 2) := by
    rw [sum_cs]
    exact weighted T _ B (by positivity) fun t _ _ => VM_zero H hB t
  have hA' : ‖∑ j ∈ range h, c (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * 0)‖ ≤ B * (T * Real.log T ^ 2) + h * E := by
    have h1 := hsumE (fun j => e (((N + 2 * j : ℕ) : ℝ) * 0)) (fun j => norm_e _)
    have h2 := norm_sub_norm_le (∑ j ∈ range h, c (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * 0))
      (∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * 0))
    linarith
  have hS : ∑ j ∈ range h, ‖c (N + 2 * j)‖ ≤ B * (T * Real.log T ^ 2) + h * E := by
    have h1 : ((∑ j ∈ range h, ‖c (N + 2 * j)‖ : ℝ) : ℂ) = ∑ j ∈ range h, c (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * 0) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_zero, e_zero, mul_one]
      exact c_norm (hpos _ (by rw [Nat.even_add]; simp [hN]))
    rw [← h1, Complex.norm_real] at hA'
    exact (le_abs_self _).trans hA'
  -- twisted
  have hC : ‖∑ j ∈ range h, c (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x)‖ ≤ B * (T * Real.log T ^ 2) + h * E := by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hS)
    refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_e, mul_one]
  have hC' : ‖∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x)‖ ≤
      B * (T * Real.log T ^ 2) + h * E + h * E := by
    have h1 := hsumE (fun j => e (((N + 2 * j : ℕ) : ℝ) * x)) (fun j => norm_e _)
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x))
      (∑ j ∈ range h, c (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x))
    linarith
  have hD : ‖∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) -
      ∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x)‖ ≤ 1 / (2 * delta) * (T * Real.log T ^ 2) := by
    rw [sum_cs, sum_r T N h x (by omega), ← intervalIntegral.integral_sub (VA_int T N h x) (VM_int T N h x)]
    simp_rw [← mul_sub]
    exact weighted T _ _ (by positivity) fun t ht0 ht1 => VD H hq hq3 ha0 haq hL hQ hdp hd hrho t ht0 ht1
  have h2 := norm_sub_norm_le (∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x))
    (∑ j ∈ range h, cs T (N + 2 * j) * e (((N + 2 * j : ℕ) : ℝ) * x))
  linarith

theorem log_block (i a u : ℕ) (hi : 1 ≤ i) (hu : u < 2 ^ a) : Nat.log 2 (i * 2 ^ a + u) = Nat.log 2 i + a := by
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · have h1 := Nat.pow_log_le_self 2 (show i ≠ 0 by omega)
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (2 ^ a) h1]
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) i
    have h2 : i + 1 ≤ 2 ^ (Nat.log 2 i + 1) := h1
    have h3 := Nat.mul_le_mul_right (2 ^ a) h2
    rw [← pow_add] at h3
    rw [show Nat.log 2 i + a + 1 = Nat.log 2 i + 1 + a by ring]
    nlinarith

theorem rpow_div (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ (1 / 6 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(5 / 6) : ℝ) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (-(5 / 6) : ℝ) = 1 / 6 - 1 by norm_num, Real.rpow_sub_one hnr.ne']

theorem rho_eq (n : ℕ) (hn : 0 < n) : rho n = (L n : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) := by
  unfold rho; rw [mul_div_assoc, rpow_div n hn]

theorem r_nonneg (n : ℕ) : 0 ≤ r n := sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (w_nonneg _)

theorem r_le {n T : ℕ} (h : n ≤ T) : r n ≤ (n + 1) * Real.log T ^ 2 := by
  unfold r
  have : ∑ k ∈ range (n + 1), w k * w (n - k) ≤ ∑ k ∈ range (n + 1), Real.log T ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    have := mem_range.1 hk
    rw [sq]
    exact mul_le_mul (w_le (by omega)) (w_le (by omega)) (w_nonneg _) (Real.log_natCast_nonneg T)
  simpa using this

theorem r_odd {n T : ℕ} (h : n ≤ T) (ho : ¬ Even n) : r n ≤ 2 * Real.log T ^ 2 := by
  unfold r
  have hl : 0 ≤ Real.log T ^ 2 := sq_nonneg _
  have h1 : ∑ k ∈ range (n + 1), w k * w (n - k) ≤
      ∑ k ∈ range (n + 1), ((if k = 2 then Real.log T ^ 2 else 0) + (if k = n - 2 then Real.log T ^ 2 else 0)) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    have h0 : w k * w (n - k) ≤ Real.log T ^ 2 := by
      rw [sq]
      exact mul_le_mul (w_le (by omega)) (w_le (by omega)) (w_nonneg _) (Real.log_natCast_nonneg T)
    by_cases hk2 : k = 2
    · rw [ite_eq_left hk2]; split_ifs <;> linarith
    · rw [ite_eq_right hk2, zero_add]
      by_cases hk3 : k = n - 2
      · rw [ite_eq_left hk3]; exact h0
      · rw [ite_eq_right hk3]
        have : w k = 0 ∨ w (n - k) = 0 := by
          by_contra hc
          push Not at hc
          have p1 : k.Prime := by by_contra hp; exact hc.1 (by simp [w, hp])
          have p2 : (n - k).Prime := by by_contra hp; exact hc.2 (by simp [w, hp])
          have o1 := p1.odd_of_ne_two hk2
          have o2 := p2.odd_of_ne_two (by omega)
          apply ho
          have := o1.add_odd o2
          rwa [Nat.add_sub_cancel' (by omega)] at this
        rcases this with h' | h' <;> rw [h'] <;> simp
  refine h1.trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  split_ifs <;> linarith

theorem sum_even_odd (u : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ range (2 * m), u n = ∑ j ∈ range m, u (2 * j) + ∑ j ∈ range m, u (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

theorem sum_blocks (u : ℕ → ℂ) (h i0 i1 : ℕ) (hi : i0 ≤ i1) :
    ∑ n ∈ Ico (i0 * h) (i1 * h), u n = ∑ i ∈ Ico i0 i1, ∑ j ∈ range h, u (i * h + j) := by
  induction i1, hi using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, ← ih, ← sum_Ico_consecutive u (Nat.mul_le_mul_right h hm) (Nat.mul_le_mul_right h (Nat.le_succ m))]
    congr 1
    rw [Nat.succ_mul, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Pairs with sum below `R` grouped by their sum. -/
theorem pair_group (R : ℕ) (g : ℕ → ℂ) :
    ∑ k ∈ range R, ∑ l ∈ (range R).filter (fun l => k + l < R), ((w k * w l : ℝ) : ℂ) * g (k + l) =
      ∑ n ∈ range R, ((r n : ℝ) : ℂ) * g n := by
  have h1 : ∀ k ∈ range R, ∑ l ∈ (range R).filter (fun l => k + l < R), ((w k * w l : ℝ) : ℂ) * g (k + l) =
      ∑ n ∈ (range R).filter (fun n => k ≤ n), ((w k * w (n - k) : ℝ) : ℂ) * g n := by
    intro k _
    refine sum_bij' (fun l _ => k + l) (fun n _ => n - k) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
    · intro n hn; simp only [mem_filter, mem_range] at hn ⊢; omega
    · intro l hl; simp
    · intro n hn; simp only [mem_filter, mem_range] at hn; omega
    · intro l hl; simp
  rw [sum_congr rfl h1]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.1 hn
  rw [← sum_filter]
  unfold r
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr ?_ fun k _ => rfl
  ext k; simp only [mem_filter, mem_range]; omega

def P (R : ℕ) (X : ℝ) (x : ℝ) : ℂ := ∑ k ∈ range R, ((w k : ℝ) : ℂ) * (e ((k : ℝ) * x) * ((Real.exp (-((k : ℝ) / X)) : ℝ) : ℂ))

def g (X x : ℝ) (n : ℕ) : ℂ := e ((n : ℝ) * x) * ((Real.exp (-((n : ℝ) / X)) : ℝ) : ℂ)

theorem g_add (X x : ℝ) (k l : ℕ) : g X x (k + l) = g X x k * g X x l := by
  unfold g
  rw [show ((k + l : ℕ) : ℝ) * x = (k : ℝ) * x + (l : ℝ) * x by push_cast; ring, e_add,
    show -(((k + l : ℕ) : ℝ) / X) = -((k : ℝ) / X) + -((l : ℝ) / X) by push_cast; ring, Real.exp_add]
  push_cast; ring

theorem norm_g (X x : ℝ) (n : ℕ) : ‖g X x n‖ = Real.exp (-((n : ℝ) / X)) := by
  unfold g
  rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem P_sq (R T : ℕ) (hRT : R ≤ T) (X x : ℝ) (hX : 0 < X) :
    ‖P R X x ^ 2 - ∑ n ∈ range R, ((r n : ℝ) : ℂ) * g X x n‖ ≤ Real.exp (-((R : ℝ) / X)) * (R * Real.log T) ^ 2 := by
  have h1 : P R X x ^ 2 = ∑ k ∈ range R, ∑ l ∈ range R, ((w k * w l : ℝ) : ℂ) * g X x (k + l) := by
    unfold P
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [g_add]; unfold g; push_cast; ring
  rw [h1, ← pair_group, ← sum_sub_distrib]
  have h2 : ∀ k ∈ range R, ‖∑ l ∈ range R, ((w k * w l : ℝ) : ℂ) * g X x (k + l) -
      ∑ l ∈ (range R).filter (fun l => k + l < R), ((w k * w l : ℝ) : ℂ) * g X x (k + l)‖ ≤
      R * (Real.log T ^ 2 * Real.exp (-((R : ℝ) / X))) := by
    intro k hk
    have hk' := mem_range.1 hk
    rw [← sum_filter_add_sum_filter_not (range R) (fun l => k + l < R), add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∑ l ∈ (range R).filter (fun l => ¬ k + l < R), ‖((w k * w l : ℝ) : ℂ) * g X x (k + l)‖ ≤
        ∑ l ∈ (range R).filter (fun l => ¬ k + l < R), Real.log T ^ 2 * Real.exp (-((R : ℝ) / X)) := by
      refine sum_le_sum fun l hl => ?_
      simp only [mem_filter, mem_range] at hl
      rw [norm_mul, norm_g, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (w_nonneg _) (w_nonneg _)), sq]
      refine mul_le_mul (mul_le_mul (w_le (by omega)) (w_le (by omega)) (w_nonneg _) (Real.log_natCast_nonneg T)) ?_
        (Real.exp_pos _).le (mul_nonneg (Real.log_natCast_nonneg T) (Real.log_natCast_nonneg T))
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : R ≤ k + l := by omega
      gcongr
    refine h3.trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have := card_filter_le (range R) (fun l => ¬ k + l < R)
    rw [card_range] at this
    exact_mod_cast this
  refine (norm_sum_le _ _).trans ((sum_le_sum h2).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Summing over all residues kills everything except the multiples of `q`. -/
theorem sum_P {q : ℕ} (hq : q.Prime) (R T : ℕ) (hRT : R ≤ T) (X : ℝ) (hX : 0 < X) :
    ‖∑ a ∈ range q, P R X ((a : ℝ) / q)‖ ≤ q * Real.log T := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold P
  rw [sum_comm]
  have h1 : ∀ k ∈ range R, ∑ a ∈ range q, ((w k : ℝ) : ℂ) * (e ((k : ℝ) * ((a : ℝ) / q)) *
      ((Real.exp (-((k : ℝ) / X)) : ℝ) : ℂ)) = if k = q then
        ((w k : ℝ) : ℂ) * ((q : ℂ) * ((Real.exp (-((k : ℝ) / X)) : ℝ) : ℂ)) else 0 := by
    intro k _
    rw [← mul_sum, ← sum_mul]
    by_cases hkq : k = q
    · rw [ite_eq_left hkq]
      have : ∀ a ∈ range q, e ((k : ℝ) * ((a : ℝ) / q)) = 1 := by
        intro a _
        rw [hkq, show (q : ℝ) * ((a : ℝ) / q) = ((a : ℤ) : ℝ) by push_cast; field_simp]
        exact e_int _
      rw [sum_congr rfl this]; simp
    · rw [ite_eq_right hkq]
      by_cases hp : k.Prime
      · have hgeo : ∑ a ∈ range q, e ((k : ℝ) * ((a : ℝ) / q)) = 0 := by
          have hpow : ∀ a ∈ range q, e ((k : ℝ) * ((a : ℝ) / q)) = e ((k : ℝ) / q) ^ a := by
            intro a _
            induction a with
            | zero => simp [e_zero]
            | succ a ih =>
              rw [pow_succ]
              have h' : e ((k : ℝ) * (((a + 1 : ℕ) : ℝ) / q)) = e ((k : ℝ) * ((a : ℝ) / q)) * e ((k : ℝ) / q) := by
                rw [← e_add]; congr 1; push_cast; ring
              rw [h']
              by_cases haq : a ∈ range q
              · rw [ih haq]
              · exfalso; have := mem_range.1 ‹a + 1 ∈ range q›; exact haq (mem_range.2 (by omega))
          rw [sum_congr rfl hpow]
          have hne : e ((k : ℝ) / q) ≠ 1 := by
            unfold e
            rw [Ne, Complex.exp_eq_one_iff]
            rintro ⟨n, hn⟩
            have h2 : ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
              have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by push_cast; ring :
                (n : ℂ) * (2 * Real.pi * Complex.I) = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
              exact this
            have h3 : 2 * Real.pi * ((k : ℝ) / q) = n * (2 * Real.pi) := by exact_mod_cast h2
            have h4 : (k : ℝ) / q = n := by
              have : (2 * Real.pi) ≠ 0 := by positivity
              exact mul_left_cancel₀ this (by linarith)
            rw [div_eq_iff hqr.ne'] at h4
            have h5 : (k : ℤ) = n * q := by exact_mod_cast h4
            have h6 : (q : ℤ) ∣ (k : ℤ) := Dvd.intro_left n h5.symm
            have h7 : q ∣ k := by exact_mod_cast h6
            exact hkq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h7).symm
          rw [geom_sum_eq hne]
          have : e ((k : ℝ) / q) ^ q = 1 := by
            unfold e
            rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
            refine ⟨k, ?_⟩
            have : (q : ℂ) ≠ 0 := by exact_mod_cast hqr.ne'
            push_cast; field_simp
          rw [this]; simp
        rw [hgeo]; simp
      · have : w k = 0 := by simp [w, hp]
        rw [this]; simp
  rw [sum_congr rfl h1, sum_ite_eq']
  split_ifs with hqR
  · have hqR' := mem_range.1 hqR
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (w_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : w q ≤ Real.log T := w_le (by omega)
    have h3 : Real.exp (-((q : ℝ) / X)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ (q : ℝ) / X := by positivity
      linarith
    have h4 := w_nonneg q
    have h5 := Real.exp_pos (-((q : ℝ) / X))
    nlinarith [mul_le_mul_of_nonneg_left h3 hqr.le, mul_nonneg h4 hqr.le]
  · rw [norm_zero]; exact mul_nonneg hqr.le (Real.log_natCast_nonneg T)

/-- Numerical scale. -/
structure Scale (D κ : ℕ) : Prop where
  def_ : D = 2 ^ 60
  hh2 : 2 * κ = D ^ 180

theorem Scale.big {D κ : ℕ} (s : Scale D κ) : 10 ^ 17 ≤ D := by rw [s.def_]; norm_num

theorem Scale.posN {D κ : ℕ} (s : Scale D κ) : 0 < D := lt_of_lt_of_le (by norm_num) s.big

theorem Scale.twoN {D κ : ℕ} (s : Scale D κ) : 2 ≤ D := le_trans (by norm_num) s.big

theorem Scale.bigr {D κ : ℕ} (s : Scale D κ) : (10 : ℝ) ^ 17 ≤ D := by exact_mod_cast s.big

theorem Scale.pow200 {D κ : ℕ} (s : Scale D κ) : D ^ 200 = 2 ^ 12000 := by rw [s.def_, ← pow_mul]

theorem Scale.pow180 {D κ : ℕ} (s : Scale D κ) : D ^ 180 = 2 ^ 10800 := by rw [s.def_, ← pow_mul]

theorem Scale.logT {D κ : ℕ} (s : Scale D κ) {T : ℕ} (hT : T ≤ D ^ 200) : Real.log T ≤ 12000 := by
  rcases Nat.eq_zero_or_pos T with h | h
  · subst h; simp
  · have h1 : (T : ℝ) ≤ (2 : ℝ) ^ 12000 := by
      rw [s.pow200] at hT; exact_mod_cast hT
    have h2 := Real.log_le_log (by exact_mod_cast h) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    linarith

theorem Scale.logsq {D κ : ℕ} (s : Scale D κ) {T : ℕ} (hT : T ≤ D ^ 200) : Real.log T ^ 2 ≤ D := by
  have h1 := s.logT hT
  have h2 := Real.log_natCast_nonneg T
  have h3 := s.bigr
  nlinarith

theorem Scale.log2 {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn : n + 2 < D ^ 200) : Nat.log 2 (n + 2) < 12000 := by
  refine Nat.log_lt_of_lt_pow (by omega) ?_
  rw [← s.pow200]; exact hn

theorem Scale.Lsmall {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn : n + 2 < D ^ 200) : L n < 2 ^ 59 := by
  have h := s.log2 hn
  unfold L
  calc Nat.log 2 (n + 2) ^ 2 < 12000 ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    _ ≤ 2 ^ 59 := by norm_num

theorem rpow_pow (x : ℝ) (hx : 0 < x) (m : ℕ) (y : ℝ) : (x ^ m) ^ y = x ^ ((m : ℝ) * y) := by
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx.le]

theorem Scale.pos {D κ : ℕ} (s : Scale D κ) : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) s.bigr

theorem Scale.one {D κ : ℕ} (s : Scale D κ) : (1 : ℝ) ≤ D := le_trans (by norm_num) s.bigr

theorem Scale.rho_small {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn : n + 2 < D ^ 200) (hn' : D ^ 192 ≤ n) :
    rho n ≤ 1 / (D : ℝ) ^ 100 := by
  have hD := s.pos
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by exact_mod_cast hD)) hn'
  have hnr : ((D : ℝ)) ^ 192 ≤ n := by exact_mod_cast hn'
  have h1 : (n : ℝ) ^ (-(5 / 6) : ℝ) ≤ ((D : ℝ) ^ 160)⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hnr (by norm_num)).trans (le_of_eq ?_)
    rw [rpow_pow _ hD, ← Real.rpow_natCast, ← Real.rpow_neg hD.le]
    norm_num
  have h2 : (L n : ℝ) ≤ D := by
    have h3 := s.Lsmall hn
    have h4 : L n ≤ D := by rw [s.def_]; exact h3.le.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact_mod_cast h4
  rw [rho_eq n hn0]
  calc (L n : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) ≤ D * ((D : ℝ) ^ 160)⁻¹ :=
        mul_le_mul h2 h1 (by positivity) hD.le
    _ = 1 / (D : ℝ) ^ 159 := by field_simp
    _ ≤ 1 / (D : ℝ) ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ s.one (by norm_num))

theorem Scale.rho_large {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn : n + 2 < D ^ 200) (hn' : D ^ 192 ≤ n) :
    1 / (D : ℝ) ^ 170 ≤ rho n := by
  have hD := s.pos
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by exact_mod_cast hD)) hn'
  have hnr : (n : ℝ) ≤ (D : ℝ) ^ 204 := by
    have h1 : n ≤ D ^ 200 := by omega
    have h2 : (n : ℝ) ≤ (D : ℝ) ^ 200 := by exact_mod_cast h1
    exact h2.trans (pow_le_pow_right₀ s.one (by norm_num))
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ((D : ℝ) ^ 170)⁻¹ ≤ (n : ℝ) ^ (-(5 / 6) : ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hnp hnr (by norm_num))
    rw [rpow_pow _ hD, ← Real.rpow_natCast, ← Real.rpow_neg hD.le]
    norm_num
  have h2 : (1 : ℝ) ≤ L n := by
    have h3 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have h4 : 1 ≤ L n := Nat.one_le_pow _ _ h3
    exact_mod_cast h4
  rw [rho_eq n hn0, one_div]
  exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hnp.le _) h2)

theorem Scale.Q_small {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn : n + 2 < D ^ 200) : Q n ≤ D ^ 40 := by
  have hD := s.pos
  unfold Q
  refine Nat.floor_le_of_le ?_
  have h1 : n ≤ D ^ 200 := by omega
  have h2 : (n : ℝ) ≤ (D : ℝ) ^ 200 := by exact_mod_cast h1
  refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans (le_of_eq ?_)
  rw [rpow_pow _ hD]
  push_cast
  rw [show (200 : ℝ) * (1 / 5) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem Scale.Q_large {D κ : ℕ} (s : Scale D κ) {n : ℕ} (hn' : D ^ 190 ≤ n) : 2 * D ≤ Q n := by
  have hD := s.pos
  unfold Q
  refine Nat.le_floor ?_
  have h2 : (D : ℝ) ^ 190 ≤ n := by exact_mod_cast hn'
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h2 (by norm_num))
  rw [rpow_pow _ hD]
  push_cast
  rw [show (190 : ℝ) * (1 / 5) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 2 * (D : ℝ) ≤ D * D := mul_le_mul_of_nonneg_right (le_trans (by norm_num) s.bigr) hD.le
    _ = (D : ℝ) ^ 2 := by ring
    _ ≤ (D : ℝ) ^ 38 := pow_le_pow_right₀ s.one (by norm_num)

theorem Scale.kpos {D κ : ℕ} (s : Scale D κ) : 0 < κ := by
  have h1 : 0 < D ^ 180 := Nat.pow_pos s.posN
  have h2 := s.hh2
  rw [← h2] at h1
  omega

theorem Scale.range_n {D κ : ℕ} (s : Scale D κ) {i j : ℕ} (h0 : D ^ 15 ≤ i) (h1 : i < D ^ 20) (hj : j < κ) :
    i * D ^ 180 - 2 + 2 * j + 2 = i * D ^ 180 + 2 * j ∧ D ^ 192 ≤ i * D ^ 180 - 2 + 2 * j ∧
      i * D ^ 180 - 2 + 2 * j + 2 < D ^ 200 ∧ 2 * j < D ^ 180 := by
  have hD := s.big
  have e1 : D ^ 195 ≤ i * D ^ 180 := by
    rw [show D ^ 195 = D ^ 15 * D ^ 180 by rw [← pow_add]]; exact Nat.mul_le_mul_right _ h0
  have e2 : (i + 1) * D ^ 180 ≤ D ^ 200 := by
    rw [show D ^ 200 = D ^ 20 * D ^ 180 by rw [← pow_add]]; exact Nat.mul_le_mul_right _ h1
  have e3 : D ^ 192 * 4 ≤ D ^ 195 := by
    rw [show D ^ 195 = D ^ 192 * D ^ 3 by rw [← pow_add]]
    refine Nat.mul_le_mul_left _ ?_
    calc 4 ≤ D := by omega
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e4 : 1 ≤ D ^ 192 := Nat.one_le_pow _ _ (by omega)
  have e5 := s.hh2
  rw [add_mul, one_mul] at e2
  generalize D ^ 192 = A at *
  generalize D ^ 195 = A1 at *
  generalize D ^ 180 = A2 at *
  generalize i * A2 = A3 at *
  generalize D ^ 200 = A4 at *
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem Scale.block {D κ : ℕ} (s : Scale D κ) {i : ℕ} (h0 : D ^ 15 ≤ i) (h1 : i < D ^ 20) :
    Block (i * D ^ 180 - 2) (κ) (D ^ 40) (1 / (D : ℝ) ^ 100) := by
  have hi : 1 ≤ i := le_trans (Nat.one_le_pow _ _ (by have := s.big; omega)) h0
  have hL : ∀ j, j < κ → L (i * D ^ 180 - 2 + 2 * j) = (Nat.log 2 i + 10800) ^ 2 := by
    intro j hj
    obtain ⟨r1, _, _, r4⟩ := s.range_n h0 h1 hj
    unfold L
    rw [r1, s.pow180, log_block i 10800 (2 * j) hi (by rw [← s.pow180]; exact r4)]
  have hpos : 0 < κ := s.kpos
  have hL0 := hL 0 hpos
  rw [mul_zero, add_zero] at hL0
  refine ⟨fun j hj => by rw [hL j hj, hL0], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hb
    obtain ⟨_, r2, _, _⟩ := s.range_n h0 h1 (lt_of_le_of_lt hab hb)
    have hD1 : 0 < D ^ 192 := Nat.pow_pos (by have := s.big; omega)
    rw [rho_eq _ (by omega), rho_eq _ (by omega), hL a (by omega), hL b hb]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by norm_num)
    · have : 0 < i * D ^ 180 - 2 + 2 * a := by omega
      exact_mod_cast this
    · have : i * D ^ 180 - 2 + 2 * a ≤ i * D ^ 180 - 2 + 2 * b := by omega
      exact_mod_cast this
  · intro j hj
    obtain ⟨_, r2, r3, _⟩ := s.range_n h0 h1 hj
    exact s.rho_small r3 r2
  · intro j hj
    obtain ⟨_, _, r3, _⟩ := s.range_n h0 h1 hj
    exact s.Q_small r3
  · rw [hL0]
    calc 2 ≤ 10800 ^ 2 := by norm_num
      _ ≤ (Nat.log 2 i + 10800) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · push_cast
    rw [show 8 * (1 / (D : ℝ) ^ 100) * (D : ℝ) ^ 40 = 8 / (D : ℝ) ^ 60 by
      have := s.pos
      rw [show (D : ℝ) ^ 100 = D ^ 40 * D ^ 60 by rw [← pow_add]]
      field_simp]
    rw [div_le_one (by have := s.pos; positivity)]
    calc (8 : ℝ) ≤ D := le_trans (by norm_num) s.bigr
      _ = (D : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (D : ℝ) ^ 60 := pow_le_pow_right₀ s.one (by norm_num)

theorem Scale.T_le {D κ : ℕ} (s : Scale D κ) {i : ℕ} (h0 : D ^ 15 ≤ i) (h1 : i < D ^ 20) :
    i * D ^ 180 - 2 + 2 * κ ≤ D ^ 200 := by
  have e2 : (i + 1) * D ^ 180 ≤ D ^ 200 := by
    rw [show D ^ 200 = D ^ 20 * D ^ 180 by rw [← pow_add]]; exact Nat.mul_le_mul_right _ h1
  have e5 := s.hh2
  have e6 : 2 ≤ i * D ^ 180 := by
    have hi : 1 ≤ i := le_trans (Nat.one_le_pow _ _ s.posN) h0
    have h3 : 2 ≤ D ^ 180 := by
      calc 2 ≤ D := s.twoN
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ 180 := Nat.pow_le_pow_right s.posN (by norm_num)
    exact le_trans h3 (Nat.le_mul_of_pos_left _ hi)
  rw [add_mul, one_mul] at e2
  generalize D ^ 180 = A2 at *
  generalize i * A2 = A3 at *
  generalize D ^ 200 = A4 at *
  omega

theorem block_num (x l h t : ℝ) (hx : (10 : ℝ) ^ 17 ≤ x) (hl0 : 0 ≤ l) (hl : l ≤ x) (hh : 2 * h = x ^ 180)
    (ht : t ≤ x ^ 200) :
    (x ^ 40 + 1 / (2 * (1 / x ^ 172))) * (t * l) +
        2 * (h * (x ^ 10 * (2 * h * l) + (4 * t * l) / x ^ 10)) ≤ x ^ 373 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have e1 : t * l ≤ x ^ 201 := by
    rw [pow_succ x 200]; exact mul_le_mul ht hl hl0 (by positivity)
  have e2 : 1 / (2 * (1 / x ^ 172)) = x ^ 172 / 2 := by field_simp
  have e3 : 2 * h * l ≤ x ^ 181 := by
    rw [hh, pow_succ x 180]; exact mul_le_mul_of_nonneg_left hl (by positivity)
  have e4 : (4 * t * l) / x ^ 10 ≤ 4 * x ^ 191 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * x ^ 191 * x ^ 10 = 4 * x ^ 201 := by rw [mul_assoc, ← pow_add]
    rw [this]; generalize x ^ 201 = z at *; linarith
  have e5 : x ^ 10 * (2 * h * l) ≤ x ^ 191 := by
    calc x ^ 10 * (2 * h * l) ≤ x ^ 10 * x ^ 181 := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = x ^ 191 := by rw [← pow_add]
  have e6 : 2 * (h * (x ^ 10 * (2 * h * l) + (4 * t * l) / x ^ 10)) ≤ 5 * x ^ 371 := by
    calc 2 * (h * (x ^ 10 * (2 * h * l) + (4 * t * l) / x ^ 10))
        = x ^ 180 * (x ^ 10 * (2 * h * l) + (4 * t * l) / x ^ 10) := by rw [← hh]; ring
      _ ≤ x ^ 180 * (5 * x ^ 191) := mul_le_mul_of_nonneg_left (by generalize x ^ 191 = z at *; linarith) (by positivity)
      _ = 5 * x ^ 371 := by rw [mul_left_comm, ← pow_add]
  have e7 : (x ^ 40 + x ^ 172 / 2) * (t * l) ≤ x ^ 241 + x ^ 373 / 2 := by
    calc (x ^ 40 + x ^ 172 / 2) * (t * l) ≤ (x ^ 40 + x ^ 172 / 2) * x ^ 201 :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = x ^ 40 * x ^ 201 + x ^ 172 * x ^ 201 / 2 := by rw [add_mul, div_mul_eq_mul_div]
      _ = x ^ 241 + x ^ 373 / 2 := by rw [← pow_add, ← pow_add]
  have e8 : x ^ 241 ≤ x ^ 371 := pow_le_pow_right₀ hx1 (by norm_num)
  have e9 : 12 * x ^ 371 ≤ x ^ 373 := by
    rw [show x ^ 373 = x ^ 2 * x ^ 371 by rw [← pow_add]]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (12 : ℝ) ≤ x := le_trans (by norm_num) hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 2 := pow_le_pow_right₀ hx1 (by norm_num)
  rw [e2]
  have e10 : 0 ≤ x ^ 371 := by positivity
  generalize x ^ 373 = A at *
  generalize x ^ 371 = A' at *
  generalize x ^ 241 = A'' at *
  linarith

set_option maxRecDepth 20000 in
theorem Scale.blockN {D κ : ℕ} (s : Scale D κ) (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re) {i q a : ℕ}
    (h0 : D ^ 15 ≤ i) (h1 : i < D ^ 20) (hq : q.Prime) (hq1 : 2 ^ 59 < q) (hq2 : q ≤ D) (ha0 : 0 < a) (haq : a < q) :
    ‖∑ j ∈ range (κ), ((r (i * D ^ 180 - 2 + 2 * j) : ℝ) : ℂ) *
      e (((i * D ^ 180 - 2 + 2 * j : ℕ) : ℝ) * ((a : ℝ) / q))‖ ≤ (D : ℝ) ^ 373 := by
  have hD := s.pos
  have hD1 := s.one
  have hk0 : 0 < κ := s.kpos
  obtain ⟨_, r2, r3, _⟩ := s.range_n h0 h1 hk0
  rw [mul_zero, add_zero] at r2 r3
  have hqr : (q : ℝ) ≤ D := by exact_mod_cast hq2
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hbig : 2 * (q : ℝ) ≤ (D : ℝ) ^ 2 := by
    rw [sq]
    calc 2 * (q : ℝ) ≤ 2 * D := by linarith
      _ ≤ D * D := mul_le_mul_of_nonneg_right (le_trans (by norm_num) s.bigr) hD.le
  have hrh : 2 * (q : ℝ) * (1 / (D : ℝ) ^ 172) ≤ 1 / (D : ℝ) ^ 170 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (D : ℝ) ^ 172 = D ^ 2 * D ^ 170 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right hbig (by positivity)
  have h1D : (1 : ℝ) < D := lt_of_lt_of_le (by norm_num) s.bigr
  have hd0 : 1 / (D : ℝ) ^ 170 < 1 := by
    rw [div_lt_one (by positivity)]
    calc (1 : ℝ) < D := h1D
      _ = (D : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (D : ℝ) ^ 170 := pow_le_pow_right₀ h1D.le (by norm_num)
  have hd1 : 2 * (q : ℝ) * (1 / (D : ℝ) ^ 172) < 1 := by
    have hg : ∀ u v : ℝ, u ≤ v → v < 1 → u < 1 := fun u v h1 h2 => lt_of_le_of_lt h1 h2
    exact hg _ _ hrh hd0
  have h40 : 1 ≤ D ^ 40 := Nat.one_le_pow _ _ s.posN
  have hDpos : 0 < D := s.posN
  have hle2 : 2 ≤ i * D ^ 180 := by
    have hi : 1 ≤ i := le_trans (Nat.one_le_pow _ _ hDpos) h0
    have h3 : 2 ≤ D ^ 180 := by
      calc 2 ≤ D := s.twoN
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ 180 := Nat.pow_le_pow_right hDpos (by norm_num)
    exact le_trans h3 (Nat.le_mul_of_pos_left _ hi)
  have hev : Even (i * D ^ 180 - 2) := by
    rw [Nat.even_sub hle2]
    refine iff_of_true ?_ even_two
    rw [← s.hh2]
    exact (even_two_mul _).mul_left _
  have hQN : 2 * q ≤ Q (i * D ^ 180 - 2) :=
    le_trans (Nat.mul_le_mul_left 2 hq2) (s.Q_large (le_trans (Nat.pow_le_pow_right hDpos (by norm_num)) r2))
  have hLN : L (i * D ^ 180 - 2) < q := (s.Lsmall r3).trans hq1
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq1.le
  have hrj : ∀ j, j < κ → 2 * (q : ℝ) * (1 / (D : ℝ) ^ 172) ≤ rho (i * D ^ 180 - 2 + 2 * j) := by
    intro j hj
    obtain ⟨_, r2', r3', _⟩ := s.range_n h0 h1 hj
    exact hrh.trans (s.rho_large r3' r2')
  have hdp : 0 < 1 / (D : ℝ) ^ 172 := by positivity
  have hlp : 0 < (D : ℝ) ^ 10 := by positivity
  have key := blockEst (T := i * D ^ 180 - 2 + 2 * κ) (s.block h0 h1) h40 rfl hev hpos hq hq3 ha0 haq hLN hQN
    hdp hd1 hrj hlp
  refine key.trans ?_
  have hT := s.T_le h0 h1
  have e2 : (2 : ℝ) * (κ : ℝ) = (D : ℝ) ^ 180 := by exact_mod_cast s.hh2
  have := block_num (D : ℝ) (Real.log ((i * D ^ 180 - 2 + 2 * κ : ℕ) : ℝ) ^ 2) (κ) ((i * D ^ 180 - 2 + 2 * κ : ℕ) : ℝ)
    s.bigr (sq_nonneg _) (s.logsq hT) e2 (by exact_mod_cast hT)
  rw [show (((D ^ 40 : ℕ)) : ℝ) = (D : ℝ) ^ 40 by push_cast; rfl]
  exact this

theorem assemble (u : ℕ → ℂ) (h i0 i1 m : ℕ) (hm : m + 1 = i1 * h) (h0 : 1 ≤ i0 * h) (hi : i0 ≤ i1) :
    ∑ n ∈ range (2 * m), u n = ∑ j ∈ range m, u (2 * j + 1) + (∑ j ∈ Ico 1 (i0 * h), u (2 * j - 2) +
      ∑ i ∈ Ico i0 i1, ∑ j ∈ range h, u (2 * (i * h + j) - 2)) := by
  rw [sum_even_odd, add_comm, ← sum_blocks (fun j => u (2 * j - 2)) h i0 i1 hi,
    sum_Ico_consecutive (fun j => u (2 * j - 2)) h0 (Nat.mul_le_mul_right h hi), ← hm]
  congr 1
  rw [sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun j _ => ?_
  congr 1; omega

theorem block_weight (N h T : ℕ) (hT : T = N + 2 * h) (X x : ℝ) (hX : 0 < X) :
    ‖∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * g X x (N + 2 * j)‖ ≤
      ‖∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x)‖ +
        h * ((T * Real.log T ^ 2) * (2 * h / X)) := by
  have hsplit : ∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * g X x (N + 2 * j) =
      ((Real.exp (-((N : ℝ) / X)) : ℝ) : ℂ) * ∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) +
      ∑ j ∈ range h, ((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) *
        ((Real.exp (-(((N + 2 * j : ℕ) : ℝ) / X)) - Real.exp (-((N : ℝ) / X)) : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold g; push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (N : ℝ) / X := by positivity
    linarith
  · refine (norm_sum_le _ _).trans ?_
    have hb : ∀ j ∈ range h, ‖((r (N + 2 * j) : ℝ) : ℂ) * e (((N + 2 * j : ℕ) : ℝ) * x) *
        ((Real.exp (-(((N + 2 * j : ℕ) : ℝ) / X)) - Real.exp (-((N : ℝ) / X)) : ℝ) : ℂ)‖ ≤
        (T * Real.log T ^ 2) * (2 * h / X) := by
      intro j hj
      have hj' := mem_range.1 hj
      rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (r_nonneg _),
        Real.norm_eq_abs]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · refine (r_le (show N + 2 * j ≤ T by omega)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : N + 2 * j + 1 ≤ T := by omega
        exact_mod_cast this
      · have e1 : Real.exp (-(((N + 2 * j : ℕ) : ℝ) / X)) = Real.exp (-((N : ℝ) / X)) * Real.exp (-(2 * (j : ℝ) / X)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have e2 := Real.add_one_le_exp (-(2 * (j : ℝ) / X))
        have e3 : 0 ≤ 2 * (j : ℝ) / X := by positivity
        have e4 : Real.exp (-(2 * (j : ℝ) / X)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        have e5 : Real.exp (-((N : ℝ) / X)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (N : ℝ) / X := by positivity
          linarith
        have e6 := Real.exp_pos (-((N : ℝ) / X))
        have e7 : 2 * (j : ℝ) / X ≤ 2 * h / X := by
          have : (j : ℝ) ≤ h := by exact_mod_cast hj'.le
          gcongr
        rw [e1, abs_le]
        constructor <;> nlinarith
    refine (sum_le_sum hb).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]

theorem exp_big (x : ℝ) (hx : (10 : ℝ) ^ 17 ≤ x) : Real.exp (-(x - 1)) * x ^ 402 ≤ x ^ 392 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h1 : x / 24 ≤ Real.exp ((x - 1) / 12) := by
    have := Real.add_one_le_exp ((x - 1) / 12)
    linarith
  have h2 : (x / 24) ^ 12 ≤ Real.exp (x - 1) := by
    calc (x / 24) ^ 12 ≤ Real.exp ((x - 1) / 12) ^ 12 := pow_le_pow_left₀ (by positivity) h1 12
      _ = Real.exp (x - 1) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : x ^ 10 ≤ Real.exp (x - 1) := by
    refine le_trans ?_ h2
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : (24 : ℝ) ^ 12 ≤ x ^ 2 := by nlinarith
    calc x ^ 10 * 24 ^ 12 ≤ x ^ 10 * x ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = x ^ 12 := by rw [← pow_add]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), show x ^ 402 = x ^ 10 * x ^ 392 by rw [← pow_add]]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

theorem final_num (x : ℝ) (hx : (10 : ℝ) ^ 17 ≤ x) :
    x ^ 201 + (x ^ 391 + x ^ 20 * (x ^ 373 + x ^ 362)) + x ^ 392 ≤ x ^ 394 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have e1 : x ^ 201 ≤ x ^ 393 := pow_le_pow_right₀ hx1 (by norm_num)
  have e2 : x ^ 391 ≤ x ^ 393 := pow_le_pow_right₀ hx1 (by norm_num)
  have e3 : x ^ 392 ≤ x ^ 393 := pow_le_pow_right₀ hx1 (by norm_num)
  have e4 : x ^ 20 * (x ^ 373 + x ^ 362) ≤ 2 * x ^ 393 := by
    have : x ^ 362 ≤ x ^ 373 := pow_le_pow_right₀ hx1 (by norm_num)
    calc x ^ 20 * (x ^ 373 + x ^ 362) ≤ x ^ 20 * (2 * x ^ 373) :=
          mul_le_mul_of_nonneg_left (by generalize x ^ 373 = z at *; generalize x ^ 362 = z' at *; linarith) (by positivity)
      _ = 2 * x ^ 393 := by rw [mul_left_comm, ← pow_add]
  have e5 : 5 * x ^ 393 ≤ x ^ 394 := by
    rw [pow_succ x 393, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hx) (by positivity)
  generalize x ^ 393 = z at *
  generalize x ^ 394 = z1 at *
  generalize x ^ 201 = z2 at *
  generalize x ^ 391 = z3 at *
  generalize x ^ 392 = z4 at *
  generalize x ^ 20 * (x ^ 373 + x ^ 362) = z5 at *
  linarith

theorem g_le_one (X x : ℝ) (hX : 0 < X) (n : ℕ) : ‖g X x n‖ ≤ 1 := by
  rw [norm_g, Real.exp_le_one_iff]
  have : 0 ≤ (n : ℝ) / X := by positivity
  linarith

theorem u_le (X x : ℝ) (hX : 0 < X) (n : ℕ) : ‖((r n : ℝ) : ℂ) * g X x n‖ ≤ r n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r_nonneg n)]
  exact mul_le_of_le_one_right (r_nonneg n) (g_le_one X x hX n)

theorem Scale.R_eq {D κ : ℕ} (s : Scale D κ) : 2 * (D ^ 20 * κ - 1) = D ^ 200 - 2 := by
  have h1 : 2 * (D ^ 20 * κ) = D ^ 200 := by
    rw [mul_left_comm, s.hh2, ← pow_add]
  generalize D ^ 20 * κ = A at *
  generalize D ^ 200 = B at *
  omega

theorem odd_part {T m : ℕ} (hT : 2 * m ≤ T) (X x : ℝ) (hX : 0 < X) :
    ‖∑ j ∈ range m, ((r (2 * j + 1) : ℝ) : ℂ) * g X x (2 * j + 1)‖ ≤ T * Real.log T ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j ∈ range m, ‖((r (2 * j + 1) : ℝ) : ℂ) * g X x (2 * j + 1)‖ ≤ 2 * Real.log T ^ 2 := by
    intro j hj
    have := mem_range.1 hj
    refine (u_le X x hX _).trans (r_odd (by omega) ?_)
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one j
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : (2 : ℝ) * m ≤ T := by exact_mod_cast hT
  nlinarith [sq_nonneg (Real.log T)]

theorem head_part {T A : ℕ} (hT : 2 * A ≤ T) (X x : ℝ) (hX : 0 < X) :
    ‖∑ j ∈ Ico 1 A, ((r (2 * j - 2) : ℝ) : ℂ) * g X x (2 * j - 2)‖ ≤ A * ((2 * A) * Real.log T ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j ∈ Ico 1 A, ‖((r (2 * j - 2) : ℝ) : ℂ) * g X x (2 * j - 2)‖ ≤ (2 * A) * Real.log T ^ 2 := by
    intro j hj
    have := mem_Ico.1 hj
    refine (u_le X x hX _).trans ((r_le (show 2 * j - 2 ≤ T by omega)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : 2 * j - 2 + 1 ≤ 2 * A := by omega
    exact_mod_cast this
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (Ico 1 A).card ≤ A := by simp
  exact_mod_cast this

set_option maxRecDepth 20000 in
theorem Scale.blockW {D κ : ℕ} (s : Scale D κ) (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re) {i q a : ℕ}
    (h0 : D ^ 15 ≤ i) (h1 : i < D ^ 20) (hq : q.Prime) (hq1 : 2 ^ 59 < q) (hq2 : q ≤ D) (ha0 : 0 < a) (haq : a < q) :
    ‖∑ j ∈ range (κ), ((r (2 * (i * κ + j) - 2) : ℝ) : ℂ) *
      g ((D : ℝ) ^ 199) ((a : ℝ) / q) (2 * (i * κ + j) - 2)‖ ≤ (D : ℝ) ^ 373 + (D : ℝ) ^ 362 := by
  have hD := s.pos
  have hidx : ∀ j, 2 * (i * κ + j) - 2 = i * D ^ 180 - 2 + 2 * j := by
    intro j
    have e1 : 2 * (i * κ + j) = i * D ^ 180 + 2 * j := by rw [← s.hh2]; ring
    have hi : 1 ≤ i := le_trans (Nat.one_le_pow _ _ s.posN) h0
    have h3 : 2 ≤ D ^ 180 := by
      calc 2 ≤ D := s.twoN
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ 180 := Nat.pow_le_pow_right s.posN (by norm_num)
    have h4 : 2 ≤ i * D ^ 180 := le_trans h3 (Nat.le_mul_of_pos_left _ hi)
    rw [e1]
    generalize i * D ^ 180 = z at *
    omega
  simp_rw [hidx]
  refine (block_weight (i * D ^ 180 - 2) (κ) _ rfl ((D : ℝ) ^ 199) ((a : ℝ) / q) (by positivity)).trans ?_
  refine add_le_add (s.blockN hpos h0 h1 hq hq1 hq2 ha0 haq) ?_
  have hT := s.T_le h0 h1
  have hl := s.logsq hT
  have hTr : ((i * D ^ 180 - 2 + 2 * κ : ℕ) : ℝ) ≤ (D : ℝ) ^ 200 := by exact_mod_cast hT
  have e2 : (2 : ℝ) * (κ : ℝ) = (D : ℝ) ^ 180 := by exact_mod_cast s.hh2
  have e3 : (κ : ℝ) ≤ (D : ℝ) ^ 180 := by
    have : (0 : ℝ) ≤ κ := by positivity
    rw [← e2]; linarith
  generalize i * D ^ 180 - 2 + 2 * κ = T at *
  have e4 : (T : ℝ) * Real.log T ^ 2 ≤ (D : ℝ) ^ 201 := by
    rw [pow_succ (D : ℝ) 200]; exact mul_le_mul hTr hl (sq_nonneg _) (by positivity)
  have e5 : 2 * (κ : ℝ) / (D : ℝ) ^ 199 = 1 / (D : ℝ) ^ 19 := by
    rw [e2, show (D : ℝ) ^ 199 = D ^ 180 * D ^ 19 by rw [← pow_add]]
    rw [div_mul_eq_div_div, div_self (by positivity)]
  rw [e5]
  calc (κ : ℝ) * ((T : ℝ) * Real.log T ^ 2 * (1 / (D : ℝ) ^ 19))
      ≤ (D : ℝ) ^ 180 * ((D : ℝ) ^ 201 * (1 / (D : ℝ) ^ 19)) := by
        refine mul_le_mul e3 (mul_le_mul_of_nonneg_right e4 (by positivity)) (by positivity) (by positivity)
    _ = (D : ℝ) ^ 362 := by
        rw [← mul_assoc, ← pow_add, mul_one_div, div_eq_iff (by positivity), ← pow_add]

theorem sum_norm_card (A : Finset ℕ) (f : ℕ → ℂ) (b : ℝ) (n : ℕ) (hn : A.card ≤ n) (hb : 0 ≤ b)
    (h : ∀ i ∈ A, ‖f i‖ ≤ b) : ‖∑ i ∈ A, f i‖ ≤ (n : ℝ) * b := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb

theorem Scale.blocksSum {D κ : ℕ} (s : Scale D κ) (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re) {q a : ℕ}
    (hq : q.Prime) (hq1 : 2 ^ 59 < q) (hq2 : q ≤ D) (ha0 : 0 < a) (haq : a < q) :
    ‖∑ i ∈ Ico (D ^ 15) (D ^ 20), ∑ j ∈ range (κ), ((r (2 * (i * κ + j) - 2) : ℝ) : ℂ) *
      g ((D : ℝ) ^ 199) ((a : ℝ) / q) (2 * (i * κ + j) - 2)‖ ≤ (D : ℝ) ^ 20 * ((D : ℝ) ^ 373 + (D : ℝ) ^ 362) := by
  have hD := s.pos
  have hb : 0 ≤ (D : ℝ) ^ 373 + (D : ℝ) ^ 362 := by positivity
  have hcard : (Ico (D ^ 15) (D ^ 20)).card ≤ D ^ 20 := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have h := sum_norm_card (Ico (D ^ 15) (D ^ 20)) (fun i => ∑ j ∈ range (κ), ((r (2 * (i * κ + j) - 2) : ℝ) : ℂ) *
      g ((D : ℝ) ^ 199) ((a : ℝ) / q) (2 * (i * κ + j) - 2)) _ _ hcard hb (fun i hi =>
        s.blockW hpos (mem_Ico.1 hi).1 (mem_Ico.1 hi).2 hq hq1 hq2 ha0 haq)
  rwa [Nat.cast_pow] at h

set_option maxRecDepth 20000 in
theorem Scale.Pbound {D κ : ℕ} (s : Scale D κ) (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re) {q a : ℕ}
    (hq : q.Prime) (hq1 : 2 ^ 59 < q) (hq2 : q ≤ D) (ha0 : 0 < a) (haq : a < q) :
    ‖P (D ^ 200 - 2) ((D : ℝ) ^ 199) ((a : ℝ) / q)‖ ≤ (D : ℝ) ^ 197 := by
  have hD := s.pos
  have hD1 := s.one
  have hX : 0 < (D : ℝ) ^ 199 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = D ^ 20 * κ - 1 := ⟨_, rfl⟩
  have hR : 2 * m = D ^ 200 - 2 := by rw [hm]; exact s.R_eq
  have hhp : 1 ≤ κ := s.kpos
  have hm1 : m + 1 = D ^ 20 * κ := by
    have : 1 ≤ D ^ 20 * κ := Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos s.posN) hhp)
    omega
  have hRT : 2 * m ≤ D ^ 200 := by rw [hR]; exact Nat.sub_le _ _
  have hl := s.logsq (le_refl (D ^ 200))
  have hsq := P_sq (D ^ 200 - 2) (D ^ 200) (Nat.sub_le _ _) ((D : ℝ) ^ 199) ((a : ℝ) / q) hX
  rw [← hR] at hsq
  have has := assemble (fun n => ((r n : ℝ) : ℂ) * g ((D : ℝ) ^ 199) ((a : ℝ) / q) n) (κ) (D ^ 15) (D ^ 20) m hm1
    (Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos s.posN) hhp)) (Nat.pow_le_pow_right s.posN (by norm_num))
  have hTl : ((D ^ 200 : ℕ) : ℝ) * Real.log ((D ^ 200 : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) ^ 201 := by
    rw [pow_succ (D : ℝ) 200]; push_cast at hl ⊢
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hodd := (odd_part hRT ((D : ℝ) ^ 199) ((a : ℝ) / q) hX).trans hTl
  have hA2 : 2 * (D ^ 15 * κ) = D ^ 195 := by rw [mul_left_comm, s.hh2, ← pow_add]
  have hA : 2 * (D ^ 15 * κ) ≤ D ^ 200 := by rw [hA2]; exact Nat.pow_le_pow_right s.posN (by norm_num)
  have hhead : ‖∑ j ∈ Ico 1 (D ^ 15 * κ), ((r (2 * j - 2) : ℝ) : ℂ) * g ((D : ℝ) ^ 199) ((a : ℝ) / q) (2 * j - 2)‖ ≤ (D : ℝ) ^ 391 := by
    refine (head_part hA ((D : ℝ) ^ 199) ((a : ℝ) / q) hX).trans ?_
    have e1 : 2 * ((D ^ 15 * κ : ℕ) : ℝ) = (D : ℝ) ^ 195 := by exact_mod_cast hA2
    have e2 : ((D ^ 15 * κ : ℕ) : ℝ) ≤ (D : ℝ) ^ 195 := by
      have : (0 : ℝ) ≤ ((D ^ 15 * κ : ℕ) : ℝ) := by positivity
      rw [← e1]; linarith
    rw [e1]
    calc ((D ^ 15 * κ : ℕ) : ℝ) * ((D : ℝ) ^ 195 * Real.log ((D ^ 200 : ℕ) : ℝ) ^ 2)
        ≤ (D : ℝ) ^ 195 * ((D : ℝ) ^ 195 * D) :=
          mul_le_mul e2 (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity) (by positivity)
      _ = (D : ℝ) ^ 391 := by rw [← pow_succ, ← pow_add]
  have hblocks := s.blocksSum hpos hq hq1 hq2 ha0 haq
  have htail : Real.exp (-(((2 * m : ℕ) : ℝ) / (D : ℝ) ^ 199)) * (((2 * m : ℕ) : ℝ) * Real.log ((D ^ 200 : ℕ) : ℝ)) ^ 2 ≤ (D : ℝ) ^ 392 := by
    refine le_trans ?_ (exp_big (D : ℝ) s.bigr)
    refine mul_le_mul ?_ ?_ (sq_nonneg _) (Real.exp_pos _).le
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ hX, hR]
      have h2 : 2 ≤ D ^ 200 := by
        calc 2 ≤ D := s.twoN
          _ = D ^ 1 := (pow_one D).symm
          _ ≤ D ^ 200 := Nat.pow_le_pow_right s.posN (by norm_num)
      rw [Nat.cast_sub h2]
      push_cast
      rw [sub_mul, show (D : ℝ) * D ^ 199 = D ^ 200 by rw [← pow_succ'], one_mul]
      have h3 : (2 : ℝ) ≤ (D : ℝ) ^ 199 := by
        calc (2 : ℝ) ≤ D := le_trans (by norm_num) s.bigr
          _ = (D : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (D : ℝ) ^ 199 := pow_le_pow_right₀ hD1 (by norm_num)
      generalize (D : ℝ) ^ 199 = z at *
      generalize (D : ℝ) ^ 200 = z' at *
      linarith
    · have h1 : ((2 * m : ℕ) : ℝ) ≤ (D : ℝ) ^ 200 := by exact_mod_cast hRT
      rw [mul_pow]
      calc ((2 * m : ℕ) : ℝ) ^ 2 * Real.log ((D ^ 200 : ℕ) : ℝ) ^ 2 ≤ ((D : ℝ) ^ 200) ^ 2 * D :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) hl (sq_nonneg _) (by positivity)
        _ = (D : ℝ) ^ 401 := by rw [← pow_mul, ← pow_succ]
        _ ≤ (D : ℝ) ^ 402 := pow_le_pow_right₀ hD1 (by norm_num)
  have hmain : ‖P (2 * m) ((D : ℝ) ^ 199) ((a : ℝ) / q) ^ 2‖ ≤ (D : ℝ) ^ 394 := by
    refine le_trans ?_ (final_num (D : ℝ) s.bigr)
    have h1 := hsq.trans htail
    have h2 : ‖∑ n ∈ range (2 * m), ((r n : ℝ) : ℂ) * g ((D : ℝ) ^ 199) ((a : ℝ) / q) n‖ ≤
        (D : ℝ) ^ 201 + ((D : ℝ) ^ 391 + (D : ℝ) ^ 20 * ((D : ℝ) ^ 373 + (D : ℝ) ^ 362)) := by
      rw [has]
      exact (norm_add_le _ _).trans (add_le_add hodd ((norm_add_le _ _).trans (add_le_add hhead hblocks)))
    have h3 := norm_sub_norm_le (P (2 * m) ((D : ℝ) ^ 199) ((a : ℝ) / q) ^ 2) (∑ n ∈ range (2 * m), ((r n : ℝ) : ℂ) * g ((D : ℝ) ^ 199) ((a : ℝ) / q) n)
    generalize (D : ℝ) ^ 201 + ((D : ℝ) ^ 391 + (D : ℝ) ^ 20 * ((D : ℝ) ^ 373 + (D : ℝ) ^ 362)) = z at *
    generalize (D : ℝ) ^ 392 = z' at *
    linarith
  rw [hR, norm_pow, show (D : ℝ) ^ 394 = ((D : ℝ) ^ 197) ^ 2 by rw [← pow_mul]] at hmain
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hmain

set_option maxRecDepth 20000 in
theorem Scale.P_zero {D κ : ℕ} (s : Scale D κ) : (D : ℝ) ^ 199 / 6 ≤ ‖P (D ^ 200 - 2) ((D : ℝ) ^ 199) 0‖ := by
  have hD := s.pos
  have hD1 := s.one
  have hX : 0 < (D : ℝ) ^ 199 := by positivity
  set W : ℝ := ∑ k ∈ range (D ^ 200 - 2), w k * Real.exp (-((k : ℝ) / (D : ℝ) ^ 199)) with hW
  have h1 : P (D ^ 200 - 2) ((D : ℝ) ^ 199) 0 = ((W : ℝ) : ℂ) := by
    unfold P
    rw [hW, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_zero, e_zero, one_mul, Complex.ofReal_mul]
  rw [h1, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  have hlt : D ^ 199 < D ^ 200 - 2 := by
    have h2 : D ^ 200 = D ^ 199 * D := pow_succ D 199
    have h3 : 1 ≤ D ^ 199 := Nat.one_le_pow _ _ s.posN
    have h4 := s.big
    rw [h2]
    generalize D ^ 199 = z at *
    have h5 : z * 4 ≤ z * D := Nat.mul_le_mul_left z (le_trans (by norm_num) h4)
    omega
  have hth : Chebyshev.theta ((D ^ 199 : ℕ) : ℝ) * Real.exp (-1) ≤ W := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, sum_mul, hW]
    refine le_trans (sum_le_sum (g := fun k => w k * Real.exp (-((k : ℝ) / (D : ℝ) ^ 199))) ?_)
      (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro p hp
      rw [mem_filter, mem_Ioc] at hp
      have hw : w p = Real.log p := by unfold w; rw [ite_eq_left hp.2]
      rw [hw]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.log_natCast_nonneg p)
      rw [div_le_one hX]
      exact_mod_cast hp.1.2
    · intro p hp
      rw [mem_filter, mem_Ioc] at hp
      exact mem_range.2 (lt_of_le_of_lt hp.1.2 hlt)
    · intro k _ _
      exact mul_nonneg (w_nonneg k) (Real.exp_pos _).le
  have hge := Chebyshev.theta_ge (D ^ 199)
  have hlog1 : Real.log (((D ^ 199 : ℕ) : ℝ)) ≤ 12000 := s.logT (Nat.pow_le_pow_right s.posN (by norm_num))
  have hlog2 : Real.log (((D ^ 199 : ℕ) : ℝ) + 1) ≤ 12000 := by
    have h2 : D ^ 199 + 1 ≤ D ^ 200 := le_trans (Nat.succ_le_of_lt hlt) (Nat.sub_le _ _)
    have h3 := s.logT h2
    push_cast at h3 ⊢
    exact h3
  have hsqrt : √(((D ^ 199 : ℕ) : ℝ)) ≤ (D : ℝ) ^ 100 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul]; push_cast
    exact pow_le_pow_right₀ hD1 (by norm_num)
  have hl0 : 0 ≤ Real.log (((D ^ 199 : ℕ) : ℝ)) := Real.log_natCast_nonneg _
  have hprod : √(((D ^ 199 : ℕ) : ℝ)) * Real.log (((D ^ 199 : ℕ) : ℝ)) ≤ (D : ℝ) ^ 100 * 12000 :=
    mul_le_mul hsqrt hlog1 hl0 (by positivity)
  have hbig : (D : ℝ) ^ 100 * 10 ^ 17 ≤ (D : ℝ) ^ 199 := by
    calc (D : ℝ) ^ 100 * 10 ^ 17 ≤ (D : ℝ) ^ 100 * D := mul_le_mul_of_nonneg_left s.bigr (by positivity)
      _ = (D : ℝ) ^ 101 := (pow_succ _ _).symm
      _ ≤ (D : ℝ) ^ 199 := pow_le_pow_right₀ hD1 (by norm_num)
  have h100 : (1 : ℝ) ≤ (D : ℝ) ^ 100 := one_le_pow₀ hD1
  have hlg := Real.log_two_gt_d9
  have hcast : (((D ^ 199 : ℕ)) : ℝ) = (D : ℝ) ^ 199 := by push_cast; rfl
  have he : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  rw [hcast] at hge hth hlog1 hlog2 hprod
  generalize Chebyshev.theta ((D : ℝ) ^ 199) = th at *
  generalize Real.log ((D : ℝ) ^ 199 + 1) = l1 at *
  rw [mul_assoc] at hge
  generalize √((D : ℝ) ^ 199) * Real.log ((D : ℝ) ^ 199) = l2 at *
  generalize (D : ℝ) ^ 199 = z at *
  generalize (D : ℝ) ^ 100 = z' at *
  have hthl : z / 2 ≤ th := by nlinarith
  nlinarith

set_option maxRecDepth 20000 in
theorem contra (hpos : ∀ n : ℕ, Even n → 0 ≤ (c n).re) : False := by
  obtain ⟨D, hD0⟩ : ∃ D : ℕ, D = 2 ^ 60 := ⟨_, rfl⟩
  obtain ⟨κ, s⟩ : ∃ κ, Scale D κ := by
    refine ⟨D ^ 179 * 2 ^ 59, hD0, ?_⟩
    rw [pow_succ D 179, mul_left_comm]
    congr 1
    rw [hD0, ← pow_succ']
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 59) (by norm_num)
  have hq2' : q ≤ D := by rw [s.def_]; exact hq2.trans (le_of_eq (by norm_num))
  have hD := s.pos
  have hX : 0 < (D : ℝ) ^ 199 := by positivity
  have h1 := sum_P hq (D ^ 200 - 2) (D ^ 200) (Nat.sub_le _ _) ((D : ℝ) ^ 199) hX
  rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq.pos] at h1
  have h2 : ‖∑ a ∈ Ico (0 + 1) q, P (D ^ 200 - 2) ((D : ℝ) ^ 199) ((a : ℝ) / q)‖ ≤ (D : ℝ) ^ 198 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (D : ℝ) ^ 197) fun a ha => ?_).trans ?_
    · have := mem_Ico.1 ha
      exact s.Pbound hpos hq hq1 hq2' (by omega) this.2
    · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ' (D : ℝ) 197]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : q - (0 + 1) ≤ D := le_trans (Nat.sub_le _ _) hq2'
      exact_mod_cast this
  have h3 := s.P_zero
  have h4 : (q : ℝ) * Real.log ((D ^ 200 : ℕ) : ℝ) ≤ D * 12000 :=
    mul_le_mul (by exact_mod_cast hq2') (s.logT le_rfl) (Real.log_natCast_nonneg _) hD.le
  rw [Nat.cast_zero, zero_div] at h1
  have h5 := norm_sub_le (P (D ^ 200 - 2) ((D : ℝ) ^ 199) 0 +
    ∑ a ∈ Ico (0 + 1) q, P (D ^ 200 - 2) ((D : ℝ) ^ 199) ((a : ℝ) / q))
    (∑ a ∈ Ico (0 + 1) q, P (D ^ 200 - 2) ((D : ℝ) ^ 199) ((a : ℝ) / q))
  rw [add_sub_cancel_right] at h5
  have h6 : (D : ℝ) ≤ (D : ℝ) ^ 198 := by
    calc (D : ℝ) = (D : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (D : ℝ) ^ 198 := pow_le_pow_right₀ s.one (by norm_num)
  have h7 : (D : ℝ) ^ 198 * 10 ^ 17 ≤ (D : ℝ) ^ 199 := by
    rw [pow_succ (D : ℝ) 198]; exact mul_le_mul_of_nonneg_left s.bigr (by positivity)
  have h8 : 0 < (D : ℝ) ^ 198 := by positivity
  generalize (D : ℝ) ^ 199 = z at *
  generalize (D : ℝ) ^ 198 = z' at *
  linarith

end

end Refute93Aux

theorem Conjectures.Cuts.Refute93fac17b2ceb6644e8123826 : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∀ (x10 x11 : ℕ), (2 : ℕ) * x10 ≤ x11 → Even x11 → -(x8 * (↑x11 : ℝ)) ≤ (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x11).indicator (x6 x11) x14).re) := by
  intro H
  change ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∀ (x10 x11 : ℕ), (2 : ℕ) * x10 ≤ x11 → Even x11 →
    -(x8 * (x11 : ℝ)) ≤ (Refute93Aux.c x11).re at H
  refine Refute93Aux.contra fun n hn => ?_
  by_contra hneg
  push Not at hneg
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := H (-(Refute93Aux.c n).re / ((n : ℝ) + 1)) (div_pos (neg_pos.2 hneg) hn1) 0 n (by omega) hn
  rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hn1] at h1
  linarith
