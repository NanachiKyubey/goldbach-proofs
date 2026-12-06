import Goldbach.GeneralDefs
import Goldbach.PowerSavingShell

/-! The signed Fourier test and the shell losses for general targets. -/

namespace Goldbach.GeneralTargets

open Finset PowerSavingShell
open scoped Classical

private lemma P_pos (X : ℕ) : 0 < (P X : ℝ) := by unfold P; positivity

private lemma target_lt_grid {X n : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) (hn : n ∈ A) :
    n < P X := by
  have h := (hA.1 n hn).2
  have hP := twice_Y_lt_P X
  unfold Y at hP
  omega

private lemma target_fourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = ∑ n ∈ A, e ((n : ℝ) * α_k X k) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk,
    α_k, gridPoint, mul_div_assoc]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * _) = _
  rw [Int.cast_natCast]

private lemma target_fourier_le (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    ‖gridFourier (Aℤ A) (P X) k‖ ≤ m A := by
  rw [target_fourier_eq]
  exact (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e, m, nsmul_eq_mul])

private lemma target_parseval {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hA : GTargets X A p) :
    ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 = (P X : ℝ) * m A := by
  have hPv := Fourier.parseval_gen (P X) (Nat.cast_pos.mp (P_pos X)) A
    (fun _ => 1) (fun n => (n : ℤ)) (by
      intro n hn t ht hdvd
      have hn' := target_lt_grid hA hn
      have ht' := target_lt_grid hA ht
      have hzero : (n : ℤ) - (t : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]
        constructor <;> omega
      omega)
  simpa only [target_fourier_eq, α_k, gridPoint, grid, m, one_mul, Int.cast_natCast,
    mul_div_assoc, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using hPv

private lemma spec_card_le {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : GTargets X A p) (hx : 0 < x X) (hm : 0 < m A) :
    ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hs : ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 ≤ (P X : ℝ) * m A := calc
    _ = ∑ k ∈ Spec X A p, (η X p * m A) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Spec X A p, ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum fun k hk =>
        pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2
    _ ≤ ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := target_parseval hA
  rw [div_le_div_iff₀ (P_pos X) (by positivity : 0 < η X p ^ 2 * m A), one_mul]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 := by ring
    _ ≤ (P X : ℝ) * m A := hs
    _ = _ := mul_comm _ _

/-- A common coefficient sign gives a lower bound for the absolute Fourier test. -/
private lemma spec_test_mass {X : ℕ} {A : Finset ℕ} {p : PSExponents} {level : ℝ}
    (hA : GTargets X A p) (hx : 0 < x X) (hm : 0 < m A) (hgap : CoeffGap X A level) :
    level ≤ gridMean (P X) (Spec X A p) (F X) +
      η X p * gridMean (P X) (grid (P X)) (F X) := by
  let energy (k : ℕ) := ‖F X (α_k X k)‖ ^ 2
  let test (k : ℕ) := energy k * ‖gridFourier (Aℤ A) (P X) k‖
  let Z (k : ℕ) := F X (α_k X k) ^ 2 * (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hZ : ∑ k ∈ grid (P X), Z k = (P X : ℂ) * ∑ n ∈ A, addCount (f X) (f X) (Y X) n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Z, target_fourier_eq, map_sum, Fourier.conj_e, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) :=
        sum_comm
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun n hn =>
          Fourier.addCount_inversion (f X) (Y X) (P X) n (twice_Y_lt_P X) (target_lt_grid hA hn)
  have hCoeffs : m A * level ≤ |(∑ n ∈ A, addCount (f X) (f X) (Y X) n).re| := by
    rw [Complex.re_sum]
    rcases hgap with hpos | hneg
    · refine le_trans ?_ (le_abs_self _)
      simpa only [m, sum_const, nsmul_eq_mul] using (sum_le_sum hpos)
    · refine le_trans ?_ (neg_le_abs _)
      have h := sum_le_sum hneg
      rw [sum_const, nsmul_eq_mul] at h
      change _ ≤ m A * -level at h
      linarith only [h]
  have hLower : (P X : ℝ) * m A * level ≤ ∑ k ∈ grid (P X), test k := calc
    _ ≤ |(∑ k ∈ grid (P X), Z k).re| := by
      rw [hZ, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        abs_mul, abs_of_pos (P_pos X), mul_assoc]
      exact mul_le_mul_of_nonneg_left hCoeffs (P_pos X).le
    _ ≤ ∑ k ∈ grid (P X), |(Z k).re| := by
      rw [Complex.re_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, energy, Z, norm_mul, norm_pow, Complex.norm_conj] using
        Complex.abs_re_le_norm (Z k)
  have hWeighted (E : Finset ℕ) (C : ℝ)
      (h : ∀ k ∈ E, ‖gridFourier (Aℤ A) (P X) k‖ ≤ C) :
      ∑ k ∈ E, test k ≤ C * ∑ k ∈ E, energy k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (h k hk) (sq_nonneg _)
  let outside := (grid (P X)).filter fun k => ¬η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  have hOutside : ∑ k ∈ outside, test k ≤ (η X p * m A) * ∑ k ∈ grid (P X), energy k := by
    refine (hWeighted outside _ (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le)).trans ?_
    apply mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg hx.le _) hm.le
  have hUpper : ∑ k ∈ grid (P X), test k ≤
      m A * (∑ k ∈ Spec X A p, energy k) +
        η X p * m A * (∑ k ∈ grid (P X), energy k) := calc
    _ = (∑ k ∈ Spec X A p, test k) + ∑ k ∈ outside, test k :=
      (sum_filter_add_sum_filter_not (grid (P X))
        (fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖) test).symm
    _ ≤ _ := add_le_add (hWeighted _ _ fun k _ => target_fourier_le X A k) hOutside
  apply (mul_le_mul_iff_right₀ (mul_pos (P_pos X) hm)).mp
  calc
    _ = (P X : ℝ) * m A * level := by ring
    _ ≤ _ := hLower.trans hUpper
    _ = _ := by
      simp only [energy, α_k, gridMean]
      field_simp [(P_pos X).ne']

private lemma low_arc_power {X : ℕ} {A : Finset ℕ} {p : PSExponents} (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A) :
    (1 / (η X p ^ 2 * m A)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) ≤
      x X ^ (1 - (p.s - 4 * ξ p)) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hXa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hx _
  have hxb : x X * x X ^ (a p - p.s) = x X ^ (a p - p.s + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
  calc
    _ ≤ (1 / (η X p ^ 2 * x X ^ a p)) * ((x X ^ ξ p) ^ 2 * (x X * B₀ X p)) :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hA (sq_nonneg _)))
        (by positivity)
    _ = _ := by
      rw [η, B₀, hxb, one_div_mul_eq_div, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      push_cast
      ring

theorem shell_mass (hLog : ps_log_budget) (hWeights : ps_model_weights) : ShellMass := by
  intro H p
  obtain ⟨Xa, hXa, hArcAt⟩ := ps_arc_bounds_of hLog hWeights H p
  obtain ⟨Xn, _, hNormAt⟩ := ps_grid_norm_of hLog hWeights p
  have hξ : 0 < ξ p / 2 - coefficientSaving p := by
    unfold coefficientSaving
    linarith only [xi_pos p]
  have hs : 0 < p.s - 4 * ξ p - coefficientSaving p := by
    unfold coefficientSaving ξ s
    linarith only [p.s_pos]
  obtain ⟨Xo, _, hOutsideAt⟩ := hLog 8 _ 0 hξ
  obtain ⟨Xt, _, hLowAt⟩ := hLog 8 _ 0 hs
  let X₁ := max Xa (max Xn (max Xo Xt))
  refine ⟨X₁, hXa.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hgap
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hx := one_le_x (show 1 ≤ X by omega)
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hη : 0 < η X p := Real.rpow_pos_of_pos hxpos _
  have hB₀ : 0 < B₀ X p := Real.rpow_pos_of_pos hxpos _
  have hAcard := target_card_lower hA
  have hm : 0 < m A := (Real.rpow_pos_of_pos hxpos _).trans_le hAcard
  have hCount := spec_card_le hA hxpos hm
  have hTest := spec_test_mass hA hxpos hm hgap
  have hOutside : η X p * gridMean (P X) (grid (P X)) (F X) ≤ gapSize X p / 8 := by
    calc
      _ ≤ η X p * x X ^ (1 + ξ p / 2) :=
        mul_le_mul_of_nonneg_left (hNormAt X (by omega)) hη.le
      _ = x X ^ (1 - ξ p / 2) := by
        rw [η, ← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ _ := by
        simpa only [one_mul] using
          (mass_budget p hxpos (C := 1) (K := 8) (loss := ξ p / 2)
            (by norm_num) (by simpa using hOutsideAt X (by omega)))
  have hChosen (k : ℕ) := hArcAt X (by omega) (α_k X k) _ ((chosenArc X k).property hX3)
  let low := (Spec X A p).filter fun k => ¬B₀ X p ≤ B_k X k
  let C := (x X ^ ξ p) ^ 2 * (x X * B₀ X p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hLowPoint : ∀ k ∈ low, ‖F X (α_k X k)‖ ^ 2 ≤ C := by
    intro k hk
    have hkB : B_k X k ≤ B₀ X p := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hscale := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkB hxpos.le)
    have hpoint := ((hChosen k).2.2.1).trans (mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x X * B₀ X p)] at hsq
    exact hsq
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (Nat.cast_nonneg (P X))).trans hCount
  have hLow : gridMean (P X) low (F X) ≤ gapSize X p / 8 := by
    unfold gridMean
    calc
      _ ≤ (∑ k ∈ low, C) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hLowPoint) (Nat.cast_nonneg _)
      _ = (low.card : ℝ) / P X * C := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
      _ ≤ (1 / (η X p ^ 2 * m A)) * C := mul_le_mul_of_nonneg_right hLowCard hC
      _ ≤ x X ^ (1 - (p.s - 4 * ξ p)) := low_arc_power hxpos hAcard
      _ ≤ _ := by
        simpa only [one_mul] using
          (mass_budget p hxpos (C := 1) (K := 8) (loss := p.s - 4 * ξ p)
            (by norm_num) (by simpa using hLowAt X (by omega)))
  have hSplit : gridMean (P X) (ℋ X A p) (F X) + gridMean (P X) low (F X) =
      gridMean (P X) (Spec X A p) (F X) :=
    gridMean_filter_add (P X) (Spec X A p) (F X) (fun k => B₀ X p ≤ B_k X k)
  refine ⟨⟨hCount, ?_⟩, by linarith only [hTest, hOutside, hLow, hSplit, gapSize_pos hxpos p]⟩
  intro k hk
  have hkB : B₀ X p ≤ B_k X k := (mem_filter.mp hk).2
  have hquot : x X / B_k X k ≤ x X ^ (1 - a p + p.s) := by
    calc
      _ ≤ x X / B₀ X p := div_le_div_of_nonneg_left hxpos.le hB₀ hkB
      _ = _ := by
        rw [B₀, show 1 - a p + p.s = 1 - (a p - p.s) by ring,
          Real.rpow_sub hxpos 1 (a p - p.s), Real.rpow_one]
  have hsqrt : Real.sqrt (x X) ≤ x X ^ (1 - a p + p.s) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a c
    linarith only [p.c_pos, p.s_pos]
  calc
    _ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B_k X k) := (hChosen k).2.2.2.2
    _ ≤ x X ^ ξ p * x X ^ (1 - a p + p.s) :=
      mul_le_mul_of_nonneg_left (max_le hsqrt hquot) (Real.rpow_nonneg hxpos.le _)
    _ = _ := by rw [← Real.rpow_add hxpos, add_comm]


/-- A uniform square bound yields a mean bound on any subset of the grid. -/
lemma gridMean_le_card_mul {X : ℕ} {E : Finset ℕ} {Z : ℝ → ℂ} {C : ℝ}
    (h : ∀ k ∈ E, ‖Z (α_k X k)‖ ^ 2 ≤ C) :
    gridMean (P X) E Z ≤ (E.card : ℝ) / P X * C := by
  unfold gridMean
  calc
    _ ≤ (∑ _ ∈ E, C) / (P X : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

/-- The spectrum bound controls any discarded contribution of size at most
`2 * x^ell * V` on a subshell. -/
lemma discarded_shell_mean {X : ℕ} {A E : Finset ℕ} {p : PSExponents} {Z : ℝ → ℂ}
    (hx : 0 < x X) (hA : x X ^ a p ≤ m A) (hShell : ShellBounds X A p)
    (hE : E ⊆ Spec X A p) (ell : ℝ)
    (hZ : ∀ k ∈ E, ‖Z (α_k X k)‖ ≤ 2 * x X ^ ell * V X p) :
    gridMean (P X) E Z ≤ 4 * x X ^ (1 - (2 * p.s - 2 * ξ p - 2 * ell)) := by
  have hc : (E.card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) := calc
    _ ≤ ((Spec X A p).card : ℝ) / P X :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hE)) (P_pos X).le
    _ ≤ 1 / (η X p ^ 2 * m A) := hShell.1
    _ ≤ 1 / (η X p ^ 2 * x X ^ a p) :=
      one_div_le_one_div_of_le
        (mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hx _))
        (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    _ = _ := by
      rw [η, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, one_div, ← Real.rpow_neg hx.le]
      congr 1
      push_cast
      ring
  calc
    _ ≤ (E.card : ℝ) / P X * (2 * x X ^ ell * V X p) ^ 2 :=
      gridMean_le_card_mul (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hZ k hk) 2)
    _ ≤ x X ^ (2 * ξ p - a p) * (2 * x X ^ ell * V X p) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 4 * ((x X ^ (2 * ξ p - a p) * x X ^ (ell * (2 : ℕ))) *
        x X ^ (dStar p * (2 : ℕ))) := by
      rw [Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le, V]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      unfold dStar w
      congr 2
      push_cast
      ring

end Goldbach.GeneralTargets
