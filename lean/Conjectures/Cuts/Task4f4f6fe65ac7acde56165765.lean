import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.GCongr

open Set Metric Filter
open scoped Topology BigOperators

private def GevreyBoundOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ) (x : ℝ), x ∈ s →
    |iteratedDeriv n f x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (2 : ℕ)

private theorem iteratedDeriv_restrict_re_on (F : ℂ → ℂ) (s : Set ℝ) (hs : IsOpen s)
    (hF : ∀ x ∈ s, AnalyticAt ℂ F (x : ℂ)) :
    ∀ n : ℕ, Set.EqOn (iteratedDeriv n (fun x : ℝ => (F (x : ℂ)).re))
      (fun x : ℝ => (iteratedDeriv n F (x : ℂ)).re) s := by
  have analyticIterate (n : ℕ) (x : ℝ) (hx : x ∈ s) :
      AnalyticAt ℂ (iteratedDeriv n F) (x : ℂ) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hF x hx
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  intro n
  induction n with
  | zero => intro x hx; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    simp only [iteratedDeriv_succ]
    have heq := ih.eventuallyEq_nhdsWithin (a := x)
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at heq
    rw [heq.deriv_eq]
    exact (analyticIterate n x hx).differentiableAt.hasDerivAt.real_of_complex.deriv

private theorem gevreyGlueAffineExp (a b : ℝ) :
    GevreyBoundOn (Set.Iic 0) (fun x => expNegInvGlue (a * Real.exp x + b)) := by
  let D : ℝ := 4 * (|a| + |b| + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1, 5 * D, by norm_num, by positivity, ?_⟩
  intro n x hx
  have hx₀ : x ≤ 0 := hx
  let p : ℝ → ℝ := fun y => a * Real.exp y + b
  let f : ℝ → ℝ := expNegInvGlue ∘ p
  change |iteratedDeriv n f x| ≤ 1 * (5 * D) ^ n * (n.factorial : ℝ) ^ 2
  let t : ℝ := p x
  by_cases ht : 0 < t
  swap
  · have hsm : ContDiff ℝ n f := expNegInvGlue.contDiff.comp (by dsimp [p]; fun_prop)
    have hv (s : Set ℝ) (hs : UniqueDiffOn ℝ s) (hm : x ∈ s)
        (hz : ∀ y ∈ s, p y ≤ 0) : iteratedDeriv n f x = 0 := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hs hsm.contDiffAt hm]
      have heq : Set.EqOn f (fun _ => (0 : ℝ)) s :=
        fun y hy => expNegInvGlue.zero_of_nonpos (hz y hy)
      rw [iteratedDerivWithin_congr heq hm, iteratedDerivWithin_fun_const_zero]
    have hfzero : iteratedDeriv n f x = 0 := by
      rcases le_total 0 a with ha | ha
      · apply hv (Set.Iic x) (uniqueDiffOn_Iic x) self_mem_Iic
        intro y hy
        exact (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) ha) (le_refl b)).trans
          (le_of_not_gt ht)
      · apply hv (Set.Ici x) (uniqueDiffOn_Ici x) self_mem_Ici
        intro y hy
        exact (add_le_add (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr hy) ha) (le_refl b)).trans
          (le_of_not_gt ht)
    rw [hfzero, abs_zero]
    positivity
  let Z : ℂ → ℂ := fun z => (a : ℂ) * Complex.exp z + (b : ℂ)
  let F : ℂ → ℂ := fun z => Complex.exp (-(Z z)⁻¹)
  have hZ (y : ℝ) : Z (y : ℂ) = (p y : ℂ) := by
    simp only [Z, p, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp]
  have hFanalytic (z : ℂ) (hz : Z z ≠ 0) : AnalyticAt ℂ F z := by
    have hZanalytic : AnalyticAt ℂ Z z := by dsimp [Z]; fun_prop
    exact ((hZanalytic.inv hz).neg).cexp'
  let s : Set ℝ := {y | 0 < p y}
  have hop : IsOpen s := isOpen_lt continuous_const (by dsimp [p]; fun_prop)
  have hxs : x ∈ s := ht
  have hlocal : Set.EqOn f (fun y : ℝ => (F (y : ℂ)).re) s := by
    intro y hy
    have hy₀ : 0 < p y := hy
    change expNegInvGlue (p y) = (Complex.exp (-(Z (y : ℂ))⁻¹)).re
    rw [hZ]
    simp only [expNegInvGlue, not_le.mpr hy₀, ite_false, ← Complex.ofReal_inv,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hreal : iteratedDeriv n f x = (iteratedDeriv n F (x : ℂ)).re := by
    calc
      _ = iteratedDeriv n (fun y : ℝ => (F (y : ℂ)).re) x :=
        hlocal.iteratedDeriv_of_isOpen hop n hxs
      _ = _ := iteratedDeriv_restrict_re_on F s hop (fun y hy => by
        have hy₀ : 0 < p y := hy
        apply hFanalytic
        rw [hZ]
        exact_mod_cast hy₀.ne') n hxs
  let R := t / D
  have hR : 0 < R := div_pos ht hD
  have hxexp : Real.exp x ≤ 1 := by simpa using Real.exp_le_exp.mpr hx₀
  have ht_bound : t ≤ |a| + |b| := by
    calc
      t = a * Real.exp x + b := rfl
      _ ≤ |a| * Real.exp x + |b| := by
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_nonneg x)) (le_abs_self b)
      _ ≤ |a| + |b| := by
        simpa using add_le_add_right (mul_le_mul_of_nonneg_left hxexp (abs_nonneg a)) |b|
  have hDR : D * R = t := by dsimp [R]; field_simp
  have hR₁ : R ≤ 1 := by
    apply (div_le_iff₀ hD).2
    dsimp [D]
    linarith [abs_nonneg a, abs_nonneg b]
  have hclose (z : ℂ) (hz : ‖z - (x : ℂ)‖ ≤ R) : ‖Z z - (t : ℂ)‖ ≤ t / 2 := by
    have hid : Complex.exp z - Complex.exp (x : ℂ) =
        Complex.exp (x : ℂ) * (Complex.exp (z - (x : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    have hnorm : ‖Complex.exp (x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.ofReal_re]
      exact hxexp
    have hdelta : ‖Complex.exp (z - (x : ℂ)) - 1‖ ≤ 2 * ‖z - (x : ℂ)‖ :=
      Complex.norm_exp_sub_one_le (hz.trans hR₁)
    have hDbound : 2 * |a| ≤ D / 2 := by dsimp [D]; linarith [abs_nonneg b]
    calc
      ‖Z z - (t : ℂ)‖ = |a| * ‖Complex.exp z - Complex.exp (x : ℂ)‖ := by
        have he : Z z - (t : ℂ) = (a : ℂ) * (Complex.exp z - Complex.exp (x : ℂ)) := by
          change Z z - (p x : ℂ) = _
          rw [← hZ]
          dsimp [Z]
          ring
        rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |a| * (2 * ‖z - (x : ℂ)‖) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
        rw [hid, norm_mul]
        exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans (by simpa using hdelta)
      _ = (2 * |a|) * ‖z - (x : ℂ)‖ := by ring
      _ ≤ (2 * |a|) * R := mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ (D / 2) * R := mul_le_mul_of_nonneg_right hDbound hR.le
      _ = t / 2 := by rw [div_mul_eq_mul_div, hDR]
  have hpart (z : ℂ) (hz : ‖z - (x : ℂ)‖ ≤ R) : t / 2 ≤ (Z z).re := by
    have hb := (Complex.abs_re_le_norm (Z z - (t : ℂ))).trans (hclose z hz)
    rw [Complex.sub_re, Complex.ofReal_re] at hb
    linarith [(abs_le.mp hb).1]
  have hnonzero (z : ℂ) (hz : ‖z - (x : ℂ)‖ ≤ R) : Z z ≠ 0 := by
    intro H
    have hb := hpart z hz
    rw [H, Complex.zero_re] at hb
    linarith
  have hhol : DiffContOnCl ℂ F (Metric.ball (x : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall (x : ℂ) R) _ (fun _ h => h)
    intro z hz
    exact (hFanalytic z (hnonzero z (mem_closedBall_iff_norm.mp hz))).differentiableAt.differentiableWithinAt
  let v : ℝ := (5 * t)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have hFbound (z : ℂ) (hz : z ∈ Metric.sphere (x : ℂ) R) : ‖F z‖ ≤ Real.exp (-v) := by
    have hn := (mem_sphere_iff_norm.mp hz).le
    have hzt : ‖Z z‖ ≤ 3 * t / 2 := by
      calc
        ‖Z z‖ = ‖(Z z - (t : ℂ)) + (t : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ ‖Z z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 * t / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
          linarith [hclose z hn]
    have hinv : v ≤ ((Z z)⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      have hzp : 0 < ‖Z z‖ := norm_pos_iff.mpr (hnonzero z hn)
      apply (le_div_iff₀ (pow_pos hzp 2)).2
      have hsq : ‖Z z‖ ^ 2 ≤ (3 * t / 2) ^ 2 := by gcongr
      have hprod := mul_le_mul_of_nonneg_left hsq hv.le
      have hvcalc : v * (3 * t / 2) ^ 2 = 9 * t / 20 := by dsimp [v]; field_simp; ring
      rw [hvcalc] at hprod
      linarith [hpart z hn]
    dsimp [F]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hinv)
  have hCain := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hhol hFbound
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp : v ^ n * Real.exp (-v) ≤ (n.factorial : ℝ) := by
    have H := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp v hv.le n)
    calc
      v ^ n * Real.exp (-v) ≤ Real.exp v * (n.factorial : ℝ) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right H (Real.exp_nonneg _)
      _ = (n.factorial : ℝ) := by
        rw [mul_comm (Real.exp v), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hvR : (5 * D) * v = R⁻¹ := by
    dsimp [v, R]
    field_simp
  rw [hreal, one_mul]
  calc
    |(iteratedDeriv n F (x : ℂ)).re| ≤ ‖iteratedDeriv n F (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ (n.factorial : ℝ) * Real.exp (-v) / R ^ n := hCain
    _ = (5 * D) ^ n * (n.factorial : ℝ) * (v ^ n * Real.exp (-v)) := by
      rw [div_eq_mul_inv, ← inv_pow, ← hvR, mul_pow]
      ring
    _ ≤ (5 * D) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (5 * D) ^ n * (n.factorial : ℝ) ^ 2 := by ring

private theorem gevreyBound_add {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hfB : GevreyBoundOn s f) (hgB : GevreyBoundOn s g) : GevreyBoundOn s (f + g) := by
  obtain ⟨A, B, hA, hB, bf⟩ := hfB
  obtain ⟨C, D, hC, hD, bg⟩ := hgB
  refine ⟨A + C, max B D, by positivity, hB.trans_le (le_max_left ..), ?_⟩
  intro n x hx
  have hf' : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
  have hg' : ContDiffAt ℝ n g x := (hg.of_le (by simp)).contDiffAt
  rw [iteratedDeriv_add hf' hg']
  calc
    _ ≤ |iteratedDeriv n f x| + |iteratedDeriv n g x| := abs_add_le ..
    _ ≤ A * (max B D) ^ n * (n.factorial : ℝ) ^ 2 +
        C * (max B D) ^ n * (n.factorial : ℝ) ^ 2 := by
      apply add_le_add
      · exact (bf n x hx).trans (by gcongr; exact le_max_left ..)
      · exact (bg n x hx).trans (by gcongr; exact le_max_right ..)
    _ = _ := by ring

private theorem gevreyBound_productTerm {n i : ℕ} (hi : i ≤ n) {u v c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : |u| ≤ c * (i.factorial : ℝ) ^ 2)
    (hv : |v| ≤ d * ((n - i).factorial : ℝ) ^ 2) :
    |(n.choose i : ℝ) * u * v| ≤ c * d * (n.factorial : ℝ) ^ 2 := by
  have hfac : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac' : (i.factorial : ℝ) * ((n - i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_mul_factorial_dvd_factorial hi)
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ (n.choose i : ℝ) by positivity)]
  calc
    _ ≤ (n.choose i : ℝ) * (c * (i.factorial : ℝ) ^ 2) *
        (d * ((n - i).factorial : ℝ) ^ 2) := by gcongr
    _ = c * d * (((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) *
          ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) := by ring
    _ ≤ _ := by rw [hfac, pow_two]; gcongr

private theorem gevreyBound_mul {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hfB : GevreyBoundOn s f) (hgB : GevreyBoundOn s g) : GevreyBoundOn s (f * g) := by
  obtain ⟨A, B, hA, hB, bf⟩ := hfB
  obtain ⟨C, D, hC, hD, bg⟩ := hgB
  let M := max B D
  have hBM : B ≤ M := le_max_left ..
  have hDM : D ≤ M := le_max_right ..
  have hM : 0 < M := hB.trans_le hBM
  refine ⟨A * C, 2 * M, by positivity, by positivity, ?_⟩
  intro n x hx
  have hf' : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
  have hg' : ContDiffAt ℝ n g x := (hg.of_le (by simp)).contDiffAt
  rw [iteratedDeriv_mul hf' hg']
  have hsize : (n + 1 : ℝ) ≤ 2 ^ n := by
    have h : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    exact_mod_cast h n
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range (n + 1), A * C * M ^ n * (n.factorial : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hfi : |iteratedDeriv i f x| ≤ (A * M ^ i) * (i.factorial : ℝ) ^ 2 :=
        (bf i x hx).trans (by gcongr)
      have hgi : |iteratedDeriv (n - i) g x| ≤ (C * M ^ (n - i)) * ((n - i).factorial : ℝ) ^ 2 :=
        (bg (n - i) x hx).trans (by gcongr)
      calc
        _ ≤ (A * M ^ i) * (C * M ^ (n - i)) * (n.factorial : ℝ) ^ 2 :=
          gevreyBound_productTerm hin (by positivity) (by positivity) hfi hgi
        _ = _ := by
          rw [show n = i + (n - i) by omega, pow_add]
          have h : i + (n - i) - i = n - i := by omega
          rw [h, show i + (n - i) = n by omega]
          ring
    _ = (n + 1 : ℝ) * (A * C * M ^ n * (n.factorial : ℝ) ^ 2) := by simp
    _ ≤ 2 ^ n * (A * C * M ^ n * (n.factorial : ℝ) ^ 2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem gevreyBound_inv {s : Set ℝ} {f : ℝ → ℝ} {δ : ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hf0 : ∀ x, f x ≠ 0)
    (h : GevreyBoundOn s f) (hδ : 0 < δ) (hlower : ∀ x ∈ s, δ ≤ |f x|) :
    GevreyBoundOn s (fun x => (f x)⁻¹) := by
  obtain ⟨A, B, hA, hB, bf⟩ := h
  let g : ℝ → ℝ := fun x => (f x)⁻¹
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := hf.inv hf0
  have hfg : f * g = fun _ => 1 := by
    funext y
    exact mul_inv_cancel₀ (hf0 y)
  let D := max (2 * B) (2 * A * B / δ)
  have hDB : 2 * B ≤ D := le_max_left ..
  have hDA : 2 * A * B / δ ≤ D := le_max_right ..
  have hD : 0 < D := (by positivity : 0 < 2 * B).trans_le hDB
  have hratio : B / D ≤ 1 / 2 := (div_le_iff₀ hD).2 (by linarith)
  have hcoeff : A * (B / D) * 2 ≤ δ := by
    calc
      A * (B / D) * 2 = (2 * A * B) / D := by ring
      _ ≤ δ := (div_le_iff₀ hD).2 (by
        have hh := (div_le_iff₀ hδ).1 hDA
        simpa [mul_comm] using hh)
  have hgeom (n : ℕ) : (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) =
      2 * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  refine ⟨δ⁻¹, D, by positivity, hD, ?_⟩
  intro n x hx
  change |iteratedDeriv n g x| ≤ _
  have hx0 : 0 < |f x| := hδ.trans_le (hlower x hx)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [g, iteratedDeriv_zero, abs_inv] using (inv_le_inv₀ hx0 hδ).2 (hlower x hx)
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hf' : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
    have hg' : ContDiffAt ℝ n g x := (hg.of_le (by simp)).contDiffAt
    have hsum := iteratedDeriv_mul hf' hg'
    have hconst : iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x = 0 := by
      cases n with
      | zero => contradiction
      | succ k => exact iteratedDeriv_const
    rw [hfg, hconst, Finset.sum_range_succ'] at hsum
    let term (i : ℕ) : ℝ :=
      n.choose (i + 1) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - (i + 1)) g x
    have hbalance : f x * iteratedDeriv n g x = - ∑ i ∈ Finset.range n, term i := by
      apply eq_neg_of_add_eq_zero_left
      simpa [term, iteratedDeriv_zero, add_comm] using hsum.symm
    apply le_of_mul_le_mul_left _ hδ
    calc
      δ * |iteratedDeriv n g x| ≤ |f x| * |iteratedDeriv n g x| := by gcongr; exact hlower x hx
      _ = |f x * iteratedDeriv n g x| := (abs_mul ..).symm
      _ = |∑ i ∈ Finset.range n, term i| := by rw [hbalance, abs_neg]
      _ ≤ ∑ i ∈ Finset.range n, |term i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Finset.range n,
          (A * δ⁻¹ * (B / D) * D ^ n * (n.factorial : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i + 1 ≤ n := Finset.mem_range.mp hi
        have hsub : n - (i + 1) < n := by omega
        have hpow : D ^ (i + 1) * D ^ (n - (i + 1)) = D ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hin]
        have hrewrite : B = D * (B / D) := by field_simp
        have hratioPow : (B / D) ^ i ≤ (1 / 2 : ℝ) ^ i :=
          pow_le_pow_left₀ (by positivity) hratio _
        calc
          _ ≤ (A * B ^ (i + 1)) * (δ⁻¹ * D ^ (n - (i + 1))) * (n.factorial : ℝ) ^ 2 :=
            gevreyBound_productTerm hin (by positivity) (by positivity)
              (bf _ x hx) (ih _ hsub)
          _ = (A * δ⁻¹ * (B / D) * D ^ n * (n.factorial : ℝ) ^ 2) * (B / D) ^ i := by
            nth_rw 1 [hrewrite]
            rw [mul_pow]
            calc
              _ = A * δ⁻¹ * (B / D) ^ (i + 1) *
                  (D ^ (i + 1) * D ^ (n - (i + 1))) * (n.factorial : ℝ) ^ 2 := by ring
              _ = _ := by rw [hpow, pow_succ]; ring
          _ ≤ _ := by gcongr
      _ = (A * δ⁻¹ * (B / D) * D ^ n * (n.factorial : ℝ) ^ 2) *
          (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) := by rw [Finset.mul_sum]
      _ ≤ (A * δ⁻¹ * (B / D) * D ^ n * (n.factorial : ℝ) ^ 2) * 2 := by
        gcongr
        rw [hgeom]
        nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n]
      _ = (A * (B / D) * 2) * (δ⁻¹ * D ^ n * (n.factorial : ℝ) ^ 2) := by ring
      _ ≤ _ := by gcongr

theorem Conjectures.Cuts.Task4f4f6fe65ac7acde56165765 : (have x1 : ℝ → ℝ := fun (x1 : ℝ) => ((16 : ℝ) * x1 - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * x1).smoothTransition; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ) (x5 : ℝ), |iteratedDeriv x4 (fun (x6 : ℝ) => x1 (Real.exp x6)) x5| ≤ x2 * x3 ^ x4 * ↑x4.factorial ^ (2 : ℕ)) := by
  have halfGlue : expNegInvGlue (1 / 2 : ℝ) = Real.exp (-2) := by
    norm_num [expNegInvGlue]
  have denomLower (y : ℝ) : Real.exp (-2) ≤ expNegInvGlue y + expNegInvGlue (1 - y) := by
    by_cases hy : (1 / 2 : ℝ) ≤ y
    · have h := expNegInvGlue.monotone hy
      rw [halfGlue] at h
      linarith [expNegInvGlue.nonneg (1 - y)]
    · have h := expNegInvGlue.monotone (show (1 / 2 : ℝ) ≤ 1 - y by linarith)
      rw [halfGlue] at h
      linarith [expNegInvGlue.nonneg y]
  have gluedSmooth (a b : ℝ) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => expNegInvGlue (a * Real.exp x + b)) :=
    expNegInvGlue.contDiff.comp (by fun_prop)
  have transitionSmooth (a b : ℝ) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (a * Real.exp x + b).smoothTransition) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have transition (a b : ℝ) :
      GevreyBoundOn (Set.Iic 0) (fun x => (a * Real.exp x + b).smoothTransition) := by
    let f : ℝ → ℝ := fun x => expNegInvGlue (a * Real.exp x + b)
    let g : ℝ → ℝ := fun x => expNegInvGlue ((-a) * Real.exp x + (1 - b))
    let denominator := f + g
    have hf := gluedSmooth a b
    have hg := gluedSmooth (-a) (1 - b)
    have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) denominator := hf.add hg
    have hdEq (x : ℝ) : denominator x =
        expNegInvGlue (a * Real.exp x + b) + expNegInvGlue (1 - (a * Real.exp x + b)) := by
      change expNegInvGlue (a * Real.exp x + b) + expNegInvGlue ((-a) * Real.exp x + (1 - b)) = _
      rw [show (-a) * Real.exp x + (1 - b) = 1 - (a * Real.exp x + b) by ring]
    have hdPos (x : ℝ) : 0 < denominator x := by
      rw [hdEq]
      exact Real.smoothTransition.pos_denom _
    have hdNe (x : ℝ) : denominator x ≠ 0 := (hdPos x).ne'
    have hbound : GevreyBoundOn (Set.Iic 0) denominator :=
      gevreyBound_add hf hg (gevreyGlueAffineExp a b) (gevreyGlueAffineExp (-a) (1 - b))
    have hInv := gevreyBound_inv hd hdNe hbound (Real.exp_pos (-2)) (by
      intro x _
      rw [abs_of_pos (hdPos x), hdEq]
      exact denomLower _)
    have h := gevreyBound_mul hf (hd.inv hdNe) (gevreyGlueAffineExp a b) hInv
    have heq : (f * (fun x => (denominator x)⁻¹)) =
        (fun x => (a * Real.exp x + b).smoothTransition) := by
      funext x
      change f x * (denominator x)⁻¹ = _
      rw [hdEq, Real.smoothTransition, div_eq_mul_inv]
    exact heq ▸ h
  let f : ℝ → ℝ := fun x => (16 * Real.exp x - 1).smoothTransition
  let g : ℝ → ℝ := fun x => (15 - 16 * Real.exp x).smoothTransition
  let cutoff := f * g
  have hfEq : (fun x : ℝ => (16 * Real.exp x + (-1)).smoothTransition) = f := by
    funext x
    rw [show f x = (16 * Real.exp x - 1).smoothTransition by rfl, sub_eq_add_neg]
  have hgEq : (fun x : ℝ => ((-16) * Real.exp x + 15).smoothTransition) = g := by
    funext x
    rw [show g x = (15 - 16 * Real.exp x).smoothTransition by rfl]
    congr 1
    ring
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := hfEq ▸ transitionSmooth 16 (-1)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := hgEq ▸ transitionSmooth (-16) 15
  obtain ⟨A, B, hA, hB, hders⟩ := gevreyBound_mul hf hg
    (hfEq ▸ transition 16 (-1)) (hgEq ▸ transition (-16) 15)
  refine ⟨A, B, hA, hB, ?_⟩
  intro n x
  change |iteratedDeriv n cutoff x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (2 : ℕ)
  by_cases hx : x ≤ 0
  · exact hders n x hx
  · have heq : cutoff =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hx)] with y hy
      have hExp : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
      change f y * (15 - 16 * Real.exp y).smoothTransition = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 15 - 16 * Real.exp y ≤ 0), mul_zero]
    rw [Filter.EventuallyEq.iteratedDeriv_eq n heq, iteratedDeriv_const_zero, abs_zero]
    positivity
