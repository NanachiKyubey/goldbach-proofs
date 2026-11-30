import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.GmPrimitiveEulerLoss
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc
import Mathlib

/-!
Formalization of L-goldbach-gm-unsmooth-psi-ap:
Grenie-Molteni (2019, Corollary 1) explicit GRH bound for psi(x; d, a).

Structure of the proof:
- Part 1: Large moduli d >= sqrt x via Task2cd45dcb6a324c35c44bc6fc.
- Part 2: Analytic smoothed explicit formula + tent-kernel unsmoothing + GRH zero-sum
  estimate covering all x >= 320000 and most pairs (x, d) below 320000.
- Part 3: Elementary W-wheel upper bound for W in {2, 6, 30, 210, 2310} plus trivial
  nonnegativity, covering remaining large-modulus pairs below 320000.
- Part 4: Finite pure-kernel prime-bitmask certificate covering the finite residual box
  below 320000.
-/

noncomputable section

namespace Conjectures.Goldbach.GmUnsmoothPsiApAux

open Real Complex MeasureTheory Set Filter Finset ArithmeticFunction
open scoped Topology

abbrev GRHHyp : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def smoothPhi (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1
  else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2)
  else 0

def mellinKernel (δ : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) -
    Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) / ((δ : ℂ) * s)) ^ 2

def psiAP (t : ℝ) (d a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n

def thetaAP (t : ℝ) (d a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq d p a), Real.log (p : ℝ)

def rhsBound (x : ℝ) (d : ℕ) : ℝ :=
  Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
    Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))

section Part1LargeModulus

lemma part1_large_modulus {x : ℝ} (hx : 100 ≤ x) {d a : ℕ} (hdsqrt : Real.sqrt x ≤ (d : ℝ)) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d :=
  Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc x d a hx hdsqrt

end Part1LargeModulus

section Part2Analytic

lemma zero_re_eq_half (hGRH : GRHHyp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (hzero : DirichletCharacter.LFunction χ ρ = 0) :
    ρ.re = 1 / 2 :=
  GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ hre0 hre1 hzero

lemma norm_cpow_of_re_eq_half {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, Real.sqrt_eq_rpow]

lemma half_le_norm_of_re_eq_half {ρ : ℂ} (hre : ρ.re = 1 / 2) : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
  calc (1 / 2 : ℝ) = |ρ.re| := by rw [hre]; norm_num
    _ ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ

lemma smoothPhi_nonneg {δ w : ℝ} (hδ : 0 < δ) : 0 ≤ smoothPhi δ w := by
  unfold smoothPhi
  split_ifs with h1 h2 h3
  · norm_num
  · have h2δ : 0 < 2 * δ ^ 2 := by positivity
    rw [sub_nonneg, div_le_one h2δ]
    nlinarith
  · positivity
  · norm_num

lemma smoothPhi_le_one {δ w : ℝ} (hδ : 0 < δ) : smoothPhi δ w ≤ 1 := by
  unfold smoothPhi
  split_ifs with h1 h2 h3
  · norm_num
  · have : 0 ≤ (w + δ) ^ 2 / (2 * δ ^ 2) := by positivity
    linarith
  · have h2δ : 0 < 2 * δ ^ 2 := by positivity
    rw [div_le_one h2δ]
    nlinarith
  · norm_num

lemma smoothPhi_eq_one_of_le {δ w : ℝ} (hw : w ≤ -δ) : smoothPhi δ w = 1 := by
  unfold smoothPhi
  simp [hw]

lemma smoothPhi_eq_zero_of_ge {δ w : ℝ} (hδ : 0 < δ) (hw : δ ≤ w) : smoothPhi δ w = 0 := by
  unfold smoothPhi
  have h1 : ¬ w ≤ -δ := by linarith
  have h2 : ¬ w ≤ 0 := by linarith
  have h3 : ¬ w < δ := not_lt_of_ge hw
  simp [h1, h2, h3]

lemma smoothPhi_eq_window (δ w : ℝ) : smoothPhi δ w = GoldbachR581.Triangular.window δ w := rfl

lemma grh_implies_rh (hGRH : GRHHyp) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne1
  have h := hGRH 1 1 s hs (Or.inr hne1)
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

lemma totient_ge_two_of_three_le {d : ℕ} (hd : 3 ≤ d) : 2 ≤ d.totient := by
  have h := Nat.totient_even (show 2 < d by omega)
  have hpos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  rcases h with ⟨k, hk⟩
  omega

lemma exp_sub_one_le_of_nonneg_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ u + u ^ 2 := by
  have hb := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; linarith) (n := 2) (by norm_num)
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [Finset.sum_range_succ, Finset.sum_range_one, sq_abs] at h1
  norm_num [Nat.factorial] at h1
  nlinarith [sq_nonneg u]

lemma one_sub_exp_neg_le_of_nonneg {u : ℝ} : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

lemma sinh_div_sq_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 8) :
    ((Real.exp u - Real.exp (-u)) / (2 * u)) ^ 2 ≤ 1 + u ^ 2 / 2 := by
  have h_hi : Real.exp u ≤ 1 + u + u ^ 2 / 2 + 2 / 9 * u ^ 3 := by
    have hb := Real.exp_bound (x := u) (by rw [abs_of_pos hu0]; linarith) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    norm_num [Nat.factorial] at hb
    rw [abs_of_pos hu0, abs_le] at hb
    linarith [hb.2]
  have h_lo : 1 - u + u ^ 2 / 2 - 2 / 9 * u ^ 3 ≤ Real.exp (-u) := by
    have hb := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_pos hu0]; linarith) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
    norm_num [Nat.factorial] at hb
    rw [abs_of_pos hu0, abs_le] at hb
    linarith [hb.1]
  have hdiff : (Real.exp u - Real.exp (-u)) / (2 * u) ≤ 1 + 2 / 9 * u ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp u - Real.exp (-u) ≤ 2 * u + 4 / 9 * u ^ 3 := by linarith
    calc Real.exp u - Real.exp (-u) ≤ 2 * u + 4 / 9 * u ^ 3 := h1
      _ = (1 + 2 / 9 * u ^ 2) * (2 * u) := by ring
  have hnn : 0 ≤ (Real.exp u - Real.exp (-u)) / (2 * u) := by
    refine div_nonneg ?_ (by positivity)
    linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  have h4 : u ^ 4 ≤ u ^ 2 / 64 := by
    have hu2 : u ^ 2 ≤ 1 / 64 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)
    nlinarith
  calc ((Real.exp u - Real.exp (-u)) / (2 * u)) ^ 2
      ≤ (1 + 2 / 9 * u ^ 2) ^ 2 := pow_le_pow_left₀ hnn hdiff 2
    _ = 1 + (4 / 9) * u ^ 2 + (4 / 81) * u ^ 4 := by ring
    _ ≤ 1 + u ^ 2 / 2 := by linarith [sq_nonneg u]

lemma sinh_div_sq_ge_one {u : ℝ} (hu0 : 0 < u) :
    1 ≤ ((Real.exp u - Real.exp (-u)) / (2 * u)) ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => 2 * x) 2 t :=
      ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hnonneg : ∀ t : ℝ, 0 ≤ Real.exp t + Real.exp (-t) - 2 := by
    intro t
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have hid : Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
      have e1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [show (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 =
        Real.exp (t / 2) ^ 2 - 2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) + Real.exp (-(t / 2)) ^ 2 by ring]
    linarith
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt)
    (fun t => by rw [(hderiv t).deriv]; exact hnonneg t)
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : 0 ≤ f u := hf0.symm.trans_le (hmono hu0.le)
  have hge1 : 1 ≤ (Real.exp u - Real.exp (-u)) / (2 * u) := by
    rw [one_le_div (by positivity)]
    dsimp [f] at hfu
    linarith
  nlinarith

lemma cosh_sq_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 8) :
    ((Real.exp u + Real.exp (-u)) / 2) ^ 2 ≤ 1 + 2 * u ^ 2 := by
  have heq : ((Real.exp u + Real.exp (-u)) / 2) ^ 2 =
      1 + ((Real.exp u - Real.exp (-u)) / 2) ^ 2 := by
    have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [heq]
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · norm_num
  · have hs := sinh_div_sq_le hpos hu1
    have h1 : ((Real.exp u - Real.exp (-u)) / 2) ^ 2 =
        u ^ 2 * ((Real.exp u - Real.exp (-u)) / (2 * u)) ^ 2 := by
      field_simp [hpos.ne']
    rw [h1]
    have hmul : u ^ 2 * ((Real.exp u - Real.exp (-u)) / (2 * u)) ^ 2 ≤ u ^ 2 * (1 + u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg u)
    nlinarith [sq_nonneg u, show u ^ 2 ≤ 1 / 64 by nlinarith]

lemma mellinKernel_bound_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖mellinKernel δ ρ‖ ≤ 1 + δ ^ 2 / 32 ∧
      (0 < |ρ.im| → ‖mellinKernel δ ρ‖ ≤ 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2)) := by
  have hρne : ρ ≠ 0 := fun h => by norm_num [h] at hre
  have hm_eq := (Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρne).1
  change (∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ))) =
      mellinKernel δ ρ at hm_eq
  have hm_half := (Conjectures.Goldbach.GmSmoothingKernelMellin δ ((1 / 2 : ℝ) : ℂ) hδ0 (by norm_num)).1
  have hm1 : ‖mellinKernel δ ρ‖ ≤ 1 + δ ^ 2 / 32 := by
    let g : ℝ → ℂ := fun v => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ))
    have hnorm_le : ‖∫ v in (-δ)..δ, g v‖ ≤ ∫ v in (-δ)..δ, ‖g v‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hgn : ∫ v in (-δ)..δ, ‖g v‖ =
        ∫ v in (-δ)..δ, ((1 / δ) * (1 - |v| / δ)) * Real.exp ((1 / 2 : ℝ) * v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      have hker : 0 ≤ (1 / δ) * (1 - |v| / δ) :=
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ0 (abs_le.mpr ⟨hv.1, hv.2⟩)
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker, Complex.norm_exp]
      have hre_v : (ρ * (v : ℂ)).re = (1 / 2 : ℝ) * v := by simp [Complex.mul_re, hre]
      rw [hre_v]
    have hre_half : (∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) *
        Complex.exp (((1 / 2 : ℝ) : ℂ) * (v : ℂ))).re =
        ∫ v in (-δ)..δ, ((1 / δ) * (1 - |v| / δ)) * Real.exp ((1 / 2 : ℝ) * v) := by
      have hof : (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) *
          Complex.exp (((1 / 2 : ℝ) : ℂ) * (v : ℂ))) =
          fun v : ℝ => ((((1 / δ) * (1 - |v| / δ)) * Real.exp ((1 / 2 : ℝ) * v) : ℝ) : ℂ) := by
        ext v
        push_cast
        rfl
      rw [hof, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hm_rhs_re : (((Complex.exp (((δ / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) /
        ((δ : ℂ) * ((1 / 2 : ℝ) : ℂ))) ^ 2).re =
        ((Real.exp (δ / 4) - Real.exp (-(δ / 4))) / (2 * (δ / 4))) ^ 2 := by
      have harg1 : (((δ / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = ((δ / 4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have harg2 : (((-(δ / 2) : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = ((-(δ / 4) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have hden : ((δ : ℂ) * ((1 / 2 : ℝ) : ℂ)) = ((2 * (δ / 4) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      rw [harg1, harg2, hden, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hs := sinh_div_sq_le (show 0 < δ / 4 by linarith) (by linarith)
    calc ‖mellinKernel δ ρ‖
        = ‖∫ v in (-δ)..δ, g v‖ := by rw [← hm_eq]
      _ ≤ ∫ v in (-δ)..δ, ‖g v‖ := hnorm_le
      _ = (∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) *
            Complex.exp (((1 / 2 : ℝ) : ℂ) * (v : ℂ))).re := by rw [hgn, hre_half]
      _ = ((Real.exp (δ / 4) - Real.exp (-(δ / 4))) / (2 * (δ / 4))) ^ 2 := by
          have hm_half' := congrArg Complex.re hm_half
          rw [hm_half', hm_rhs_re]
      _ ≤ 1 + (δ / 4) ^ 2 / 2 := hs
      _ = 1 + δ ^ 2 / 32 := by ring
  refine ⟨hm1, fun _ => ?_⟩
  have hnorm : ‖mellinKernel δ ρ‖ =
      ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)‖ ^ 2 /
        (δ ^ 2 * ‖ρ‖ ^ 2) := by
    unfold mellinKernel
    rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le, div_pow, mul_pow]
  rw [hnorm]
  have hA : ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ)‖ = Real.exp (δ / 4) := by
    rw [Complex.norm_exp]
    have : (((δ / 2 : ℝ) : ℂ) * ρ).re = δ / 4 := by simp [Complex.mul_re, hre]; ring
    rw [this]
  have hB : ‖Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)‖ = Real.exp (-(δ / 4)) := by
    rw [Complex.norm_exp]
    have : (((-(δ / 2) : ℝ) : ℂ) * ρ).re = -(δ / 4) := by simp [Complex.mul_re, hre]; ring
    rw [this]
  have hsub : ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)‖ ≤
      Real.exp (δ / 4) + Real.exp (-(δ / 4)) := by
    calc _ ≤ ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ)‖ + ‖Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)‖ :=
          norm_sub_le _ _
      _ = Real.exp (δ / 4) + Real.exp (-(δ / 4)) := by rw [hA, hB]
  have hc := cosh_sq_le (show 0 ≤ δ / 4 by linarith) (by linarith)
  have hsq : ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)‖ ^ 2 ≤
      4 * (1 + δ ^ 2 / 8) := by
    calc _ ≤ (Real.exp (δ / 4) + Real.exp (-(δ / 4))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
      _ = 4 * ((Real.exp (δ / 4) + Real.exp (-(δ / 4))) / 2) ^ 2 := by ring
      _ ≤ 4 * (1 + 2 * (δ / 4) ^ 2) := by gcongr
      _ = 4 * (1 + δ ^ 2 / 8) := by ring
  exact div_le_div_of_nonneg_right hsq (by positivity)

lemma tent_ker_nonneg {δ v : ℝ} (hδ : 0 < δ) (hv : |v| ≤ δ) :
    0 ≤ (1 / δ) * (1 - |v| / δ) :=
  Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ hv

lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hcongr : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hcongr]
    exact hfi.add hfs

lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_sum s f (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hcongr : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add hfi hfs,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma intervalIntegrable_tent_step {δ a : ℝ} (hδ : 0 < δ) {lo hi : ℝ} (hle : lo ≤ hi) (w : ℝ) :
    IntervalIntegrable (fun v => ((1 / δ) * (1 - |v| / δ)) * (if w ≤ v then a else 0)) volume lo hi := by
  let K : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
  have hKc : Continuous K := continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  have hae_zero : ∀ {b c : ℝ}, b ≤ c → c ≤ w →
      (fun _ : ℝ => (0 : ℝ)) =ᵐ[volume.restrict (Set.uIoc b c)]
        (fun v => K v * (if w ≤ v then a else 0)) := by
    intro b c hbc hcw
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (show ∀ᵐ v ∂volume, v ≠ w by rw [ae_iff]; simp)] with v hv hne
    rw [Set.uIoc_of_le hbc] at hv
    have hlt : ¬ w ≤ v := fun hwv => hne (le_antisymm (hv.2.trans hcw) hwv)
    simp [hlt]
  have hae_const : ∀ {b c : ℝ}, b ≤ c → w ≤ b →
      (fun v => K v * a) =ᵐ[volume.restrict (Set.uIoc b c)]
        (fun v => K v * (if w ≤ v then a else 0)) := by
    intro b c hbc hwb
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Set.uIoc_of_le hbc] at hv
    simp [hwb.trans hv.1.le]
  by_cases hw_lo : w ≤ lo
  · exact ((hKc.mul continuous_const).intervalIntegrable lo hi).congr_ae (hae_const hle hw_lo)
  · by_cases hw_hi : hi ≤ w
    · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (hae_zero hle hw_hi)
    · push Not at hw_lo hw_hi
      have h1 := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (hae_zero hw_lo.le le_rfl)
      have h2 := ((hKc.mul continuous_const).intervalIntegrable w hi).congr_ae (hae_const hw_hi.le le_rfl)
      exact h1.trans h2

lemma tent_integral_eq_smoothPhi {δ w : ℝ} (hδ : 0 < δ) :
    (∫ v in (-δ)..δ, ((1 / δ) * (1 - |v| / δ)) * (if w ≤ v then (1 : ℝ) else 0)) =
      smoothPhi δ w := by
  let K : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
  have hKc : Continuous K := continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  have hK1 : ∫ v in (-δ)..δ, K v = 1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
  have hKpos_half : ∫ v in (0 : ℝ)..δ, K v = 1 / 2 := by
    have hr : ∫ v in (0 : ℝ)..δ, K v = ∫ v in (0 : ℝ)..δ, (1 / δ + (-(1 / δ ^ 2)) * v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hδ.le] at hv
      dsimp only [K]
      rw [abs_of_nonneg hv.1]
      field_simp; ring
    rw [hr, Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_lin]
    field_simp; ring
  by_cases hw_lo : w ≤ -δ
  · rw [smoothPhi_eq_one_of_le hw_lo]
    calc (∫ v in (-δ)..δ, K v * (if w ≤ v then (1 : ℝ) else 0))
        = ∫ v in (-δ)..δ, K v := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le (by linarith)] at hv
          rw [if_pos (hw_lo.trans hv.1), mul_one]
      _ = 1 := hK1
  · by_cases hw_hi : δ ≤ w
    · rw [smoothPhi_eq_zero_of_ge hδ hw_hi]
      have hsub : ∫ v in (-δ)..δ, K v * (if w ≤ v then (1 : ℝ) else 0) =
          ∫ v in (-δ)..δ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (by simp : volume {v : ℝ | ¬ v ≠ δ} = 0)] with v hne hmem
        rw [Set.uIoc_of_le (by linarith)] at hmem
        have hlt : v < w := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) hw_hi
        rw [if_neg (not_le_of_gt hlt), mul_zero]
      rw [hsub, intervalIntegral.integral_zero]
    · push Not at hw_lo hw_hi
      have hi1 := intervalIntegrable_tent_step (a := (1 : ℝ)) hδ hw_lo.le w
      have hi2 := intervalIntegrable_tent_step (a := (1 : ℝ)) hδ hw_hi.le w
      have h0 : ∫ v in (-δ)..w, K v * (if w ≤ v then (1 : ℝ) else 0) = 0 := by
        calc ∫ v in (-δ)..w, K v * (if w ≤ v then (1 : ℝ) else 0)
            = ∫ v in (-δ)..w, (0 : ℝ) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [ae_iff.mpr (by simp : volume {v : ℝ | ¬ v ≠ w} = 0)] with v hne hmem
              rw [Set.uIoc_of_le hw_lo.le] at hmem
              rw [if_neg (not_le_of_gt (lt_of_le_of_ne hmem.2 hne)), mul_zero]
          _ = 0 := intervalIntegral.integral_zero
      have hpos_int : ∫ v in w..δ, K v * (if w ≤ v then (1 : ℝ) else 0) = ∫ v in w..δ, K v := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hw_hi.le] at hv
        rw [if_pos hv.1, mul_one]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h0, zero_add, hpos_int]
      unfold smoothPhi
      rw [if_neg (not_le_of_gt hw_lo)]
      split_ifs with hw0
      · have hsplit2 : ∫ v in w..δ, K v = (∫ v in w..0, K v) + (∫ v in (0 : ℝ)..δ, K v) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hKc.intervalIntegrable w 0) (hKc.intervalIntegrable 0 δ)).symm
        have hl : ∫ v in w..0, K v = ∫ v in w..0, (1 / δ + (1 / δ ^ 2) * v) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le hw0] at hv
          dsimp only [K]
          rw [abs_of_nonpos hv.2]
          field_simp; ring
        rw [hsplit2, hl, Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_lin, hKpos_half]
        field_simp; ring
      · push Not at hw0
        have hr : ∫ v in w..δ, K v = ∫ v in w..δ, (1 / δ + (-(1 / δ ^ 2)) * v) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [Set.uIcc_of_le hw_hi.le] at hv
          dsimp only [K]
          rw [abs_of_nonneg (hw0.le.trans hv.1)]
          field_simp; ring
        rw [hr, Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_lin]
        field_simp; ring

lemma smooth_principal_avg_bounds (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {y δ : ℝ} (hy_lo : 73.2 ≤ y * Real.exp (-δ)) (hδ : 0 < δ) :
    let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
    y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 -
        Real.sqrt (y * Real.exp δ) * (Real.log (y * Real.exp δ)) ^ 2 / (8 * Real.pi) -
        (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ S_princ ∧
      S_princ ≤
        y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 +
          Real.sqrt (y * Real.exp δ) * (Real.log (y * Real.exp δ)) ^ 2 / (8 * Real.pi) := by
  intro S_princ
  have hy_pos : 0 < y := by
    have : 0 < Real.exp (-δ) := Real.exp_pos _
    nlinarith
  have hexpy_ge : 1 ≤ Real.exp δ * y := by
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
    have hy1 : 1 ≤ y := by
      have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    nlinarith
  let N := ⌊Real.exp δ * y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor hexpy_ge
  have hS_eq : S_princ = ∑ n ∈ Finset.Icc 1 N,
      (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0 : ℝ)) *
        smoothPhi δ (Real.log ((n : ℝ) / y)) := by
    dsimp [S_princ]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : Nat.Coprime n d
    · have hunit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hc
      rw [if_pos hc, MulChar.one_apply hunit, mul_one, Complex.ofReal_re, mul_comm]
    · have hz : (1 : DirichletCharacter ℂ d) (n : ZMod d) = 0 := by
        simpa using ((1 : DirichletCharacter ℂ d).apply_eq_zero_iff (n : ℤ)).2
          (fun h => hc (Nat.isCoprime_iff_coprime.mp h))
      rw [if_neg hc, hz, mul_zero, Complex.zero_re, zero_mul]
  let K : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
  have hKc : Continuous K := continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  have hK1 : ∫ v in (-δ)..δ, K v = 1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
  let c : ℕ → ℝ := fun n => if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else 0
  have hiff_log : ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, (n : ℝ) ≤ y * Real.exp v ↔ Real.log ((n : ℝ) / y) ≤ v := by
    intro n hn v
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [mul_comm y (Real.exp v), ← div_le_iff₀ hy_pos]
    constructor
    · intro h; calc Real.log ((n : ℝ) / y) ≤ Real.log (Real.exp v) := Real.log_le_log (div_pos hn0 hy_pos) h
        _ = v := Real.log_exp v
    · intro h; calc (n : ℝ) / y = Real.exp (Real.log ((n : ℝ) / y)) := (Real.exp_log (div_pos hn0 hy_pos)).symm
        _ ≤ Real.exp v := Real.exp_le_exp.mpr h
  have hterm_int : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun v => K v * (if (n : ℝ) ≤ y * Real.exp v then c n else 0)) volume (-δ) δ := by
    intro n hn
    have h1 := (Finset.mem_Icc.mp hn).1
    have hint_raw := intervalIntegrable_tent_step (a := c n) hδ (by linarith : -δ ≤ δ) (Real.log ((n : ℝ) / y))
    have hfun : (fun v => K v * (if Real.log ((n : ℝ) / y) ≤ v then c n else 0)) =
        fun v => K v * (if (n : ℝ) ≤ y * Real.exp v then c n else 0) := by
      ext v
      by_cases h : (n : ℝ) ≤ y * Real.exp v
      · have hw' := (hiff_log n h1 v).mp h; simp [h, hw']
      · have hw' : ¬ Real.log ((n : ℝ) / y) ≤ v := fun hm => h ((hiff_log n h1 v).mpr hm); simp [h, hw']
    rw [← hfun]
    exact hint_raw
  have hS_int : S_princ = ∫ v in (-δ)..δ, K v *
      (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) := by
    have hsum_eq : (fun v => K v * ∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) =
        fun v => ∑ n ∈ Finset.Icc 1 N, K v * (if (n : ℝ) ≤ y * Real.exp v then c n else 0) := by
      ext v; rw [Finset.mul_sum]
    rw [hsum_eq, intervalIntegral_sum _ _ hterm_int, hS_eq]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := (Finset.mem_Icc.mp hn).1
    have hfun : (fun v => K v * (if (n : ℝ) ≤ y * Real.exp v then c n else 0)) =
        fun v => c n * (K v * (if Real.log ((n : ℝ) / y) ≤ v then (1 : ℝ) else 0)) := by
      ext v
      by_cases h : (n : ℝ) ≤ y * Real.exp v
      · have hw' := (hiff_log n h1 v).mp h; simp [h, hw', mul_comm]
      · have hw' : ¬ Real.log ((n : ℝ) / y) ≤ v := fun hm => h ((hiff_log n h1 v).mpr hm); simp [h, hw']
    rw [hfun, intervalIntegral.integral_const_mul, tent_integral_eq_smoothPhi hδ]
  have hinner_eq : ∀ v ∈ Set.Icc (-δ) δ,
      (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) =
        ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp v⌋₊, c n := by
    intro v hv
    have hv_le : y * Real.exp v ≤ Real.exp δ * y := by
      rw [mul_comm (Real.exp δ) y]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy_pos.le
    have hfl : ⌊y * Real.exp v⌋₊ ≤ N := Nat.floor_mono hv_le
    have hyv_nn : 0 ≤ y * Real.exp v := by positivity
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hn1, _⟩, hn_le⟩ => ⟨hn1, (Nat.le_floor_iff hyv_nn).mpr hn_le⟩,
      fun ⟨hn1, hn_fl⟩ => ⟨⟨hn1, hn_fl.trans hfl⟩, (Nat.le_floor_iff hyv_nn).mp hn_fl⟩⟩
  let E : ℝ := Real.sqrt (y * Real.exp δ) * (Real.log (y * Real.exp δ)) ^ 2 / (8 * Real.pi)
  let L_euler : ℝ := (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y)
  have hE_bound : ∀ v ∈ Set.Icc (-δ) δ,
      y * Real.exp v - E - L_euler ≤
        (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) ∧
      (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) ≤
        y * Real.exp v + E := by
    intro v hv
    rw [hinner_eq v hv]
    have hyv_ge : 73.2 ≤ y * Real.exp v := by
      calc (73.2 : ℝ) ≤ y * Real.exp (-δ) := hy_lo
        _ ≤ y * Real.exp v := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy_pos.le
    have hyv_le : y * Real.exp v ≤ y * Real.exp δ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy_pos.le
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi (grh_implies_rh hGRH) (y * Real.exp v) hyv_ge
    set ψv := ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp v⌋₊, ArithmeticFunction.vonMangoldt n
    have hψ_le_E : Real.sqrt (y * Real.exp v) * (Real.log (y * Real.exp v)) ^ 2 / (8 * Real.pi) ≤ E := by
      have hsq : Real.sqrt (y * Real.exp v) ≤ Real.sqrt (y * Real.exp δ) := Real.sqrt_le_sqrt hyv_le
      have hlog : Real.log (y * Real.exp v) ≤ Real.log (y * Real.exp δ) := Real.log_le_log (by linarith) hyv_le
      have hlog_nn : 0 ≤ Real.log (y * Real.exp v) := Real.log_nonneg (by linarith)
      have h1 : Real.sqrt (y * Real.exp v) * (Real.log (y * Real.exp v)) ^ 2 ≤
          Real.sqrt (y * Real.exp δ) * (Real.log (y * Real.exp δ)) ^ 2 :=
        mul_le_mul hsq (pow_le_pow_left₀ hlog_nn hlog 2) (by positivity) (Real.sqrt_nonneg _)
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hc_le_ψ : ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp v⌋₊, c n ≤ ψv := by
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp [c]; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg
    have hψ_sub_c : ψv - ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp v⌋₊, c n ≤ L_euler := by
      have hsub_eq : ψv - ∑ n ∈ Finset.Icc 1 ⌊y * Real.exp v⌋₊, c n =
          ∑ n ∈ (Finset.Icc 1 ⌊y * Real.exp v⌋₊).filter (fun n => ¬ Nat.Coprime n d),
            ArithmeticFunction.vonMangoldt n := by
        dsimp [ψv, c]
        rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      rw [hsub_eq]
      have hsub_set : (Finset.Icc 1 ⌊y * Real.exp v⌋₊).filter (fun n => ¬ Nat.Coprime n d) ⊆
          (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n d) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        have hfl : ⌊y * Real.exp v⌋₊ ≤ N := Nat.floor_mono (by
          rw [mul_comm (Real.exp δ) y]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy_pos.le)
        exact ⟨by omega, hn.2⟩
      have hle_N := Finset.sum_le_sum_of_subset_of_nonneg hsub_set
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg) (f := ArithmeticFunction.vonMangoldt)
      refine hle_N.trans ?_
      have hd1 : 1 ≤ d := by omega
      refine (Conjectures.Goldbach.FiniteFixedNonunitMangoldt d N hd1 hN1).trans ?_
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (Nat.floor_le (by positivity)))
        (Nat.cast_nonneg _)
    rcases abs_le.mp hsch with ⟨hsch_lo, hsch_hi⟩
    exact ⟨by linarith only [hsch_lo, hψ_le_E, hψ_sub_c], by linarith only [hsch_hi, hc_le_ψ, hψ_le_E]⟩
  have hmain_exp : ∫ v in (-δ)..δ, K v * (y * Real.exp v) =
      y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have hm1 := (Conjectures.Goldbach.GmSmoothingKernelMellin δ (1 : ℂ) hδ one_ne_zero).1
    have hre1 : (∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) *
        Complex.exp ((1 : ℂ) * (v : ℂ))).re =
        ∫ v in (-δ)..δ, K v * Real.exp v := by
      have hof : (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp ((1 : ℂ) * (v : ℂ))) =
          fun v : ℝ => ((K v * Real.exp v : ℝ) : ℂ) := by
        ext v; simp [K, Complex.ofReal_exp]
      rw [hof, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hrhs_re : (((Complex.exp (((δ / 2 : ℝ) : ℂ) * (1 : ℂ)) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * (1 : ℂ))) / ((δ : ℂ) * (1 : ℂ))) ^ 2).re =
        ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
      have hcoe : ((Complex.exp (((δ / 2 : ℝ) : ℂ) * (1 : ℂ)) -
          Complex.exp (((-(δ / 2) : ℝ) : ℂ) * (1 : ℂ))) / ((δ : ℂ) * (1 : ℂ))) ^ 2 =
          ((((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) := by
        push_cast; simp
      rw [hcoe, Complex.ofReal_re]
    have hKv_exp : ∫ v in (-δ)..δ, K v * Real.exp v =
        ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
      have hm1' := congrArg Complex.re hm1
      rw [← hre1, hm1', hrhs_re]
    have hmul_eq : (fun v : ℝ => K v * (y * Real.exp v)) = fun v : ℝ => y * (K v * Real.exp v) := by
      ext v; ring
    rw [hmul_eq, intervalIntegral.integral_const_mul, hKv_exp]
  have hi_mid : IntervalIntegrable (fun v => K v *
      (∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0)) volume (-δ) δ := by
    have hsum_eq : (fun v => K v * ∑ n ∈ Finset.Icc 1 N, if (n : ℝ) ≤ y * Real.exp v then c n else 0) =
        fun v => ∑ n ∈ Finset.Icc 1 N, K v * (if (n : ℝ) ≤ y * Real.exp v then c n else 0) := by
      ext v; rw [Finset.mul_sum]
    rw [hsum_eq]
    exact intervalIntegrable_sum _ _ hterm_int
  have hi_exp : IntervalIntegrable (fun v => K v * (y * Real.exp v)) volume (-δ) δ :=
    (hKc.mul (continuous_const.mul Real.continuous_exp)).intervalIntegrable (-δ) δ
  have hi_const : ∀ A : ℝ, IntervalIntegrable (fun v => K v * A) volume (-δ) δ := fun A =>
    (hKc.mul continuous_const).intervalIntegrable (-δ) δ
  have hlo_int : ∫ v in (-δ)..δ, (K v * (y * Real.exp v) - K v * (E + L_euler)) =
      y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - E - L_euler := by
    rw [intervalIntegral.integral_sub hi_exp (hi_const (E + L_euler)), hmain_exp]
    have hKmul : ∫ v in (-δ)..δ, K v * (E + L_euler) = (E + L_euler) := by
      rw [intervalIntegral.integral_mul_const, hK1, one_mul]
    rw [hKmul]; ring
  have hhi_int : ∫ v in (-δ)..δ, (K v * (y * Real.exp v) + K v * E) =
      y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 + E := by
    rw [intervalIntegral.integral_add hi_exp (hi_const E), hmain_exp]
    have hKmul : ∫ v in (-δ)..δ, K v * E = E := by
      rw [intervalIntegral.integral_mul_const, hK1, one_mul]
    rw [hKmul]
  have hlo_le : ∫ v in (-δ)..δ, (K v * (y * Real.exp v) - K v * (E + L_euler)) ≤ S_princ := by
    rw [hS_int]
    refine intervalIntegral.integral_mono_on (by linarith) (hi_exp.sub (hi_const (E + L_euler))) hi_mid ?_
    intro v hv
    have := mul_le_mul_of_nonneg_left (hE_bound v hv).1 (tent_ker_nonneg hδ (abs_le.mpr hv))
    linarith
  have hhi_le : S_princ ≤ ∫ v in (-δ)..δ, (K v * (y * Real.exp v) + K v * E) := by
    rw [hS_int]
    refine intervalIntegral.integral_mono_on (by linarith) hi_mid (hi_exp.add (hi_const E)) ?_
    intro v hv
    have := mul_le_mul_of_nonneg_left (hE_bound v hv).2 (tent_ker_nonneg hδ (abs_le.mpr hv))
    linarith
  rw [hlo_int] at hlo_le
  rw [hhi_int] at hhi_le
  exact ⟨hlo_le, hhi_le⟩

lemma conductor_le_half_of_mod_four_eq_two {d : ℕ} (hd : 3 ≤ d) (hmod : d % 4 = 2)
    (χ : DirichletCharacter ℂ d) :
    χ.conductor ≤ d / 2 := by
  haveI : NeZero d := ⟨by omega⟩
  set q := χ.conductor
  have hqd : q ∣ d := DirichletCharacter.conductor_dvd_level χ
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
  by_cases hq_even : 2 ∣ q
  · exfalso
    rcases hq_even with ⟨m, hqm⟩
    have hm_ne : m ≠ 0 := by intro hm; rw [hm, mul_zero] at hqm; omega
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h2m : 2 ∣ m := by omega
      rcases h2m with ⟨t, ht⟩
      rcases hqd with ⟨k, hdk⟩
      have hd4 : d = 4 * (t * k) := by nlinarith
      omega
    have hm_dvd : m ∣ q := ⟨2, by omega⟩
    haveI : NeZero q := ⟨hq0.ne'⟩
    haveI : NeZero m := ⟨hm_ne⟩
    let χq := χ.primitiveCharacter
    have hker : (ZMod.unitsMap hm_dvd).ker ≤ χq.toUnitHom.ker := by
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      have hu1 : u = 1 := by
        ext
        have hval_mod : (u : ZMod q).val % m = 1 % m := by
          have := congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) hu
          rw [Units.val_one, ZMod.unitsMap_val] at this
          have hcast : ((u : ZMod q).val : ZMod m) = ((1 : ℕ) : ZMod m) := by
            simpa [ZMod.natCast_zmod_val] using this
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        have hucop : Nat.Coprime (u : ZMod q).val q := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
          exact u.isUnit
        have hu_odd : (u : ZMod q).val % 2 = 1 := by
          have h2 : Nat.Coprime (u : ZMod q).val 2 := hucop.coprime_dvd_right ⟨m, hqm⟩
          have hnot2 : ¬ 2 ∣ (u : ZMod q).val := fun h => by
            have hd2 := Nat.dvd_gcd h (dvd_refl 2)
            rw [h2.gcd_eq_one] at hd2; omega
          omega
        by_cases hm1 : m = 1
        · have hq2 : q = 2 := by omega
          have hlt : (u : ZMod q).val < 2 := by rw [← hq2]; exact ZMod.val_lt _
          have hu_val1 : (u : ZMod q).val = 1 := by omega
          rw [← ZMod.natCast_zmod_val (u : ZMod q), hu_val1, Nat.cast_one]; rfl
        · have hm2 : 1 < m := by omega
          have hge1 : 1 ≤ (u : ZMod q).val := by
            by_contra h0
            have hz0 : (u : ZMod q).val = 0 := by omega
            rw [hz0, Nat.coprime_zero_left] at hucop
            omega
          set uv : ℕ := (u : ZMod q).val
          have hm_mod : Nat.ModEq m 1 uv := hval_mod.symm
          have hm_dvd_diff : m ∣ uv - 1 := (Nat.modEq_iff_dvd' hge1).mp hm_mod
          have huv_odd : uv % 2 = 1 := hu_odd
          have huv_ge1 : 1 ≤ uv := hge1
          have h2_dvd_diff : 2 ∣ uv - 1 := ⟨uv / 2, by omega⟩
          have hcop2m : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)
          have hq_dvd_diff : q ∣ (u : ZMod q).val - 1 := by
            nth_rw 1 [hqm]
            exact hcop2m.mul_dvd_of_dvd_of_dvd h2_dvd_diff hm_dvd_diff
          have hval_lt : (u : ZMod q).val < q := ZMod.val_lt _
          have hval1 : (u : ZMod q).val = 1 := by
            rcases hq_dvd_diff with ⟨t, ht⟩
            rcases Nat.eq_zero_or_pos t with rfl | htpos
            · omega
            · have : q ≤ q * t := Nat.le_mul_of_pos_right q htpos; omega
          rw [← ZMod.natCast_zmod_val (u : ZMod q), hval1, Nat.cast_one]; rfl
      rw [hu1, map_one]
    have hft : χq.FactorsThrough m := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd).mpr hker
    have hcond_dvd : χq.conductor ≤ m := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χq).mpr hft)
    have hprim : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have heq_q : χq.conductor = q := hprim
    rw [heq_q] at hcond_dvd
    omega
  · rcases hqd with ⟨k, hdk⟩
    have hk_even : 2 ∣ k := by
      by_contra hk_odd
      have hq_mod : q % 2 = 1 := by omega
      have hk_mod : k % 2 = 1 := by omega
      have hqk_mod : (q * k) % 2 = 1 := by rw [Nat.mul_mod, hq_mod, hk_mod]
      omega
    rcases hk_even with ⟨t, rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · omega
    · have hqd2 : 2 * q ≤ q * (2 * t) := by
        calc 2 * q = q * 2 := by ring
          _ ≤ q * (2 * t) := Nat.mul_le_mul_left q (by omega)
      omega

-- Stieltjes + nUpper zero-sum bounds (shared by mellinKernel and lowerReference)

lemma inv_sub_inv_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / a - 1 / b = ∫ v in a..b, 1 / v ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -1 / v)
    (f' := fun v : ℝ => 1 / v ^ 2) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((hasDerivAt_const v (-1 : ℝ)).div (hasDerivAt_id v) hv0).congr_deriv
        (by dsimp; field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt))
  rw [h]; ring

lemma inv_cube_sub_inv_cube_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / a ^ 3 - 1 / b ^ 3 = ∫ v in a..b, 3 / v ^ 4 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -1 / v ^ 3)
    (f' := fun v : ℝ => 3 / v ^ 4) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((hasDerivAt_const v (-1 : ℝ)).div ((hasDerivAt_id v).pow 3) (pow_ne_zero 3 hv0)).congr_deriv
        (by dsimp; field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt))
  rw [h]; ring

lemma integral_one_div (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in a..b, 1 / v = Real.log b - Real.log a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun v : ℝ => 1 / v)
    (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      simpa [one_div] using Real.hasDerivAt_log hv0)
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div continuousAt_id hv0).continuousWithinAt))

lemma integral_log_div (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in a..b, Real.log v / v = (Real.log b ^ 2 - Real.log a ^ 2) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => Real.log v ^ 2 / 2)
    (f' := fun v : ℝ => Real.log v / v) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (((Real.hasDerivAt_log hv0).pow 2).div_const (2 : ℝ)).congr_deriv
        (by dsimp; field_simp [hv0]))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((Real.continuousAt_log hv0).div continuousAt_id hv0).continuousWithinAt))
  rw [h]; ring

lemma integral_log_div_sq (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, Real.log v / v ^ 2 = (1 + Real.log a) / a - (1 + Real.log b) / b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => -(1 + Real.log v) / v)
    (f' := fun v : ℝ => Real.log v / v ^ 2) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hnum : HasDerivAt (fun v : ℝ => -(1 + Real.log v)) (-(v⁻¹)) v :=
        ((hasDerivAt_const v (1 : ℝ)).add (Real.hasDerivAt_log hv0)).neg.congr_deriv (by simp)
      exact (hnum.div (hasDerivAt_id v) hv0).congr_deriv (by dsimp; field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((Real.continuousAt_log hv0).div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt))
  rw [h]; ring

lemma integral_log_div_cube (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, Real.log v / v ^ 3 =
      (2 * Real.log a + 1) / (4 * a ^ 2) - (2 * Real.log b + 1) / (4 * b ^ 2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => -(2 * Real.log v + 1) / (4 * v ^ 2))
    (f' := fun v : ℝ => Real.log v / v ^ 3) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hnum : HasDerivAt (fun v : ℝ => -(2 * Real.log v + 1)) (-(2 * v⁻¹)) v :=
        (((hasDerivAt_const v (2 : ℝ) |>.mul (Real.hasDerivAt_log hv0)).add
          (hasDerivAt_const v (1 : ℝ))).neg).congr_deriv (by simp)
      have hden : HasDerivAt (fun v : ℝ => 4 * v ^ 2) (8 * v) v :=
        ((hasDerivAt_const v (4 : ℝ)).mul ((hasDerivAt_id v).pow 2)).congr_deriv (by simp; ring)
      exact (hnum.div hden (by positivity)).congr_deriv (by field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((Real.continuousAt_log hv0).div (continuousAt_id.pow 3) (pow_ne_zero 3 hv0)).continuousWithinAt))
  rw [h]; ring

lemma integral_log_div_quart (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, Real.log v / v ^ 4 =
      (3 * Real.log a + 1) / (9 * a ^ 3) - (3 * Real.log b + 1) / (9 * b ^ 3) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => -(3 * Real.log v + 1) / (9 * v ^ 3))
    (f' := fun v : ℝ => Real.log v / v ^ 4) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hnum : HasDerivAt (fun v : ℝ => -(3 * Real.log v + 1)) (-(3 * v⁻¹)) v :=
        (((hasDerivAt_const v (3 : ℝ) |>.mul (Real.hasDerivAt_log hv0)).add
          (hasDerivAt_const v (1 : ℝ))).neg).congr_deriv (by simp)
      have hden : HasDerivAt (fun v : ℝ => 9 * v ^ 3) (27 * v ^ 2) v :=
        ((hasDerivAt_const v (9 : ℝ)).mul ((hasDerivAt_id v).pow 3)).congr_deriv (by simp; ring)
      exact (hnum.div hden (by positivity)).congr_deriv (by field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact ((Real.continuousAt_log hv0).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt))
  rw [h]; ring

def nUpper (q : ℕ) (v : ℝ) : ℝ :=
  (v / Real.pi) * Real.log ((q : ℝ) * v / (2 * Real.pi * Real.exp 1)) +
    0.35 * Real.log ((q : ℝ) * v) + 6.5

lemma zeroCount_le_nUpper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (Z : Finset ℂ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0)
    {v : ℝ} (hv2 : 2 ≤ v) (hvT : v ≤ T) :
    (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ v),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ nUpper q v := by
  obtain ⟨Zv, hZv_mem, hZv_bound⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ v hv2
  have hfeq : Z.filter (fun ρ => |ρ.im| ≤ v) = Zv := by
    ext s
    rw [Finset.mem_filter, hZ, hZv_mem]
    constructor
    · rintro ⟨⟨h1, h2, _, h4⟩, hsv⟩; exact ⟨h1, h2, hsv, h4⟩
    · rintro ⟨h1, h2, hsv, h4⟩; exact ⟨⟨h1, h2, hsv.trans hvT, h4⟩, hsv⟩
  rw [hfeq]
  have h1 := (abs_sub_le_iff.mp hZv_bound).1
  push_cast at h1 ⊢
  unfold nUpper
  linarith

lemma stieltjes_sum_le
    (S : Finset ℂ) (w : ℂ → ℝ) (_hw : ∀ ρ ∈ S, 0 ≤ w ρ)
    (a b : ℝ) (hab : a ≤ b) (hS : ∀ ρ ∈ S, a < |ρ.im| ∧ |ρ.im| ≤ b)
    (F g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_nn : ∀ v ∈ Set.Icc a b, 0 ≤ g v)
    (hF : ∀ ρ ∈ S, F |ρ.im| = F b + ∫ v in |ρ.im|..b, g v)
    (Nup : ℝ → ℝ) (hNup : ContinuousOn Nup (Set.Icc a b))
    (hNle : ∀ v ∈ Set.Icc a b, (∑ ρ ∈ S.filter (fun ρ => |ρ.im| < v), w ρ) ≤ Nup v) :
    (∑ ρ ∈ S, w ρ * F |ρ.im|) ≤
      (∑ ρ ∈ S, w ρ) * F b + ∫ v in a..b, Nup v * g v := by
  have hint_ind : ∀ ρ ∈ S, IntervalIntegrable (Set.indicator (Set.Ioi |ρ.im|) (fun v => w ρ * g v)) volume a b := by
    intro ρ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hI : IntegrableOn (fun v => w ρ * g v) (Set.Ioc a b) volume :=
      ((hg_cont.const_mul (w ρ)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hI.indicator measurableSet_Ioi
  have hind_eq : ∀ ρ ∈ S,
      ∫ v in a..b, Set.indicator (Set.Ioi |ρ.im|) (fun v => w ρ * g v) v =
        w ρ * ∫ v in |ρ.im|..b, g v := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hS ρ hρ
    have hinter : Set.Ioi |ρ.im| ∩ Set.Ioc a b = Set.Ioc |ρ.im| b := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨hv1, _, hv2⟩ => ⟨hv1, hv2⟩, fun ⟨hv1, hv2⟩ => ⟨hv1, h1.trans hv1, hv2⟩⟩
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h2,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hinter, MeasureTheory.integral_const_mul]
  have hterm : ∀ ρ ∈ S, w ρ * F |ρ.im| =
      w ρ * F b + ∫ v in a..b, Set.indicator (Set.Ioi |ρ.im|) (fun v => w ρ * g v) v := by
    intro ρ hρ
    rw [hF ρ hρ, mul_add, hind_eq ρ hρ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  gcongr
  rw [← intervalIntegral_sum S _ hint_ind]
  refine intervalIntegral.integral_mono_on hab (intervalIntegrable_sum S _ hint_ind)
    ((hNup.mul hg_cont).intervalIntegrable_of_Icc hab) ?_
  intro v hv
  calc (∑ ρ ∈ S, Set.indicator (Set.Ioi |ρ.im|) (fun t => w ρ * g t) v)
      = (∑ ρ ∈ S, (if |ρ.im| < v then w ρ else (0 : ℝ)) * g v) := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hlt : |ρ.im| < v <;> simp [hlt]
    _ = (∑ ρ ∈ S, if |ρ.im| < v then w ρ else (0 : ℝ)) * g v := (Finset.sum_mul _ _ _).symm
    _ = (∑ ρ ∈ S.filter (fun ρ => |ρ.im| < v), w ρ) * g v := by rw [Finset.sum_filter]
    _ ≤ Nup v * g v := mul_le_mul_of_nonneg_right (hNle v hv) (hg_nn v hv)

lemma nUpper_continuousOn (q : ℕ) (hq : 1 ≤ q) {a b : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (nUpper q) (Set.Icc a b) := by
  unfold nUpper
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hf1 : ContinuousOn (fun v : ℝ => (q : ℝ) * v / (2 * Real.pi * Real.exp 1)) (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).div_const _
  have hl1 : ContinuousOn (fun v : ℝ => Real.log ((q : ℝ) * v / (2 * Real.pi * Real.exp 1))) (Set.Icc a b) :=
    hf1.log (fun v hv => ne_of_gt (div_pos (mul_pos hq0 (by linarith [hv.1])) (by positivity)))
  have hf2 : ContinuousOn (fun v : ℝ => (q : ℝ) * v) (Set.Icc a b) :=
    continuousOn_const.mul continuousOn_id
  have hl2 : ContinuousOn (fun v : ℝ => Real.log ((q : ℝ) * v)) (Set.Icc a b) :=
    hf2.log (fun v hv => ne_of_gt (mul_pos hq0 (by linarith [hv.1])))
  exact (((continuousOn_id.div_const Real.pi).mul hl1).add (continuousOn_const.mul hl2)).add continuousOn_const

lemma integral_nUpper_div_sq (d : ℕ) (hd : 1 ≤ d) {U : ℝ} (hU : 2 ≤ U) :
    ∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2 ≤
      (1 / Real.pi) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2) +
        (Real.log U ^ 2 - Real.log 2 ^ 2) / 2) +
      (0.35 * Real.log (d : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let c0 := Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1))
  let c1 := 0.35 * Real.log (d : ℝ) + 6.5
  have hsplit : ∀ v ∈ Set.Icc (2 : ℝ) U, nUpper d v / v ^ 2 =
      (c0 / Real.pi) * (1 / v) + (1 / Real.pi) * (Real.log v / v) +
        c1 * (1 / v ^ 2) + 0.35 * (Real.log v / v ^ 2) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hlog1 : Real.log ((d : ℝ) * v / (2 * Real.pi * Real.exp 1)) = c0 + Real.log v := by
      rw [show (d : ℝ) * v / (2 * Real.pi * Real.exp 1) =
          ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * v by ring,
        Real.log_mul (by positivity) hv0.ne']
    have hlog2 : Real.log ((d : ℝ) * v) = Real.log (d : ℝ) + Real.log v :=
      Real.log_mul hd0.ne' hv0.ne'
    unfold nUpper
    rw [hlog1, hlog2]
    dsimp [c0, c1]; field_simp [hv0.ne']; ring
  have i1 : IntervalIntegrable (fun v => (c0 / Real.pi) * (1 / v)) volume 2 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun v hv => ne_of_gt (by linarith [hv.1]))))
  have i2 : IntervalIntegrable (fun v => (1 / Real.pi) * (Real.log v / v)) volume 2 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv => ne_of_gt (by linarith [hv.1]))).div
        continuousOn_id (fun v hv => ne_of_gt (by linarith [hv.1]))))
  have i3 : IntervalIntegrable (fun v => c1 * (1 / v ^ 2)) volume 2 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))))
  have i4 : IntervalIntegrable (fun v => 0.35 * (Real.log v / v ^ 2)) volume 2 U :=
    ContinuousOn.intervalIntegrable_of_Icc hU
      (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv => ne_of_gt (by linarith [hv.1]))).div
        (continuousOn_id.pow 2) (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))))
  have heq_int : ∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2 =
      ∫ v in (2 : ℝ)..U, (c0 / Real.pi) * (1 / v) + (1 / Real.pi) * (Real.log v / v) +
        c1 * (1 / v ^ 2) + 0.35 * (Real.log v / v ^ 2) :=
    intervalIntegral.integral_congr (fun v hv => by rw [Set.uIcc_of_le hU] at hv; exact hsplit v hv)
  rw [heq_int, intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div 2 U (by norm_num) hU, integral_log_div 2 U (by norm_num) hU,
    ← inv_sub_inv_eq_integral (by norm_num) hU, integral_log_div_sq 2 U (by norm_num) hU]
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]
    linarith [Real.log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ (d : ℝ))]
  have hUpos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ 1 + Real.log U := by linarith [Real.log_nonneg (by linarith : 1 ≤ U)]
  have ht1 : 0 ≤ c1 / U := div_nonneg hc1_nn hUpos.le
  have ht2 : 0 ≤ 0.35 * ((1 + Real.log U) / U) := mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
  have halg : (c0 / Real.pi) * (Real.log U - Real.log 2) +
        (1 / Real.pi) * ((Real.log U ^ 2 - Real.log 2 ^ 2) / 2) +
        c1 * (1 / 2 - 1 / U) + 0.35 * ((1 + Real.log 2) / 2 - (1 + Real.log U) / U) +
      c1 / U + 0.35 * ((1 + Real.log U) / U) =
      (1 / Real.pi) * (c0 * (Real.log U - Real.log 2) + (Real.log U ^ 2 - Real.log 2 ^ 2) / 2) +
        c1 / 2 + 0.35 * (1 + Real.log 2) / 2 := by ring
  dsimp [c0, c1] at halg ht1 ht2 ⊢
  linarith

lemma integral_one_div_cube (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in a..b, (1 : ℝ) / v ^ 3 = (1 / a ^ 2 - 1 / b ^ 2) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -1 / (2 * v ^ 2))
    (f' := fun v : ℝ => 1 / v ^ 3) (a := a) (b := b)
    (fun v hv => by
      rw [Set.uIcc_of_le hab] at hv
      have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hv.1)
      have hden : HasDerivAt (fun v : ℝ => 2 * v ^ 2) (4 * v) v :=
        ((hasDerivAt_const v (2 : ℝ)).mul ((hasDerivAt_id v).pow 2)).congr_deriv (by simp; ring)
      exact ((hasDerivAt_const v (-1 : ℝ)).div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv0))).congr_deriv
        (by field_simp [hv0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by
      intro v hv
      have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hv.1)
      exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hv0)).continuousWithinAt))
  rw [h]; ring

lemma quart_tail_nonneg (d : ℕ) (hd : 2 ≤ d) {T : ℝ} (hT : 6 ≤ T) :
    0 ≤ 2 * Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) + 2 * Real.log T + 1 := by
  have hTpos : 0 < T := by linarith
  have hdt : (12 : ℝ) ≤ (d : ℝ) * T := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have h12_exp : 2 * Real.pi * Real.exp (1 / 2) < 12 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 1.8 := by
      have := Real.exp_one_lt_d9
      have hsq : Real.sqrt (Real.exp 1) < 1.8 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      have hseq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
      linarith
    nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.exp_pos (1 / 2 : ℝ)]
  have he_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have harg : Real.exp (-(1 / 2 : ℝ)) ≤ ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * T := by
    rw [Real.exp_neg, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_div, inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos _)]
    have hmul : 2 * Real.pi * Real.exp 1 ≤ 12 * Real.exp (1 / 2) := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hdt_exp : 12 * Real.exp (1 / 2) ≤ (d : ℝ) * T * Real.exp (1 / 2) :=
      mul_le_mul_of_nonneg_right hdt (Real.exp_pos _).le
    rw [show (2⁻¹ : ℝ) = (1 / 2 : ℝ) by norm_num]
    linarith
  have hlog_ge : -(1 / 2 : ℝ) ≤ Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) + Real.log T := by
    rw [← Real.log_mul (by positivity) hTpos.ne']
    calc -(1 / 2 : ℝ) = Real.log (Real.exp (-(1 / 2 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (((d : ℝ) / (2 * Real.pi * Real.exp 1)) * T) :=
          Real.log_le_log (Real.exp_pos _) harg
  linarith

lemma integral_nUpper_div_quart (d : ℕ) (hd : 2 ≤ d) {U T : ℝ} (hU : 6 ≤ U) (hUT : U ≤ T) :
    3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) ≤
      (3 / (2 * Real.pi)) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) + Real.log U + 1 / 2) +
      (0.35 * Real.log (d : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let c0 := Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1))
  let c1 := 0.35 * Real.log (d : ℝ) + 6.5
  have hsplit : ∀ v ∈ Set.Icc U T, nUpper d v / v ^ 4 =
      (c0 / Real.pi) * (1 / v ^ 3) + (1 / Real.pi) * (Real.log v / v ^ 3) +
        c1 * (1 / v ^ 4) + 0.35 * (Real.log v / v ^ 4) := by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hlog1 : Real.log ((d : ℝ) * v / (2 * Real.pi * Real.exp 1)) = c0 + Real.log v := by
      rw [show (d : ℝ) * v / (2 * Real.pi * Real.exp 1) =
          ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * v by ring,
        Real.log_mul (by positivity) hv0.ne']
    have hlog2 : Real.log ((d : ℝ) * v) = Real.log (d : ℝ) + Real.log v :=
      Real.log_mul hd0.ne' hv0.ne'
    unfold nUpper
    rw [hlog1, hlog2]
    dsimp [c0, c1]; field_simp [hv0.ne']; ring
  have hUpos : 0 < U := by linarith
  have hTpos : 0 < T := by linarith
  have i1 : IntervalIntegrable (fun v : ℝ => (c0 / Real.pi) * (1 / v ^ 3)) volume U T :=
    ContinuousOn.intervalIntegrable_of_Icc hUT (fun v hv =>
      (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3)
        (pow_ne_zero 3 (by change v ≠ 0; exact ne_of_gt (by linarith [hv.1]))))).continuousWithinAt)
  have i2 : IntervalIntegrable (fun v : ℝ => (1 / Real.pi) * (Real.log v / v ^ 3)) volume U T :=
    ContinuousOn.intervalIntegrable_of_Icc hUT (fun v hv =>
      (continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt (by linarith [hv.1]))).div
        (continuousAt_id.pow 3) (pow_ne_zero 3 (by change v ≠ 0; exact ne_of_gt (by linarith [hv.1]))))).continuousWithinAt)
  have i3 : IntervalIntegrable (fun v : ℝ => c1 * (1 / v ^ 4)) volume U T :=
    ContinuousOn.intervalIntegrable_of_Icc hUT (fun v hv =>
      (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4)
        (pow_ne_zero 4 (by change v ≠ 0; exact ne_of_gt (by linarith [hv.1]))))).continuousWithinAt)
  have i4 : IntervalIntegrable (fun v : ℝ => 0.35 * (Real.log v / v ^ 4)) volume U T :=
    ContinuousOn.intervalIntegrable_of_Icc hUT (fun v hv =>
      (continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt (by linarith [hv.1]))).div
        (continuousAt_id.pow 4) (pow_ne_zero 4 (by change v ≠ 0; exact ne_of_gt (by linarith [hv.1]))))).continuousWithinAt)
  have hquart : ∫ v in U..T, 1 / v ^ 4 = (1 / U ^ 3 - 1 / T ^ 3) / 3 := by
    have h := inv_cube_sub_inv_cube_eq_integral (by linarith) hUT
    have h3 : ∫ v in U..T, 3 / v ^ 4 = 3 * ∫ v in U..T, 1 / v ^ 4 := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul, ← one_div]; ring
    linarith
  have heq_int : ∫ v in U..T, nUpper d v / v ^ 4 =
      ∫ v in U..T, (c0 / Real.pi) * (1 / v ^ 3) + (1 / Real.pi) * (Real.log v / v ^ 3) +
        c1 * (1 / v ^ 4) + 0.35 * (Real.log v / v ^ 4) :=
    intervalIntegral.integral_congr (fun v hv => by rw [Set.uIcc_of_le hUT] at hv; exact hsplit v hv)
  rw [heq_int, intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_cube U T hUpos hUT, integral_log_div_cube U T (by linarith) hUT,
    hquart, integral_log_div_quart U T (by linarith) hUT]
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]
    linarith [Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ))]
  have hlogT3_nn : 0 ≤ 3 * Real.log T + 1 := by linarith [Real.log_nonneg (by linarith : 1 ≤ T)]
  have hTpos_main : 0 ≤ 2 * c0 + 2 * Real.log T + 1 := quart_tail_nonneg d hd (by linarith)
  have hrem_nn : 0 ≤ 3 * U ^ 2 * ((1 / Real.pi) * ((2 * c0 + 2 * Real.log T + 1) / (4 * T ^ 2)) +
      c1 * (1 / T ^ 3 / 3) + 0.35 * ((3 * Real.log T + 1) / (9 * T ^ 3))) := by
    have hpi : 0 < 1 / Real.pi := by positivity
    positivity
  have heq : 3 * U ^ 2 *
        ((c0 / Real.pi) * ((1 / U ^ 2 - 1 / T ^ 2) / 2) +
         (1 / Real.pi) * ((2 * Real.log U + 1) / (4 * U ^ 2) - (2 * Real.log T + 1) / (4 * T ^ 2)) +
         c1 * ((1 / U ^ 3 - 1 / T ^ 3) / 3) +
         0.35 * ((3 * Real.log U + 1) / (9 * U ^ 3) - (3 * Real.log T + 1) / (9 * T ^ 3))) +
      3 * U ^ 2 * ((1 / Real.pi) * ((2 * c0 + 2 * Real.log T + 1) / (4 * T ^ 2)) +
        c1 * (1 / T ^ 3 / 3) + 0.35 * ((3 * Real.log T + 1) / (9 * T ^ 3))) =
      (3 / (2 * Real.pi)) * (c0 + Real.log U + 1 / 2) +
        (c1 + 0.35 * (Real.log U + 1 / 3)) / U := by
    field_simp [hUpos.ne', hTpos.ne', Real.pi_ne_zero]; ring
  dsimp [c0, c1] at hrem_nn heq ⊢
  linarith

def zeroSumPart12 (d : ℕ) (U : ℝ) : ℝ :=
  1.5 * nUpper d 2 +
    (1 / Real.pi) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2) +
      (Real.log U ^ 2 - Real.log 2 ^ 2) / 2) +
    (0.35 * Real.log (d : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2

def zeroSumPart3 (d : ℕ) (U : ℝ) : ℝ :=
  (3 / (2 * Real.pi)) * (Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) + Real.log U + 1 / 2) +
    (0.35 * Real.log (d : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U

lemma zero_sum_weight_bound {q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hqd : q ≤ d)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T Cm Ct : ℝ} (hU : 6 ≤ U) (hUT : U ≤ T) (hCm : 0 ≤ Cm) (hCmCt : Cm ≤ Ct)
    (Z : Finset ℂ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0)
    (w : ℂ → ℝ)
    (hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 → w ρ ≤ Cm * (2 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)))
    (hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w ρ ≤ Cm * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im|))
    (hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w ρ ≤ Ct * (U ^ 2 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im| ^ 3)) :
    (∑ ρ ∈ Z, w ρ) ≤
      Cm * zeroSumPart12 d U + Ct * (zeroSumPart3 d U + U ^ 2 * nUpper d T / T ^ 3) := by
  have hU2 : 2 ≤ U := by linarith
  have hd1 : 1 ≤ d := by omega
  have hqdR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
  have hnUpper_mono : ∀ {v : ℝ}, 2 ≤ v → nUpper q v ≤ nUpper d v := by
    intro v hv
    unfold nUpper
    have hv0 : 0 < v := by linarith
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 : Real.log ((q : ℝ) * v / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((d : ℝ) * v / (2 * Real.pi * Real.exp 1)) := by
      refine Real.log_le_log (by positivity) ?_; gcongr
    have h2 : Real.log ((q : ℝ) * v) ≤ Real.log ((d : ℝ) * v) :=
      Real.log_le_log (by positivity) (by gcongr)
    nlinarith [div_nonneg hv0.le Real.pi_pos.le]
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
  let Nle : ℝ → ℝ := fun v => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ v), m ρ
  have hm_nn : ∀ ρ, 0 ≤ m ρ := fun _ => Nat.cast_nonneg _
  have hNle_ub : ∀ {v : ℝ}, 2 ≤ v → v ≤ T → Nle v ≤ nUpper d v := fun hv2 hvT =>
    (zeroCount_le_nUpper χ hχ Z hZ hv2 hvT).trans (hnUpper_mono hv2)
  let Z1 := Z.filter (fun ρ => |ρ.im| ≤ 2)
  let Z2 := Z.filter (fun ρ => 2 < |ρ.im| ∧ |ρ.im| ≤ U)
  let Z3 := Z.filter (fun ρ => U < |ρ.im| ∧ |ρ.im| ≤ T)
  have hpart : Z = Z1 ∪ Z2 ∪ Z3 := by
    ext ρ
    simp only [Z1, Z2, Z3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      have him := ((hZ ρ).mp hρ).2.2.1
      rcases le_or_gt |ρ.im| 2 with h2 | h2
      · exact Or.inl (Or.inl ⟨hρ, h2⟩)
      · rcases le_or_gt |ρ.im| U with hU' | hU'
        · exact Or.inl (Or.inr ⟨hρ, h2, hU'⟩)
        · exact Or.inr ⟨hρ, hU', him⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro ρ h1 h2; simp only [Z1, Z2, Finset.mem_filter] at h1 h2; linarith
  have hd123 : Disjoint (Z1 ∪ Z2) Z3 := by
    rw [Finset.disjoint_left]; intro ρ h12 h3
    simp only [Z1, Z2, Z3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> linarith
  have hsum_split : ∑ ρ ∈ Z, w ρ = (∑ ρ ∈ Z1, w ρ) + (∑ ρ ∈ Z2, w ρ) + (∑ ρ ∈ Z3, w ρ) := by
    rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hZ1 : ∑ ρ ∈ Z1, w ρ ≤ Cm * (2 * Nle 2) := by
    calc ∑ ρ ∈ Z1, w ρ ≤ ∑ ρ ∈ Z1, Cm * (2 * m ρ) := Finset.sum_le_sum fun ρ hρ =>
          hw1 ρ (Finset.mem_filter.mp hρ).1 (Finset.mem_filter.mp hρ).2
      _ = Cm * (2 * Nle 2) := by simp_rw [← Finset.mul_sum]; rfl
  have hZ2_sum : ∑ ρ ∈ Z2, m ρ = Nle U - Nle 2 := by
    have hu : Z.filter (fun ρ => |ρ.im| ≤ U) = Z1 ∪ Z2 := by
      ext ρ; simp only [Z1, Z2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hρ, hU'⟩
        rcases le_or_gt |ρ.im| 2 with h2 | h2
        · exact Or.inl ⟨hρ, h2⟩
        · exact Or.inr ⟨hρ, h2, hU'⟩
      · rintro (⟨hρ, h2⟩ | ⟨hρ, _, hU'⟩)
        · exact ⟨hρ, h2.trans hU2⟩
        · exact ⟨hρ, hU'⟩
    have hnu : Nle U = Nle 2 + ∑ ρ ∈ Z2, m ρ := by
      change ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ U), m ρ = _
      rw [hu, Finset.sum_union hd12]
    linarith
  have hZ2 : ∑ ρ ∈ Z2, w ρ ≤
      Cm * ((Nle U - Nle 2) / U + ∫ v in (2 : ℝ)..U, (nUpper d v - Nle 2) * (1 / v ^ 2)) := by
    have hstep1 : ∑ ρ ∈ Z2, w ρ ≤ Cm * ∑ ρ ∈ Z2, m ρ * (1 / |ρ.im|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hρZ, h2, hU'⟩ := Finset.mem_filter.mp hρ
      exact (hw2 ρ hρZ h2 hU').trans_eq (by ring)
    have hg_cont2 : ContinuousOn (fun v : ℝ => 1 / v ^ 2) (Set.Icc 2 U) := fun v hv => by
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt
    have hst : ∑ ρ ∈ Z2, m ρ * (1 / |ρ.im|) ≤
        (∑ ρ ∈ Z2, m ρ) * (1 / U) + ∫ v in (2 : ℝ)..U, (nUpper d v - Nle 2) * (1 / v ^ 2) := by
      refine stieltjes_sum_le Z2 m (fun ρ _ => hm_nn ρ) 2 U hU2
        (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
        (fun v => 1 / v) (fun v => 1 / v ^ 2) hg_cont2
        (fun v _ => by positivity)
        (fun ρ hρ => by
          obtain ⟨_, h2, hU'⟩ := Finset.mem_filter.mp hρ
          exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq => by linarith)
        (fun v => nUpper d v - Nle 2)
        ((nUpper_continuousOn d hd1 (by norm_num)).sub continuousOn_const)
        (fun v hv => by
          have hsub : Z1 ∪ Z2.filter (fun ρ => |ρ.im| < v) ⊆ Z.filter (fun ρ => |ρ.im| ≤ v) := by
            intro ρ hρ
            simp only [Finset.mem_union, Finset.mem_filter, Z1, Z2] at hρ ⊢
            rcases hρ with ⟨hρZ, h2⟩ | ⟨⟨hρZ, _, _⟩, hlt⟩
            · exact ⟨hρZ, h2.trans hv.1⟩
            · exact ⟨hρZ, hlt.le⟩
          have hd_sub : Disjoint Z1 (Z2.filter (fun ρ => |ρ.im| < v)) :=
            Disjoint.mono_right (Finset.filter_subset _ _) hd12
          have hsum_le : Nle 2 + ∑ ρ ∈ Z2.filter (fun ρ => |ρ.im| < v), m ρ ≤ Nle v := by
            calc Nle 2 + ∑ ρ ∈ Z2.filter (fun ρ => |ρ.im| < v), m ρ
                = ∑ ρ ∈ Z1 ∪ Z2.filter (fun ρ => |ρ.im| < v), m ρ := (Finset.sum_union hd_sub).symm
              _ ≤ Nle v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm_nn _)
          linarith [hNle_ub hv.1 (hv.2.trans hUT)])
    rw [hZ2_sum, mul_one_div] at hst
    exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
  have hZ3_sum : ∑ ρ ∈ Z3, m ρ = Nle T - Nle U := by
    have hu : Z.filter (fun ρ => |ρ.im| ≤ T) = Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3 := by
      ext ρ; simp only [Z3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hρ, hT'⟩
        rcases le_or_gt |ρ.im| U with hU' | hU'
        · exact Or.inl ⟨hρ, hU'⟩
        · exact Or.inr ⟨hρ, hU', hT'⟩
      · rintro (⟨hρ, hU'⟩ | ⟨hρ, _, hT'⟩)
        · exact ⟨hρ, hU'.trans hUT⟩
        · exact ⟨hρ, hT'⟩
    have hd_UT : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ U)) Z3 := by
      rw [Finset.disjoint_left]; intro ρ h1 h3; simp only [Z3, Finset.mem_filter] at h1 h3; linarith
    have hnt : Nle T = Nle U + ∑ ρ ∈ Z3, m ρ := by
      change ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ T), m ρ = _
      rw [hu, Finset.sum_union hd_UT]
    linarith
  have hCt : 0 ≤ Ct := hCm.trans hCmCt
  have hZ3 : ∑ ρ ∈ Z3, w ρ ≤
      Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
        ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4))) := by
    have hstep1 : ∑ ρ ∈ Z3, w ρ ≤ Ct * (U ^ 2 * ∑ ρ ∈ Z3, m ρ * (1 / |ρ.im| ^ 3)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨hρZ, hU', hT'⟩ := Finset.mem_filter.mp hρ
      exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
    have hg_cont4 : ContinuousOn (fun v : ℝ => 3 / v ^ 4) (Set.Icc U T) := fun v hv => by
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt
    have hst : ∑ ρ ∈ Z3, m ρ * (1 / |ρ.im| ^ 3) ≤
        (∑ ρ ∈ Z3, m ρ) * (1 / T ^ 3) + ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4) := by
      refine stieltjes_sum_le Z3 m (fun ρ _ => hm_nn ρ) U T hUT
        (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
        (fun v => 1 / v ^ 3) (fun v => 3 / v ^ 4) hg_cont4
        (fun v _ => by positivity)
        (fun ρ hρ => by
          obtain ⟨_, hU', hT'⟩ := Finset.mem_filter.mp hρ
          exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq => by linarith)
        (fun v => nUpper d v - Nle U)
        ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
        (fun v hv => by
          have hsub : Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3.filter (fun ρ => |ρ.im| < v) ⊆
              Z.filter (fun ρ => |ρ.im| ≤ v) := by
            intro ρ hρ
            simp only [Finset.mem_union, Finset.mem_filter, Z3] at hρ ⊢
            rcases hρ with ⟨hρZ, hU'⟩ | ⟨⟨hρZ, _, _⟩, hlt⟩
            · exact ⟨hρZ, hU'.trans hv.1⟩
            · exact ⟨hρZ, hlt.le⟩
          have hd_sub : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ U)) (Z3.filter (fun ρ => |ρ.im| < v)) := by
            rw [Finset.disjoint_left]; intro ρ h1 h3; simp only [Finset.mem_filter, Z3] at h1 h3; linarith
          have hsum_le : Nle U + ∑ ρ ∈ Z3.filter (fun ρ => |ρ.im| < v), m ρ ≤ Nle v := by
            calc Nle U + ∑ ρ ∈ Z3.filter (fun ρ => |ρ.im| < v), m ρ
                = ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ U) ∪ Z3.filter (fun ρ => |ρ.im| < v), m ρ :=
                  (Finset.sum_union hd_sub).symm
              _ ≤ Nle v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm_nn _)
          linarith [hNle_ub (hU2.trans hv.1) hv.2])
    rw [hZ3_sum, mul_one_div] at hst
    exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
  have hI2_int : ∫ v in (2 : ℝ)..U, (nUpper d v - Nle 2) * (1 / v ^ 2) =
      (∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2) - Nle 2 * (1 / 2 - 1 / U) := by
    have hcont2 : ContinuousOn (fun v : ℝ => nUpper d v / v ^ 2) (Set.Icc 2 U) :=
      (nUpper_continuousOn d hd1 (by norm_num)).div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))
    have hc_cont2 : ContinuousOn (fun v : ℝ => Nle 2 / v ^ 2) (Set.Icc 2 U) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun v hv => ne_of_gt (sq_pos_of_pos (by linarith [hv.1])))
    have hfun : ∀ v, (nUpper d v - Nle 2) * (1 / v ^ 2) = nUpper d v / v ^ 2 - Nle 2 / v ^ 2 := fun v => by ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc hU2) (hc_cont2.intervalIntegrable_of_Icc hU2)]
    have hconst : ∫ v in (2 : ℝ)..U, Nle 2 / v ^ 2 = Nle 2 * (1 / 2 - 1 / U) := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul, ← one_div]
      rw [← inv_sub_inv_eq_integral (by norm_num) hU2]; ring
    rw [hconst]
  have hI3_int : ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4) =
      3 * (∫ v in U..T, nUpper d v / v ^ 4) - Nle U * (1 / U ^ 3 - 1 / T ^ 3) := by
    have hcont4 : ContinuousOn (fun v : ℝ => nUpper d v / v ^ 4) (Set.Icc U T) :=
      (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 4)
        (fun v hv => ne_of_gt (pow_pos (by linarith [hv.1]) 4))
    have hc_cont4 : ContinuousOn (fun v : ℝ => Nle U * (3 / v ^ 4)) (Set.Icc U T) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4)
        (fun v hv => ne_of_gt (pow_pos (by linarith [hv.1]) 4)))
    have hfun : ∀ v, (nUpper d v - Nle U) * (3 / v ^ 4) = 3 * (nUpper d v / v ^ 4) - Nle U * (3 / v ^ 4) :=
      fun v => by ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub ((hcont4.intervalIntegrable_of_Icc hUT).const_mul 3)
        (hc_cont4.intervalIntegrable_of_Icc hUT),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← inv_cube_sub_inv_cube_eq_integral (by linarith) hUT]
  have hn_sq := integral_nUpper_div_sq d hd1 hU2
  have hn_quart := integral_nUpper_div_quart d (hq.trans hqd) hU hUT
  have hT2 : 2 ≤ T := hU2.trans hUT
  have hN2 : Nle 2 ≤ nUpper d 2 := hNle_ub le_rfl hT2
  have hNU : 0 ≤ Nle U := Finset.sum_nonneg fun _ _ => hm_nn _
  have hNT : Nle T ≤ nUpper d T := hNle_ub hT2 le_rfl
  have hU0 : U ≠ 0 := by linarith
  have hT0 : T ≠ 0 := by linarith
  have hcomb : ∑ ρ ∈ Z, w ρ ≤
      Cm * (1.5 * Nle 2 + ∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2) +
      Ct * (3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3) := by
    have hsplit_bnd : ∑ ρ ∈ Z, w ρ ≤
        Cm * (2 * Nle 2) +
        Cm * ((Nle U - Nle 2) / U + ∫ v in (2 : ℝ)..U, (nUpper d v - Nle 2) * (1 / v ^ 2)) +
        Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
          ∫ v in U..T, (nUpper d v - Nle U) * (3 / v ^ 4))) := by
      rw [hsum_split]
      exact add_le_add (add_le_add hZ1 hZ2) hZ3
    have hNu_drop : Cm * (Nle U / U) - Ct * (Nle U / U) ≤ 0 := by
      have : 0 ≤ Nle U / U := div_nonneg hNU (by linarith)
      nlinarith only [this, hCmCt]
    have hId : Cm * (2 * Nle 2) +
          Cm * ((Nle U - Nle 2) / U + ((∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2) - Nle 2 * (1 / 2 - 1 / U))) +
          Ct * (U ^ 2 * ((Nle T - Nle U) / T ^ 3 +
            (3 * (∫ v in U..T, nUpper d v / v ^ 4) - Nle U * (1 / U ^ 3 - 1 / T ^ 3)))) =
        Cm * (1.5 * Nle 2 + ∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2) +
          Ct * (3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3) +
          (Cm * (Nle U / U) - Ct * (Nle U / U)) := by
      field_simp [hU0, hT0]; ring
    rw [hI2_int, hI3_int] at hsplit_bnd
    linarith only [hsplit_bnd, hNu_drop, hId]
  have hN2_15 : 1.5 * Nle 2 ≤ 1.5 * nUpper d 2 := by linarith only [hN2]
  have hNT_div : U ^ 2 * Nle T / T ^ 3 ≤ U ^ 2 * nUpper d T / T ^ 3 := by gcongr
  have hp12 : 1.5 * Nle 2 + ∫ v in (2 : ℝ)..U, nUpper d v / v ^ 2 ≤ zeroSumPart12 d U := by
    dsimp [zeroSumPart12]; linarith only [hN2_15, hn_sq]
  have hp3 : 3 * U ^ 2 * (∫ v in U..T, nUpper d v / v ^ 4) + U ^ 2 * Nle T / T ^ 3 ≤
      zeroSumPart3 d U + U ^ 2 * nUpper d T / T ^ 3 := by
    dsimp [zeroSumPart3]; linarith only [hn_quart, hNT_div]
  exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hp12 hCm)
    (mul_le_mul_of_nonneg_left hp3 hCt))

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma dirichletOrder_eq_natOrder_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he; norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma criticalWeighted_eq_order_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) : criticalWeighted χ W z = dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
    · rw [criticalWeighted, if_pos ⟨hz.1, hz.2, hzero⟩, dirichletCriticalZeroTerm, if_pos hz,
        dirichletOrder_eq_natOrder_aux χ hz.2, Int.cast_natCast]
    · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
        intro he; have h := hz.2; norm_num [he] at h))
      have horder := (ha.analyticOrderAt_eq_zero).2 hzero
      simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, dirichletOrder_eq_natOrder_aux χ hz.2,
        analyticOrderNatAt, horder]
  · rw [criticalWeighted, if_neg (fun h => hz ⟨h.1, h.2.1⟩), dirichletCriticalZeroTerm, if_neg hz]

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
private lemma norm_trivial_goldbachWindow_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖∑' n, laplaceTransform (goldbachWindow x δ) (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log x + δ - 1 / 8) := by
  have he := goldbachWindow_endpoints hx hδ hd
  have ha : (1 / 8 : ℝ) ≤ Real.log x + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  refine norm_laplace_tsum_of_negative_real_parts ha
    (continuous_iff_continuousAt.mpr fun t =>
      (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt)
    (difference_tsupport hδ (by norm_num) he.1 he.2)
    (norm_difference_le_one hδ (by norm_num)) (dirichletTrivialZero χ) ?_
  intro n
  classical
  rw [dirichletTrivialZero, if_neg (by omega : q ≠ 1)]
  split_ifs <;> simp [Complex.mul_re] <;> linarith

open GoldbachR581 GoldbachR581.Triangular in
private lemma laplace_goldbachWindow_aux {x δ : ℝ} {z : ℂ}
    (hx : 2 ≤ x) (hδ : 0 < δ) (hz : z ≠ 0) :
    laplaceTransform (goldbachWindow x δ) z = upperReference x δ z - lowerReference z := by
  change laplace (difference (Real.log x) δ (3 / 8) (1 / 4)) z = _
  rw [laplace_difference hδ (by norm_num) hz, sub_div, upperReference, lowerReference,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0)),
    ← Complex.ofReal_log (by linarith : 0 ≤ x)]

lemma tail_nUpper_small {d : ℕ} (hd1 : 1 ≤ d) {T : ℝ} (hT : 10 ^ 6 * ((d : ℝ) + 10) ≤ T) :
    (3 / 2 : ℝ) * (8 ^ 2 * nUpper d T / T ^ 3) ≤ 0.01 := by
  have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hTpos : 0 < T := by linarith
  have hT1e7 : (10 ^ 7 : ℝ) ≤ T := by nlinarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdT_le : (d : ℝ) * T ≤ T ^ 2 := by
    have hd_le : (d : ℝ) ≤ T := by linarith
    nlinarith
  have hlogT : Real.log T ≤ T / 200 + 5 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / 200 by positivity)
    rw [Real.log_div hTpos.ne' (by norm_num)] at h
    have hl200 : Real.log 200 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hexp6 : (200 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
      have hpow : (2.7 : ℝ) ^ 6 ≤ Real.exp 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        gcongr
        linarith [Real.exp_one_gt_d9]
      linarith
    linarith
  have hlog_dT : Real.log ((d : ℝ) * T) ≤ T / 50 := by
    have h1 : Real.log ((d : ℝ) * T) ≤ 2 * Real.log T := by
      calc Real.log ((d : ℝ) * T) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) hdT_le
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    linarith
  have hn_ub : nUpper d T ≤ T ^ 2 := by
    unfold nUpper
    have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have hlog1 : Real.log ((d : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ T / 50 :=
      (Real.log_le_log (by positivity) (div_le_self (by positivity) h2pie)).trans hlog_dT
    have hdiv_pi : (T / Real.pi) * Real.log ((d : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ T ^ 2 / 150 := by
      rw [div_mul_eq_mul_div]
      have hmul : T * Real.log ((d : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ T * (T / 50) :=
        mul_le_mul_of_nonneg_left hlog1 hTpos.le
      have hdiv3 : T * Real.log ((d : ℝ) * T / (2 * Real.pi * Real.exp 1)) / Real.pi ≤
          (T * (T / 50)) / Real.pi := div_le_div_of_nonneg_right hmul Real.pi_pos.le
      have hpi3 : (T * (T / 50)) / Real.pi ≤ (T * (T / 50)) / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi_gt.le
      linarith
    nlinarith
  calc (3 / 2 : ℝ) * (8 ^ 2 * nUpper d T / T ^ 3)
      ≤ (3 / 2 : ℝ) * (8 ^ 2 * T ^ 2 / T ^ 3) := by gcongr
    _ = 96 / T := by field_simp [hTpos.ne']; ring
    _ ≤ 96 / 10 ^ 7 := by gcongr
    _ ≤ 0.01 := by norm_num

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
lemma tsum_lowerReference_sharp (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hqd : q ≤ d)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    let F : ℂ → ℝ := fun z => ‖criticalWeighted χ lowerReference z‖
    Summable F ∧ (∑' z : ℂ, F z) ≤ (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 := by
  classical
  intro F
  have hF0 : ∀ z, 0 ≤ F z := fun _ => norm_nonneg _
  have hsum (S : Finset ℂ) : (∑ z ∈ S, F z) ≤ (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 := by
    let Ufin := S.filter (fun z => F z ≠ 0)
    have hUfin : ∀ z ∈ Ufin, z.re = 1 / 2 ∧ 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      intro z hz
      have hne0 := (Finset.mem_filter.mp hz).2
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
        by_contra h
        exact hne0 (by simp [F, criticalWeighted, h])
      exact ⟨re_eq_half_of_grh hGRH hχ hRoot.1 hRoot.2.1 hRoot.2.2, hRoot⟩
    let Msup : ℕ := Ufin.sup (fun z => ⌈|z.im|⌉₊)
    let T : ℝ := max (8 + (Msup : ℝ)) (10 ^ 6 * ((d : ℝ) + 10))
    have hT8 : 8 ≤ T := le_max_left _ _ |>.trans' (by linarith [show (0 : ℝ) ≤ (Msup : ℝ) by positivity])
    have hTbig : 10 ^ 6 * ((d : ℝ) + 10) ≤ T := le_max_right _ _
    obtain ⟨ZT, hZT⟩ := exists_nontrivial_character_zero_finset χ T
    have hsub : Ufin ⊆ ZT := by
      intro z hz
      obtain ⟨_, h0, h1, hzero⟩ := hUfin z hz
      have hle : |z.im| ≤ (Msup : ℝ) := by
        have h1' : |z.im| ≤ (⌈|z.im|⌉₊ : ℝ) := Nat.le_ceil _
        have h2' : ⌈|z.im|⌉₊ ≤ Msup := Finset.le_sup (f := fun z : ℂ => ⌈|z.im|⌉₊) hz
        have h3' : (⌈|z.im|⌉₊ : ℝ) ≤ (Msup : ℝ) := by exact_mod_cast h2'
        linarith
      exact (hZT z).mpr ⟨h0, h1, hle.trans (by linarith [le_max_left (8 + (Msup : ℝ)) (10 ^ 6 * ((d : ℝ) + 10))]), hzero⟩
    have hF_ZT : ∀ ρ ∈ ZT, ρ.re = 1 / 2 := fun ρ hρ => by
      obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
      exact re_eq_half_of_grh hGRH hχ h0 h1 hzero
    have hZT_bnd := zero_sum_weight_bound hq hqd χ hχ (U := 8) (T := T) (Cm := 3 / 2) (Ct := 3 / 2)
      (by norm_num) hT8 (by norm_num) le_rfl ZT hZT F
      (fun ρ hρ _ => by
        obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
        have hre := hF_ZT ρ hρ
        have hl := norm_lowerReference_le_two hre
        calc F ρ = (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖lowerReference ρ‖ := by
              simp [F, criticalWeighted, h0, h1, hzero]
          _ ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 2) * 2) :=
              mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = (3 / 2) * (2 * (analyticOrderNatAt χ.LFunction ρ : ℝ)) := by ring)
      (fun ρ hρ _ _ => by
        obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
        have hre := hF_ZT ρ hρ
        have hl := norm_lowerReference_le_inv hre (by linarith) le_rfl
        calc F ρ = (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖lowerReference ρ‖ := by
              simp [F, criticalWeighted, h0, h1, hzero]
          _ ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 2) / |ρ.im|) :=
              mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = (3 / 2) * ((analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im|) := by ring)
      (fun ρ hρ h8 _ => by
        obtain ⟨h0, h1, _, hzero⟩ := (hZT ρ).mp hρ
        have hre := hF_ZT ρ hρ
        have hl := norm_lowerReference_le_cube hre (by linarith) le_rfl
        calc F ρ = (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖lowerReference ρ‖ := by
              simp [F, criticalWeighted, h0, h1, hzero]
          _ ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 2) * 64 / |ρ.im| ^ 3) :=
              mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
          _ = (3 / 2) * (8 ^ 2 * (analyticOrderNatAt χ.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring)
    have htail_small := tail_nUpper_small (by omega : 1 ≤ d) hTbig
    have hS_U : ∑ z ∈ S, F z = ∑ z ∈ Ufin, F z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzu
      by_contra hnez
      exact hzu (Finset.mem_filter.mpr ⟨hz, hnez⟩)
    calc ∑ z ∈ S, F z = ∑ z ∈ Ufin, F z := hS_U
      _ ≤ ∑ z ∈ ZT, F z := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF0 _)
      _ ≤ (3 / 2 : ℝ) * zeroSumPart12 d 8 + (3 / 2 : ℝ) * (zeroSumPart3 d 8 + 8 ^ 2 * nUpper d T / T ^ 3) := hZT_bnd
      _ = (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + (3 / 2 : ℝ) * (8 ^ 2 * nUpper d T / T ^ 3) := by ring
      _ ≤ (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 := by linarith
  exact ⟨summable_of_sum_le hF0 hsum, Real.tsum_le_of_sum_le hF0 hsum⟩

open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount in
lemma smoothed_explicit_sharp (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hqd : q ≤ d)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {x δ T : ℝ}
    (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.LFunction z = 0) ∧
      ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) +
        ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) +
          ((3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 + 5 * (Real.log x + δ - 1 / 8)) := by
  classical
  obtain ⟨hLower, hLower_le⟩ := tsum_lowerReference_sharp hGRH hq hqd χ hχ
  dsimp only at hLower hLower_le
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ T
  refine ⟨Z, hZ, ?_⟩
  let H := goldbachWindow x δ
  let F := upperReference x δ
  let L := criticalWeighted χ lowerReference
  let U (z : ℂ) := if T < |z.im| then criticalWeighted χ F z else 0
  let V (z : ℂ) := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * F z else 0
  let A := 4 * Real.sqrt x * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU (z : ℂ) (hz : ‖U z‖ ≠ 0) : z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    have hTz : T < |z.im| := by by_contra h; exact hz (by simp [U, h])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h; exact hz (by simp [U, hTz, criticalWeighted, h])
    have hRe := re_eq_half_of_grh hGRH hχ hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hF : ‖F z‖ ≤ A / |z.im| ^ 3 := by
      have h := norm_upperReference_le_cube (by linarith : 0 < x) hδ hRe hi
      simpa only [F, A, upperReference, div_div] using h
    dsimp only [U]
    rw [if_pos hTz, criticalWeighted, if_pos hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbound⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖U z‖)
    (fun _ => norm_nonneg _) hU
  have hVzero (z : ℂ) (hz : z ∉ Z) : V z = 0 := if_neg hz
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) hVzero
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * F z := by
    rw [tsum_eq_sum hVzero]
    exact Finset.sum_congr rfl fun z hz => if_pos hz
  have hsplit (z : ℂ) : dirichletCriticalZeroTerm χ (laplaceTransform H) z = V z + U z - L z := by
    rw [← criticalWeighted_eq_order_aux]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hz₀ : z ≠ 0 := fun he => by simpa [he] using hRoot.1
      have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      have hL : L z = ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * lowerReference z := by
        simp only [L, criticalWeighted, if_pos hRoot]
      rw [criticalWeighted, if_pos hRoot, show H = goldbachWindow x δ from rfl,
        laplace_goldbachWindow_aux hx hδ hz₀, hL]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [if_pos (hZz.mpr ht), if_neg (not_lt.mpr ht), add_zero]; dsimp [F]; ring
      · rw [if_neg (fun h => (not_le.mpr ht) (hZz.mp h)), if_pos ht, criticalWeighted, if_pos hRoot, zero_add]
        dsimp [F]; ring
    · have hZz : z ∉ Z := fun hm => by have h := (hZ z).mp hm; exact hRoot ⟨h.1, h.2.1, h.2.2.2⟩
      simp [criticalWeighted, hRoot, U, V, L, hZz]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) =
      (∑' z, V z) + (∑' z, U z) - (∑' z, L z) := by
    simp_rw [hsplit]
    rw [Summable.tsum_sub (hVsum.add hUsum.of_norm) hLower.of_norm,
      Summable.tsum_add hVsum hUsum.of_norm]
  have he := goldbachWindow_endpoints hx hδ hd
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log x) (c₀ := 3 / 8) (d₀ := 1 / 4) hδ (by norm_num) t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log x + δ) :=
    difference_tsupport hδ (by norm_num) he.1 he.2
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log x + δ) :=
    laplace_difference_cubic_decay hδ (by norm_num) he.1 he.2
  have hab : (1 / 8 : ℝ) ≤ Real.log x + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)
  rw [if_neg (by omega : q ≠ 1), zero_sub, hcrit, hVeq] at hmain
  have hprime := goldbachWindow_mangoldt_sum χ hx hδ
  change mangoldtSum χ H = _ at hprime
  have hprimary : (∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * (x : ℂ) ^ z * mellinKernel δ z / z) =
      ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * F z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [F, upperReference, mellinKernel, GoldbachR581.Triangular.mellin]
    rw [← mul_div_assoc, mul_assoc]
  simp_rw [smoothPhi_eq_window]
  rw [← hprime, hprimary, hmain]
  have htriv := norm_trivial_goldbachWindow_aux χ hq hx hδ hd
  have hfinalTail : A * (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) =
      32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) := by
    dsimp [A]; field_simp [hδ.ne', (show T ≠ 0 by linarith)] <;> ring
  rw [show -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) -
      ((∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * F z) + (∑' z, U z) - (∑' z, L z)) +
      (∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * F z) =
      -(∑' z, U z) + ((∑' z, L z) - ∑' n, laplaceTransform H (dirichletTrivialZero χ n)) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_neg, ← hfinalTail]
  refine add_le_add ((norm_tsum_le_tsum_norm hUsum).trans hUbound) ?_
  have hbudget : ‖∑' z : ℂ, L z‖ + ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 + 5 * (Real.log x + δ - 1 / 8) := by
    have h1 := (norm_tsum_le_tsum_norm hLower).trans hLower_le
    linarith
  exact (norm_sub_le _ _).trans hbudget

end Part2Analytic

section LogAndPhiEngine

def logLo (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
  let k := Nat.log2 n
  let p := 2 ^ k
  let A := n - p
  let B := n + p
  let S := 1000000
  k * 693147 + (2 * S * A) / B + (2 * S * A ^ 3) / (3 * B ^ 3) +
    (2 * S * A ^ 5) / (5 * B ^ 5) + (2 * S * A ^ 7) / (7 * B ^ 7)

def logHi (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
  let k := Nat.log2 n
  let p := 2 ^ k
  let A := n - p
  let B := n + p
  let S := 1000000
  k * 693148 + (2 * S * A + B - 1) / B + (2 * S * A ^ 3 + 3 * B ^ 3 - 1) / (3 * B ^ 3) +
    (2 * S * A ^ 5 + 5 * B ^ 5 - 1) / (5 * B ^ 5) +
    (2 * S * A ^ 7 + 7 * B ^ 7 - 1) / (7 * B ^ 7) +
    (S * A ^ 9 + 4 * B ^ 9 - 1) / (4 * B ^ 9)

lemma logLo_le_log_le_logHi {n : ℕ} (hn : 1 ≤ n) :
    (logLo n : ℝ) / 1000000 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (logHi n : ℝ) / 1000000 := by
  by_cases hn1 : n ≤ 1
  · have h : n = 1 := by omega
    subst h; simp [logLo, logHi]
  · push Not at hn1
    have hn0 : n ≠ 0 := by omega
    let k := Nat.log2 n
    let p := 2 ^ k
    have hp_le : p ≤ n := Nat.log2_self_le hn0
    have hn_lt : n < 2 * p := by
      have h := (Nat.log2_lt hn0).mp (Nat.lt_succ_self k)
      dsimp [p]; omega
    let A := n - p
    let B := n + p
    have hB_pos : 0 < B := by dsimp [B, p]; positivity
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by positivity : 0 < p)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    let t : ℝ := (A : ℝ) / (B : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht13 : t ≤ 1 / 3 := by
      dsimp [t]
      rw [div_le_div_iff₀ hBR (by norm_num)]
      have hA : (A : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hp_le
      have hB : (B : ℝ) = (n : ℝ) + (p : ℝ) := Nat.cast_add n p
      have hltR : (n : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hn_lt
      linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith
    have hdiv_eq : (1 + t) / (1 - t) = (n : ℝ) / (p : ℝ) := by
      have hA : (A : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hp_le
      have hB : (B : ℝ) = (n : ℝ) + (p : ℝ) := Nat.cast_add n p
      dsimp [t]; rw [hA, hB]
      field_simp [hBR.ne', hpR.ne']
      ring
    have hlog_eq : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
      rw [hdiv_eq, Real.log_div hnR.ne' hpR.ne']
      have hlogp : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
        dsimp [p]; rw [Nat.cast_pow, Real.log_pow]; norm_num
      linarith
    let f : ℝ → ℝ := fun u =>
      Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)
    have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 3)) := by
      have hnum : ContinuousOn (fun u : ℝ => 1 + u) (Set.Icc 0 (1 / 3)) :=
        continuousOn_const.add continuousOn_id
      have hden : ContinuousOn (fun u : ℝ => 1 - u) (Set.Icc 0 (1 / 3)) :=
        continuousOn_const.sub continuousOn_id
      have hquo : ContinuousOn (fun u : ℝ => (1 + u) / (1 - u)) (Set.Icc 0 (1 / 3)) :=
        hnum.div hden (fun u hu => by change 1 - u ≠ 0; linarith [hu.2])
      have hlogc : ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (Set.Icc 0 (1 / 3)) :=
        hquo.log (fun u hu => div_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))
      have hpolyc : ContinuousOn (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
          (Set.Icc 0 (1 / 3)) :=
        continuousOn_const.mul
          (((continuousOn_id.add ((continuousOn_id.pow 3).div_const 3)).add
            ((continuousOn_id.pow 5).div_const 5)).add ((continuousOn_id.pow 7).div_const 7))
      exact hlogc.sub hpolyc
    have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt f (2 * u ^ 8 / (1 - u ^ 2)) u := by
      intro u hu
      have hu1p : 1 + u ≠ 0 := by linarith [hu.1]
      have hu1m : 1 - u ≠ 0 := by linarith [hu.2]
      have hdiv : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - u) ^ 2) u := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
        have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := (hasDerivAt_id u).const_sub 1
        exact (h1.div h2 hu1m).congr_deriv (by ring)
      have hlog : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)))
          ((2 / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
        HasDerivAt.log hdiv (div_ne_zero hu1p hu1m)
      have hpoly : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7))
          (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6)) u := by
        have d1 := hasDerivAt_id u
        have d3 := ((hasDerivAt_id u).pow 3).div_const (3 : ℝ)
        have d5 := ((hasDerivAt_id u).pow 5).div_const (5 : ℝ)
        have d7 := ((hasDerivAt_id u).pow 7).div_const (7 : ℝ)
        exact ((((d1.add d3).add d5).add d7).const_mul 2).congr_deriv (by simp)
      refine (hlog.sub hpoly).congr_deriv ?_
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      field_simp [hu1p, hu1m, h1mu2]
      ring
    have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hf_cont ?_ ?_
      · intro u hu
        exact (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hf_deriv u hu').deriv]
        have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hft_ge0 : 0 ≤ f t := hf0.symm.trans_le (hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht13⟩ ht0)
    let g : ℝ → ℝ := fun u => u ^ 9 / 4 - f u
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt g (u ^ 8 * (1 - 9 * u ^ 2) / (4 * (1 - u ^ 2))) u := by
      intro u hu
      have h9 : HasDerivAt (fun u : ℝ => u ^ 9 / 4) ((9 / 4 : ℝ) * u ^ 8) u :=
        (((hasDerivAt_id u).pow 9).div_const 4).congr_deriv (by simp; ring)
      refine (h9.sub (hf_deriv u hu)).congr_deriv ?_
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      field_simp [h1mu2]; ring
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
        (((continuousOn_id.pow 9).div_const 4).sub hf_cont) ?_ ?_
      · intro u hu
        exact (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have h9u2 : 0 ≤ 1 - 9 * u ^ 2 := by nlinarith [hu'.1, hu'.2]
        positivity
    have hg0 : g 0 = 0 := by simp [g, f]
    have hgt_ge0 : 0 ≤ g t := hg0.symm.trans_le (hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht13⟩ ht0)
    have hft_le : f t ≤ t ^ 9 / 4 := by dsimp [g] at hgt_ge0; linarith
    have hdiv_lo : ∀ m c : ℕ, 0 < c → ((m / c : ℕ) : ℝ) / 1000000 ≤ ((m : ℝ) / (c : ℝ)) / 1000000 := by
      intro m c hc
      gcongr
      rw [le_div_iff₀ (by exact_mod_cast hc)]
      exact_mod_cast Nat.div_mul_le_self m c
    have hdiv_hi : ∀ m c : ℕ, 0 < c → ((m : ℝ) / (c : ℝ)) / 1000000 ≤ (((m + c - 1) / c : ℕ) : ℝ) / 1000000 := by
      intro m c hc
      gcongr
      rw [div_le_iff₀ (by exact_mod_cast hc)]
      exact_mod_cast (by
        have h1 : m + c - 1 < (m + c - 1) / c * c + c := Nat.lt_div_mul_add hc
        omega : m ≤ (m + c - 1) / c * c)
    have hl2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
    have hk_lo : (k : ℝ) * 693147 / 1000000 ≤ (k : ℝ) * Real.log 2 := by
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    have hk_hi : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 693148 / 1000000 := by
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    constructor
    · change ((if n ≤ 1 then 0 else
        k * 693147 + (2 * 1000000 * A) / B + (2 * 1000000 * A ^ 3) / (3 * B ^ 3) +
          (2 * 1000000 * A ^ 5) / (5 * B ^ 5) + (2 * 1000000 * A ^ 7) / (7 * B ^ 7) : ℕ) : ℝ) / 1000000 ≤ Real.log (n : ℝ)
      rw [if_neg (by omega : ¬ n ≤ 1)]
      push_cast
      have ht1 : (((2 * 1000000 * A / B : ℕ) : ℝ)) / 1000000 ≤ 2 * t :=
        (hdiv_lo (2 * 1000000 * A) B hB_pos).trans_eq (by dsimp [t]; push_cast; ring)
      have ht3 : (((2 * 1000000 * A ^ 3 / (3 * B ^ 3) : ℕ) : ℝ)) / 1000000 ≤ 2 * (t ^ 3 / 3) :=
        (hdiv_lo (2 * 1000000 * A ^ 3) (3 * B ^ 3) (by positivity)).trans_eq
          (by dsimp [t]; push_cast; rw [div_pow]; ring)
      have ht5 : (((2 * 1000000 * A ^ 5 / (5 * B ^ 5) : ℕ) : ℝ)) / 1000000 ≤ 2 * (t ^ 5 / 5) :=
        (hdiv_lo (2 * 1000000 * A ^ 5) (5 * B ^ 5) (by positivity)).trans_eq
          (by dsimp [t]; push_cast; rw [div_pow]; ring)
      have ht7 : (((2 * 1000000 * A ^ 7 / (7 * B ^ 7) : ℕ) : ℝ)) / 1000000 ≤ 2 * (t ^ 7 / 7) :=
        (hdiv_lo (2 * 1000000 * A ^ 7) (7 * B ^ 7) (by positivity)).trans_eq
          (by dsimp [t]; push_cast; rw [div_pow]; ring)
      have hsum_lo : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) := by
        dsimp [f] at hft_ge0; linarith
      rw [hlog_eq]
      linarith only [hk_lo, ht1, ht3, ht5, ht7, hsum_lo]
    · change Real.log (n : ℝ) ≤ ((if n ≤ 1 then 0 else
        k * 693148 + (2 * 1000000 * A + B - 1) / B + (2 * 1000000 * A ^ 3 + 3 * B ^ 3 - 1) / (3 * B ^ 3) +
          (2 * 1000000 * A ^ 5 + 5 * B ^ 5 - 1) / (5 * B ^ 5) +
          (2 * 1000000 * A ^ 7 + 7 * B ^ 7 - 1) / (7 * B ^ 7) +
          (1000000 * A ^ 9 + 4 * B ^ 9 - 1) / (4 * B ^ 9) : ℕ) : ℝ) / 1000000
      rw [if_neg (by omega : ¬ n ≤ 1)]
      push_cast
      have ht1 : 2 * t ≤ (((2 * 1000000 * A + B - 1) / B : ℕ) : ℝ) / 1000000 := by
        have h := hdiv_hi (2 * 1000000 * A) B hB_pos
        have heq : 2 * t = ((2 * 1000000 * A : ℕ) : ℝ) / (B : ℝ) / 1000000 := by
          dsimp [t]; push_cast; ring
        rw [heq]; exact h
      have ht3 : 2 * (t ^ 3 / 3) ≤ (((2 * 1000000 * A ^ 3 + 3 * B ^ 3 - 1) / (3 * B ^ 3) : ℕ) : ℝ) / 1000000 := by
        have h := hdiv_hi (2 * 1000000 * A ^ 3) (3 * B ^ 3) (by positivity)
        have heq : 2 * (t ^ 3 / 3) = ((2 * 1000000 * A ^ 3 : ℕ) : ℝ) / ((3 * B ^ 3 : ℕ) : ℝ) / 1000000 := by
          dsimp [t]; push_cast; rw [div_pow]; ring
        rw [heq]; exact h
      have ht5 : 2 * (t ^ 5 / 5) ≤ (((2 * 1000000 * A ^ 5 + 5 * B ^ 5 - 1) / (5 * B ^ 5) : ℕ) : ℝ) / 1000000 := by
        have h := hdiv_hi (2 * 1000000 * A ^ 5) (5 * B ^ 5) (by positivity)
        have heq : 2 * (t ^ 5 / 5) = ((2 * 1000000 * A ^ 5 : ℕ) : ℝ) / ((5 * B ^ 5 : ℕ) : ℝ) / 1000000 := by
          dsimp [t]; push_cast; rw [div_pow]; ring
        rw [heq]; exact h
      have ht7 : 2 * (t ^ 7 / 7) ≤ (((2 * 1000000 * A ^ 7 + 7 * B ^ 7 - 1) / (7 * B ^ 7) : ℕ) : ℝ) / 1000000 := by
        have h := hdiv_hi (2 * 1000000 * A ^ 7) (7 * B ^ 7) (by positivity)
        have heq : 2 * (t ^ 7 / 7) = ((2 * 1000000 * A ^ 7 : ℕ) : ℝ) / ((7 * B ^ 7 : ℕ) : ℝ) / 1000000 := by
          dsimp [t]; push_cast; rw [div_pow]; ring
        rw [heq]; exact h
      have ht9 : t ^ 9 / 4 ≤ (((1000000 * A ^ 9 + 4 * B ^ 9 - 1) / (4 * B ^ 9) : ℕ) : ℝ) / 1000000 := by
        have h := hdiv_hi (1000000 * A ^ 9) (4 * B ^ 9) (by positivity)
        have heq : t ^ 9 / 4 = ((1000000 * A ^ 9 : ℕ) : ℝ) / ((4 * B ^ 9 : ℕ) : ℝ) / 1000000 := by
          dsimp [t]; push_cast; rw [div_pow]; ring
        rw [heq]; exact h
      have hsum_hi : Real.log ((1 + t) / (1 - t)) ≤
          2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + t ^ 9 / 4 := by
        dsimp [f] at hft_le; linarith
      rw [hlog_eq]
      linarith only [hk_hi, ht1, ht3, ht5, ht7, ht9, hsum_hi]

def isqrtHi (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1

lemma isqrt_le_sqrt (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  exact_mod_cast hsq

lemma sqrt_le_isqrtHi (n : ℕ) : Real.sqrt (n : ℝ) ≤ (isqrtHi n : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  unfold isqrtHi
  dsimp only
  split_ifs with h
  · have hsq : n ≤ Nat.sqrt n ^ 2 := by rw [sq, h]
    exact_mod_cast hsq
  · have hlt := Nat.lt_succ_sqrt n
    have hsq : n ≤ (Nat.sqrt n + 1) ^ 2 := by nlinarith
    exact_mod_cast hsq

def allRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _, _ => false
  | fuel + 1, lo, len, p =>
    if len == 0 then true
    else if len == 1 then p lo
    else
      let h := len / 2
      allRange fuel lo h p && allRange fuel (lo + h) (len - h) p

lemma allRange_spec : ∀ fuel lo len p,
    allRange fuel lo len p = true → ∀ d, lo ≤ d → d < lo + len → p d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len p h
    simp [allRange] at h
  | succ f ih =>
    intro lo len p h d hlo hhi
    simp only [allRange] at h
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := beq_iff_eq.mpr h1
        simp only [h1b, ↓reduceIte] at h
        have hd : d = lo := by omega
        subst hd; exact h
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        set half := len / 2
        by_cases hleft : d < lo + half
        · exact ih lo half p h.1 d hlo hleft
        · exact ih (lo + half) (len - half) p h.2 d (by omega) (by omega)

def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if p ≤ 1 ∨ n % p ≠ 0 then n else divOut p f (n / p)

lemma divOut_spec {p f m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hf : m < p ^ f) :
    1 ≤ divOut p f m ∧ ¬ p ∣ divOut p f m ∧ ∃ k : ℕ, m = p ^ k * divOut p f m := by
  induction f generalizing m with
  | zero =>
    simp at hf
    omega
  | succ f ih =>
    dsimp [divOut]
    by_cases hdiv : m % p = 0
    · have hcond : ¬ (p ≤ 1 ∨ m % p ≠ 0) := by omega
      rw [if_neg hcond]
      have hpm : p ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hdiv)
      have hm1 : 1 ≤ m / p := Nat.div_pos hpm (by omega)
      have hmf : m / p < p ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hf
      obtain ⟨h1, hndvd, k, hk⟩ := ih hm1 hmf
      refine ⟨h1, hndvd, k + 1, ?_⟩
      have hm_eq : m = p * (m / p) := by
        have := Nat.div_add_mod m p
        omega
      calc m = p * (m / p) := hm_eq
        _ = p * (p ^ k * divOut p f (m / p)) := congrArg (p * ·) hk
        _ = p ^ (k + 1) * divOut p f (m / p) := by rw [pow_succ']; ring
    · have hcond : p ≤ 1 ∨ m % p ≠ 0 := Or.inr hdiv
      rw [if_pos hcond]
      exact ⟨hm, fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd), 0, by simp⟩

def phiStep : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, res => if 1 < n then res - res / n else res
  | f + 1, p, n, res =>
    if n < p * p then (if 1 < n then res - res / n else res)
    else if n % p = 0 then phiStep f (p + 1) (divOut p 12 (n / p)) (res - res / p)
    else phiStep f (p + 1) n res

lemma phiStep_inv (d : ℕ) : ∀ fuel p n res : ℕ,
    2 ≤ p → 1 ≤ n → n < 2400 → n < (p + fuel) ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) →
    n ∣ res → res * n.totient = d.totient * n →
    phiStep fuel p n res = d.totient := by
  intro fuel
  induction fuel with
  | zero =>
    intro p n res hp hn1 hn2400 hlt hmin hdvd htot
    dsimp [phiStep]
    simp only [add_zero] at hlt
    have hn_sq : n < p * p := by nlinarith
    by_cases h1n : 1 < n
    · rw [if_pos h1n]
      have hprime : Nat.Prime n := by
        by_contra hnp
        have hmin_le : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hp_le : p ≤ n.minFac := hmin n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
        nlinarith
      rw [Nat.totient_prime hprime] at htot
      obtain ⟨Q, hres⟩ := hdvd
      rw [hres]
      have hn0 : n ≠ 0 := by omega
      have hsub : n * Q - n * Q / n = (n - 1) * Q := by
        rw [Nat.mul_div_cancel_left Q (by omega)]
        calc n * Q - Q = (n - 1 + 1) * Q - Q := by rw [Nat.sub_add_cancel (by omega)]
          _ = (n - 1) * Q + Q - Q := by ring
          _ = (n - 1) * Q := Nat.add_sub_cancel _ _
      rw [hsub]
      apply Nat.mul_right_cancel (by omega : 0 < n)
      calc (n - 1) * Q * n = (n * Q) * (n - 1) := by ring
        _ = res * (n - 1) := by rw [← hres]
        _ = d.totient * n := htot
    · rw [if_neg h1n]
      have hn_eq : n = 1 := by omega
      subst hn_eq
      simpa using htot
  | succ f ih =>
    intro p n res hp hn1 hn2400 hlt hmin hdvd htot
    dsimp [phiStep]
    by_cases hsq : n < p * p
    · rw [if_pos hsq]
      by_cases h1n : 1 < n
      · rw [if_pos h1n]
        have hprime : Nat.Prime n := by
          by_contra hnp
          have hmin_le : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          have hp_le : p ≤ n.minFac := hmin n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
          nlinarith
        rw [Nat.totient_prime hprime] at htot
        obtain ⟨Q, hres⟩ := hdvd
        rw [hres]
        have hsub : n * Q - n * Q / n = (n - 1) * Q := by
          rw [Nat.mul_div_cancel_left Q (by omega)]
          calc n * Q - Q = (n - 1 + 1) * Q - Q := by rw [Nat.sub_add_cancel (by omega)]
            _ = (n - 1) * Q + Q - Q := by ring
            _ = (n - 1) * Q := Nat.add_sub_cancel _ _
        rw [hsub]
        apply Nat.mul_right_cancel (by omega : 0 < n)
        calc (n - 1) * Q * n = (n * Q) * (n - 1) := by ring
          _ = res * (n - 1) := by rw [← hres]
          _ = d.totient * n := htot
      · rw [if_neg h1n]
        have hn_eq : n = 1 := by omega
        subst hn_eq
        simpa using htot
    · rw [if_neg hsq]
      have hnp2 : p * p ≤ n := Nat.le_of_not_lt hsq
      have hn_gt1 : 1 < n := by nlinarith
      by_cases hdiv : n % p = 0
      · rw [if_pos hdiv]
        have hp_dvd_n : p ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        have hp_prime : p.Prime := by
          have hm_prime := Nat.minFac_prime (by omega : n ≠ 1)
          have hm_ge : p ≤ n.minFac := hmin n.minFac hm_prime (Nat.minFac_dvd n)
          have hm_le : n.minFac ≤ p := Nat.minFac_le_of_dvd hp hp_dvd_n
          have heq : p = n.minFac := by omega
          rw [heq]; exact hm_prime
        have hp_le_n : p ≤ n := Nat.le_of_dvd hn1 hp_dvd_n
        have hndiv_pos : 1 ≤ n / p := Nat.div_pos hp_le_n (by omega)
        have hp12 : n / p < p ^ 12 := by
          have h1 : n / p < 2400 := (Nat.div_le_self n p).trans_lt hn2400
          have h2 : (2400 : ℕ) < 2 ^ 12 := by norm_num
          have h3 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp 12
          omega
        set m := divOut p 12 (n / p)
        obtain ⟨hm1, hm_not_p, k0, hk0⟩ := divOut_spec hp hndiv_pos hp12
        have hn_fac : n = p ^ (k0 + 1) * m := by
          have h1 : n = p * (n / p) := by have := Nat.div_add_mod n p; omega
          rw [h1, hk0, pow_succ']
          ring
        have hm_lt_n : m < n := by
          rw [hn_fac]
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ (k0 + 1) * m := by
                apply Nat.mul_lt_mul_of_pos_right _ hm1
                calc 1 < p := by omega
                  _ ≤ p ^ (k0 + 1) := Nat.le_self_pow (Nat.succ_ne_zero k0) p
        have hm2400 : m < 2400 := hm_lt_n.trans hn2400
        have hm_hlt : m < (p + 1 + f) ^ 2 := by
          have : p + 1 + f = p + (f + 1) := by ring
          rw [this]; exact hm_lt_n.trans hlt
        have hm_min : ∀ q, q.Prime → q ∣ m → p + 1 ≤ q := by
          intro q hqp hqm
          have hqn : q ∣ n := hqm.trans (by rw [hn_fac]; exact dvd_mul_left m (p ^ (k0 + 1)))
          have hqge : p ≤ q := hmin q hqp hqn
          have hqne : q ≠ p := by
            intro heq; subst heq; exact hm_not_p hqm
          omega
        obtain ⟨Q, hres⟩ := hdvd
        have hres_div : res - res / p = (p - 1) * p ^ k0 * m * Q := by
          have hres_fac : res = p * (p ^ k0 * m * Q) := by
            rw [hres, hn_fac, pow_succ']; ring
          have hdiv_p : res / p = p ^ k0 * m * Q := by
            rw [hres_fac, Nat.mul_div_cancel_left _ (by omega)]
          rw [hdiv_p, hres_fac]
          calc p * (p ^ k0 * m * Q) - p ^ k0 * m * Q
              = ((p - 1) + 1) * (p ^ k0 * m * Q) - p ^ k0 * m * Q := by rw [Nat.sub_add_cancel (by omega)]
            _ = (p - 1) * (p ^ k0 * m * Q) + p ^ k0 * m * Q - p ^ k0 * m * Q := by ring
            _ = (p - 1) * (p ^ k0 * m * Q) := Nat.add_sub_cancel _ _
            _ = (p - 1) * p ^ k0 * m * Q := by ring
        have hm_dvd_res : m ∣ res - res / p := by
          rw [hres_div]
          exact ⟨(p - 1) * p ^ k0 * Q, by ring⟩
        have htot' : (res - res / p) * m.totient = d.totient * m := by
          have hcop_pm : Nat.Coprime (p ^ (k0 + 1)) m :=
            (hp_prime.coprime_iff_not_dvd.mpr hm_not_p).pow_left (k0 + 1)
          have htot_n : n.totient = p ^ k0 * (p - 1) * m.totient := by
            rw [hn_fac, Nat.totient_mul hcop_pm, Nat.totient_prime_pow hp_prime (Nat.succ_pos k0)]
            simp
          have hpk_pos : 0 < p ^ (k0 + 1) := pow_pos (by omega) _
          apply Nat.mul_left_cancel hpk_pos
          calc p ^ (k0 + 1) * ((res - res / p) * m.totient)
              = p ^ (k0 + 1) * (((p - 1) * p ^ k0 * m * Q) * m.totient) := by rw [hres_div]
            _ = (n * Q) * (p ^ k0 * (p - 1) * m.totient) := by rw [hn_fac]; ring
            _ = res * n.totient := by rw [← hres, ← htot_n]
            _ = d.totient * n := htot
            _ = p ^ (k0 + 1) * (d.totient * m) := by rw [hn_fac]; ring
        exact ih (p + 1) m (res - res / p) (by omega) hm1 hm2400 hm_hlt hm_min hm_dvd_res htot'
      · rw [if_neg hdiv]
        have hlt' : n < (p + 1 + f) ^ 2 := by
          have : p + 1 + f = p + (f + 1) := by ring
          rw [this]; exact hlt
        have hmin' : ∀ q, q.Prime → q ∣ n → p + 1 ≤ q := by
          intro q hqp hqn
          have hqge := hmin q hqp hqn
          have hqne : q ≠ p := fun heq => by subst heq; exact hdiv (Nat.mod_eq_zero_of_dvd hqn)
          omega
        exact ih (p + 1) n res (by omega) hn1 hn2400 hlt' hmin' hdvd htot

def fastPhi (d : ℕ) : ℕ := phiStep 50 2 d d

lemma fastPhi_eq_totient {d : ℕ} (hd1 : 1 ≤ d) (hd2400 : d < 2400) :
    fastPhi d = d.totient :=
  phiStep_inv d 50 2 d d (by norm_num) hd1 hd2400 (by nlinarith)
    (fun q hqp _ => hqp.two_le) (dvd_refl d) (mul_comm _ _)

end LogAndPhiEngine

section Part2Region

lemma card_primeFactors_le_log_div_log2 (d : ℕ) (hd : 2 ≤ d) :
    (d.primeFactors.card : ℝ) ≤ Real.log (d : ℝ) / Real.log 2 := by
  have hprod_le : (2 : ℕ) ^ d.primeFactors.card ≤ d := by
    calc (2 : ℕ) ^ d.primeFactors.card
        = ∏ _p ∈ d.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ d.primeFactors, p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
  have hreal : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast hprod_le
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

lemma smoothed_euler_loss {d q : ℕ} [NeZero d] [NeZero q]
    (χ : DirichletCharacter ℂ d) (χ' : DirichletCharacter ℂ q)
    (hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χ' (n : ZMod q))
    {y δ : ℝ} (hy : 2 ≤ y) (hδ : 0 < δ) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ' (n : ZMod q))‖ ≤
      (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) := by
  set N := ⌊Real.exp δ * y⌋₊
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hexpy1 : 1 ≤ Real.exp δ * y := by
    have h1 : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ.le
    nlinarith
  have hN1 : 1 ≤ N := Nat.le_floor hexpy1
  have hdiff :
      (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
      (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ' (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (χ (n : ZMod d) - χ' (n : ZMod q)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdiff]
  have hest (n : ℕ) :
      ‖((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (χ (n : ZMod d) - χ' (n : ZMod q))‖ ≤
        if ¬ Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else 0 := by
    by_cases hc : Nat.Coprime n d
    · simp [hc, hagree n hc]
    · have hz : χ (n : ZMod d) = 0 := by
        simpa using (χ.apply_eq_zero_iff (n : ℤ)).2 (fun h => hc (Nat.isCoprime_iff_coprime.mp h))
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hΦ0 : 0 ≤ smoothPhi δ (Real.log ((n : ℝ) / y)) := smoothPhi_nonneg hδ
      have hΦ1 : smoothPhi δ (Real.log ((n : ℝ) / y)) ≤ 1 := smoothPhi_le_one hδ
      rw [ite_eq_left hc, hz, zero_sub, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hΛ hΦ0)]
      calc ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) * ‖χ' (n : ZMod q)‖
          ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 := by
            gcongr
            exact χ'.norm_le_one _
        _ = ArithmeticFunction.vonMangoldt n := by ring
  have h1 :
      ∑ n ∈ Finset.Icc 1 N,
        ‖((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (χ (n : ZMod d) - χ' (n : ZMod q))‖ ≤
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n d),
        ArithmeticFunction.vonMangoldt n := by
    calc ∑ n ∈ Finset.Icc 1 N,
          ‖((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
            (χ (n : ZMod d) - χ' (n : ZMod q))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, if ¬ Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else 0 :=
          Finset.sum_le_sum fun n _ => hest n
      _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            (f := ArithmeticFunction.vonMangoldt)
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
          exact ⟨by omega, hn.2⟩
  refine (norm_sum_le _ _).trans (h1.trans ?_)
  refine (Conjectures.Goldbach.FiniteFixedNonunitMangoldt d N hd1 hN1).trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hNpos (Nat.floor_le (by linarith)))
    (Nat.cast_nonneg _)

lemma smoothPhi_ap_sandwich {t δ : ℝ} (ht : 2 ≤ t) (hδ : 0 < δ) (d a : ℕ) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (t * Real.exp (-δ))⌋₊,
        if Nat.ModEq d n a then
          ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / (t * Real.exp (-δ))))
        else (0 : ℝ)) ≤ psiAP t d a ∧
    psiAP t d a ≤
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (t * Real.exp δ)⌋₊,
        if Nat.ModEq d n a then
          ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / (t * Real.exp δ)))
        else (0 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hexp_mul_neg : Real.exp δ * (t * Real.exp (-δ)) = t := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have ht_le_pos : t ≤ Real.exp δ * (t * Real.exp δ) := by
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
    have h2 : 1 ≤ Real.exp δ * Real.exp δ := one_le_mul_of_one_le_of_one_le h1 h1
    nlinarith
  have hfl : ⌊t⌋₊ ≤ ⌊Real.exp δ * (t * Real.exp δ)⌋₊ :=
    Nat.floor_mono ht_le_pos
  constructor
  · rw [hexp_mul_neg]
    unfold psiAP
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hmod
    · exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (smoothPhi_le_one hδ)
    · rfl
  · unfold psiAP
    rw [Finset.sum_filter]
    calc (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n else (0 : ℝ))
        = (∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
            if Nat.ModEq d n a then
              ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / (t * Real.exp δ)))
            else (0 : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          split_ifs with hmod
          · rw [Finset.mem_Icc] at hn
            have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
            have hn_le : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0.le).mp hn.2
            have hw : Real.log ((n : ℝ) / (t * Real.exp δ)) ≤ -δ := by
              rw [div_mul_eq_div_div, Real.log_div (div_pos hn0 ht0).ne' (Real.exp_pos δ).ne', Real.log_exp]
              have hdiv_le : (n : ℝ) / t ≤ 1 := (div_le_one ht0).mpr hn_le
              linarith [Real.log_nonpos (div_pos hn0 ht0).le hdiv_le]
            rw [smoothPhi_eq_one_of_le hw, mul_one]
          · rfl
      _ ≤ (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (t * Real.exp δ)⌋₊,
            if Nat.ModEq d n a then
              ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / (t * Real.exp δ)))
            else (0 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl) ?_
          intro n _ _
          split_ifs
          · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smoothPhi_nonneg hδ)
          · rfl

lemma smooth_orthogonality {d : ℕ} [NeZero d] {a : ℕ} (ha : Nat.Coprime a d) (y δ : ℝ) :
    ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)) =
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
  classical
  set A : ZMod d := (a : ZMod d)
  have hu : IsUnit A := (ZMod.isUnit_iff_coprime a d).mpr ha
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hr : (∑ χ : DirichletCharacter ℂ d, χ A⁻¹ * χ (n : ZMod d)) =
      if A = (n : ZMod d) then (d.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n
  symm
  calc (∑ χ : DirichletCharacter ℂ d,
        χ A⁻¹ * (((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)))
      = (∑ χ : DirichletCharacter ℂ d, χ A⁻¹ * χ (n : ZMod d)) *
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (d.totient : ℂ) *
          (if Nat.ModEq d n a then
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
          else 0) := by
        rw [hr]
        by_cases hm : Nat.ModEq d n a
        · have e : A = (n : ZMod d) := ((ZMod.natCast_eq_natCast_iff n a d).mpr hm).symm
          rw [ite_eq_left e, ite_eq_left hm, mul_comm]
        · have e : A ≠ (n : ZMod d) := fun h => hm ((ZMod.natCast_eq_natCast_iff n a d).mp h.symm)
          simp [hm, e]

lemma log_two_pi_e_bounds :
    (2.8377 : ℝ) ≤ Real.log (2 * Real.pi * Real.exp 1) ∧
      Real.log (2 * Real.pi * Real.exp 1) ≤ (2.8380 : ℝ) := by
  have h2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpi_lo : (1.1446 : ℝ) ≤ Real.log Real.pi := by
    have hlog := logLo_le_log_le_logHi (by norm_num : 1 ≤ 31415) |>.1
    have hlo : (10.3550 : ℝ) ≤ Real.log (31415 : ℝ) := by
      have hnum : (10355000 : ℕ) ≤ logLo 31415 := by decide
      have h1 : (10.3550 : ℝ) ≤ (logLo 31415 : ℝ) / 1000000 := by
        have hnumR : (10355000 : ℝ) ≤ ((logLo 31415 : ℕ) : ℝ) := by exact_mod_cast hnum
        linarith
      linarith
    have hten_hi : Real.log (10000 : ℝ) ≤ (9.2104 : ℝ) := by
      have hlog10 := logLo_le_log_le_logHi (by norm_num : 1 ≤ 10000) |>.2
      have hnum : logHi 10000 ≤ 9210400 := by decide
      have h1 : (logHi 10000 : ℝ) / 1000000 ≤ (9.2104 : ℝ) := by
        have : ((logHi 10000 : ℕ) : ℝ) ≤ 9210400 := by exact_mod_cast hnum
        linarith
      linarith
    have hpi_div : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have hlog_pi : Real.log (31415 : ℝ) - Real.log (10000 : ℝ) ≤ Real.log Real.pi := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      refine Real.log_le_log (by norm_num) ?_
      linarith
    linarith
  have hpi_hi : Real.log Real.pi ≤ (1.1448 : ℝ) := by
    have hlog := logLo_le_log_le_logHi (by norm_num : 1 ≤ 31416) |>.2
    have hhi : Real.log (31416 : ℝ) ≤ (10.3551 : ℝ) := by
      have hnum : logHi 31416 ≤ 10355100 := by decide
      have h1 : (logHi 31416 : ℝ) / 1000000 ≤ (10.3551 : ℝ) := by
        have : ((logHi 31416 : ℕ) : ℝ) ≤ 10355100 := by exact_mod_cast hnum
        linarith
      linarith
    have hten_lo : (9.2103 : ℝ) ≤ Real.log (10000 : ℝ) := by
      have hlog10 := logLo_le_log_le_logHi (by norm_num : 1 ≤ 10000) |>.1
      have hnum : 9210300 ≤ logLo 10000 := by decide
      have h1 : (9.2103 : ℝ) ≤ (logLo 10000 : ℝ) / 1000000 := by
        have : (9210300 : ℝ) ≤ ((logLo 10000 : ℕ) : ℝ) := by exact_mod_cast hnum
        linarith
      linarith
    have hpi_div : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
    have hlog_pi : Real.log Real.pi ≤ Real.log (31416 : ℝ) - Real.log (10000 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      refine Real.log_le_log Real.pi_pos ?_
      linarith
    linarith
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_exp]
  exact ⟨by linarith, by linarith⟩

lemma zeroSum_bound_36 {q qmax : ℕ} (hq2 : 2 ≤ q) (hqm : q ≤ qmax) {U : ℝ} (hU : 36 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmax : ℝ) * Real.log U) -
        0.416 * Real.log U + 1.922 * Real.log (qmax : ℝ) + 11.23 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith
  have hlogU_pos : (3.58 : ℝ) ≤ Real.log U := by
    have hlog36 : (3.58 : ℝ) ≤ Real.log (36 : ℝ) := by
      have h1 := logLo_le_log_le_logHi (by norm_num : 1 ≤ 36) |>.1
      have h2 : 3580000 ≤ logLo 36 := by decide
      have h3 : (3.58 : ℝ) ≤ (logLo 36 : ℝ) / 1000000 := by
        have : (3580000 : ℝ) ≤ ((logLo 36 : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      linarith
    exact hlog36.trans (Real.log_le_log (by norm_num) hU)
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqmR : (q : ℝ) ≤ (qmax : ℝ) := by exact_mod_cast hqm
  have hDq_le : Real.log (q : ℝ) ≤ Real.log (qmax : ℝ) := Real.log_le_log hq0 hqmR
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogU_nn : 0 ≤ Real.log U := by linarith
  have hdiv_36 : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 36 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hsub_n2 : nUpper q 2 ≤
      (2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5 := by
    unfold nUpper
    rw [hlog_div1, hlog_mul2]
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 36 + (0.35 / 36) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith
    have hb : 0 ≤ 0.35 * Real.log U := by linarith
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 36 + (0.35 * Real.log U) / 36 :=
          (add_le_add (hdiv_36 _ ha) (hdiv_36 _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 36) * Real.log U ≤ -0.416 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by linarith
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 36 ≤ -0.416 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 36) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 36) * Real.log U := by ring
      _ ≤ -0.416 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 36) * Real.log (q : ℝ) ≤ 1.922 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 36) ≤ 1.922 := by linarith
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 36) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 36)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.922 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 36) ≤ 11.23 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  have hquad_le : (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmax : ℝ) * Real.log U) := by
    gcongr
  have hDq_max : 1.922 * Real.log (q : ℝ) ≤ 1.922 * Real.log (qmax : ℝ) := by gcongr
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd, hquad_le, hDq_max]

lemma zeroSum_bound_8 {qmax : ℕ} (hqm : 2 ≤ qmax) :
    (3 / 2 : ℝ) * (zeroSumPart12 qmax 8 + zeroSumPart3 qmax 8) + 0.01 ≤
      (3 / 2 : ℝ) * (2.62 * Real.log (qmax : ℝ) + 11.78) + 0.01 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hq0 : (0 : ℝ) < (qmax : ℝ) := by exact_mod_cast (by omega : 0 < qmax)
  have hDq_nn : 0 ≤ Real.log (qmax : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qmax))
  have hl8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog_div1 : Real.log ((qmax : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (qmax : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((qmax : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (qmax : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((qmax : ℝ) * 2) = Real.log (qmax : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 qmax 8 + zeroSumPart3 qmax 8 =
      ((1 / Real.pi) * (3 + 2 * Real.log 2 + 1.5) + 0.35 * (1.5 + 0.5 + 1 / 8)) * Real.log (qmax : ℝ) +
      (1 / Real.pi) * (7.5 * Real.log 2 - 4.5 * K - 2 * K * Real.log 2 + 4 * (Real.log 2) ^ 2 + 0.75) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 3.25 + 0.35 * (1 + Real.log 2) / 2 +
        (6.5 + 0.35 * (3 * Real.log 2 + 1 / 3)) / 8) := by
    unfold zeroSumPart12 zeroSumPart3 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2, hl8]
    ring
  have hcoeff : (1 / Real.pi) * (3 + 2 * Real.log 2 + 1.5) + 0.35 * (1.5 + 0.5 + 1 / 8) ≤ 2.62 := by
    have h1 : (1 / Real.pi) * (4.5 + 2 * Real.log 2) ≤ (1 / 3.1415) * (4.5 + 2 * 0.693148) := by
      calc (1 / Real.pi) * (4.5 + 2 * Real.log 2) ≤ (1 / Real.pi) * (4.5 + 2 * 0.693148) := by gcongr
        _ ≤ (1 / 3.1415) * (4.5 + 2 * 0.693148) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
    linarith only [h1]
  have hconst : (1 / Real.pi) * (7.5 * Real.log 2 - 4.5 * K - 2 * K * Real.log 2 + 4 * (Real.log 2) ^ 2 + 0.75) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 3.25 + 0.35 * (1 + Real.log 2) / 2 +
        (6.5 + 0.35 * (3 * Real.log 2 + 1 / 3)) / 8) ≤ 11.78 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (Real.log 2) ^ 2 ≤ (0.693148 : ℝ) ^ 2 := by nlinarith only [hl2_lo, hl2_hi]
    have hKl2 : 2.8377 * 0.693147 ≤ K * Real.log 2 := by nlinarith only [hK_lo, hl2_lo]
    have hval : 7.5 * Real.log 2 - 4.5 * K - 2 * K * Real.log 2 + 4 * (Real.log 2) ^ 2 + 0.75 ≤ -8.83 := by
      linarith only [hl2_hi, hK_lo, hKl2, hl2_sq]
    have hdiv : (1 / Real.pi) * (7.5 * Real.log 2 - 4.5 * K - 2 * K * Real.log 2 + 4 * (Real.log 2) ^ 2 + 0.75) ≤
        -8.83 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.83) := mul_le_mul_of_nonneg_left hval (by positivity)
        _ ≤ (1 / 3.1416) * (-8.83) := by nlinarith only [hinv_pi_lo]
        _ = -8.83 / 3.1416 := by ring
    linarith only [hdiv, hl2_hi]
  have hsum : zeroSumPart12 qmax 8 + zeroSumPart3 qmax 8 ≤ 2.62 * Real.log (qmax : ℝ) + 11.78 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hDq_nn
    linarith only [hp12, hmul, hconst]
  linarith only [hsum]

def qmaxNat (d : ℕ) : ℕ := if d % 4 = 2 then d / 2 else d

lemma conductor_le_qmaxNat {d : ℕ} (hd : 3 ≤ d) (χ : DirichletCharacter ℂ d) :
    χ.conductor ≤ qmaxNat d := by
  unfold qmaxNat
  split_ifs with hmod
  · exact conductor_le_half_of_mod_four_eq_two hd hmod χ
  · exact Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)

lemma two_le_conductor_of_ne_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) :
    2 ≤ χ.conductor := by
  have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  by_contra hlt
  have hq1 : χ.conductor = 1 := by omega
  have h1 : χ.primitiveCharacter = 1 := by
    refine MulChar.ext fun x => ?_
    haveI : Subsingleton (ZMod χ.conductor) := by rw [hq1]; infer_instance
    have hx1 : x = 1 := Subsingleton.elim x 1
    subst hx1
    simp
  have hcontr : χ = 1 := by
    rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
  exact hχ1 hcontr

lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
    have h1 := Real.log_le_sub_one_of_pos hsq
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx]
        _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    linarith

lemma zeroSumPart12_nonneg {q : ℕ} (hq : 2 ≤ q) {U : ℝ} (hU : 36 ≤ U) :
    0 ≤ zeroSumPart12 q U := by
  have hpi_lt : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hl2_gt : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlU_ge2 : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) (by linarith)
  have h2_exp : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hsq : (2.7 ^ 2 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      gcongr
      linarith [Real.exp_one_gt_d9]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hsq]
  have hpi4 : 2 * Real.pi * Real.exp 1 ≤ 20 := by
    have hpe : Real.pi * Real.exp 1 ≤ 3.1416 * 2.7183 :=
      mul_le_mul Real.pi_lt_d4.le (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by positivity)
    linarith only [hpe]
  have hK_ub : -2.5 ≤ Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) := by
    have h25_exp : Real.exp (-2.5 : ℝ) ≤ 1 / 12 := by
      have h5 : (144 : ℝ) ≤ Real.exp 5 := by
        have h1 : (2.718 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
        have h2 : (Real.exp 1) ^ 5 = Real.exp 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith only [h1, h2, show (144 : ℝ) ≤ (2.718 : ℝ) ^ 5 by norm_num]
      have hpos_sq : 0 ≤ Real.exp (-2.5 : ℝ) := (Real.exp_pos _).le
      have hsq : Real.exp (-2.5 : ℝ) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by
        calc Real.exp (-2.5 : ℝ) ^ 2 = Real.exp (-5 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
          _ = 1 / Real.exp 5 := by rw [Real.exp_neg, one_div]
          _ ≤ 1 / 144 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
          _ = (1 / 12 : ℝ) ^ 2 := by norm_num
      nlinarith only [hpos_sq, hsq]
    have : Real.exp (-2.5 : ℝ) ≤ (q : ℝ) / (2 * Real.pi * Real.exp 1) := by
      calc Real.exp (-2.5 : ℝ) ≤ 1 / 12 := h25_exp
        _ ≤ 2 / 20 := by norm_num
        _ ≤ (q : ℝ) / 20 := by gcongr
        _ ≤ (q : ℝ) / (2 * Real.pi * Real.exp 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpi4
    calc (-2.5 : ℝ) = Real.log (Real.exp (-2.5)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) this
  have hn2 : 0 ≤ nUpper q 2 := by
    unfold nUpper
    have h2l : -2 ≤ Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) := by
      have : Real.exp (-2 : ℝ) ≤ (q : ℝ) * 2 / (2 * Real.pi * Real.exp 1) := by
        calc Real.exp (-2 : ℝ) ≤ 1 / 7 := h2_exp
          _ ≤ 4 / 20 := by norm_num
          _ ≤ (q : ℝ) * 2 / 20 := by linarith only [hq2']
          _ ≤ (q : ℝ) * 2 / (2 * Real.pi * Real.exp 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpi4
      calc (-2 : ℝ) = Real.log (Real.exp (-2)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) this
    have h1 : (2 / Real.pi) * Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) ≥ -(4 / Real.pi) := by
      have : (2 / Real.pi) * (-2) ≤ (2 / Real.pi) * Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left h2l (by positivity)
      linarith only [this, show -(4 / Real.pi) = (2 / Real.pi) * (-2) by ring]
    have h4pi : 4 / Real.pi ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 3) Real.pi_gt_three.le
    have hqlog : 0 ≤ Real.log ((q : ℝ) * 2) := Real.log_nonneg (by linarith)
    linarith only [h1, h4pi, hqlog]
  unfold zeroSumPart12
  have hmul : -2.5 * (Real.log U - Real.log 2) ≤
      Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2) :=
    mul_le_mul_of_nonneg_right hK_ub (sub_nonneg.mpr hlU_ge2)
  have hcsq : -2.5 ≤ -2.5 * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2 := by
    have hsq0 : 0 ≤ (Real.log U - 2.5) ^ 2 := sq_nonneg _
    nlinarith only [hsq0, hl2_gt, hl2_lt]
  have hpi_neg : -2.5 / 3 ≤ (-2.5 : ℝ) / Real.pi := by
    have : (1 / Real.pi) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
    linarith only [this, show (-2.5 : ℝ) / 3 = -2.5 * (1 / 3) by ring, show (-2.5 : ℝ) / Real.pi = -2.5 * (1 / Real.pi) by ring]
  have hdiv_pi : (1 / Real.pi) * (Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2) +
      ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) ≥ -2.5 / 3 := by
    calc (1 / Real.pi) * (Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2) +
          ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2)
        ≥ (1 / Real.pi) * (-2.5) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hmul, hcsq]
      _ = -2.5 / Real.pi := by ring
      _ ≥ -2.5 / 3 := hpi_neg
  have hdq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  linarith only [hn2, hdiv_pi, hdq0, hl2_gt]

lemma primitiveCharacter_gm_tail {q : ℕ} (hq : 1 ≤ q) {x y δ : ℝ} (hx : 340000 ≤ x)
    (hqx : (q : ℝ) ≤ x) (hδ0 : 0 < δ) (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18)
    (hy_pos : 0 < y) (hy_hi : y ≤ x * Real.exp δ) :
    32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q : ℝ) * x ^ 2) + 6) / (δ ^ 2 * (x ^ 2) ^ 2) ≤ 0.002 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hexp_pos : Real.exp δ ≤ 2 := by
    have := Real.exp_bound (x := δ) (by rw [abs_of_pos hδ0]; linarith only [hδ18]) (n := 1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, abs_of_pos hδ0, abs_le] at this
    linarith only [this, hδ18]
  have hsy : Real.sqrt y ≤ Real.sqrt 2 * Real.sqrt x := by
    have : y ≤ 2 * x := by nlinarith only [hy_hi, hexp_pos, hx0]
    calc Real.sqrt y ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt this
      _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
  have hsqrt2 : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hexp_half : Real.exp (δ / 2) ≤ 2 := (Real.exp_le_exp.mpr (by linarith only [hδ0, hδ18])).trans hexp_pos
  have hlog_qT : Real.log ((q : ℝ) * x ^ 2) ≤ 6 * Real.sqrt x := by
    have h1 : (q : ℝ) * x ^ 2 ≤ x ^ 3 := by nlinarith only [hqx, hx]
    have h2 : Real.log ((q : ℝ) * x ^ 2) ≤ 3 * Real.log x := by
      calc Real.log ((q : ℝ) * x ^ 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
    linarith only [h2, log_le_two_mul_sqrt hx0.le]
  have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q : ℝ) * x ^ 2) + 6) ≤
      32 * (1.5 * Real.sqrt x) * 2 * (7 * Real.sqrt x) := by
    have hsy2 : Real.sqrt y ≤ 1.5 * Real.sqrt x := hsy.trans (mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg x))
    have hlg : Real.log ((q : ℝ) * x ^ 2) + 6 ≤ 7 * Real.sqrt x := by linarith only [hlog_qT, hsx_ge]
    have h3 : 32 * Real.sqrt y * Real.exp (δ / 2) ≤ 32 * (1.5 * Real.sqrt x) * 2 :=
      mul_le_mul (by linarith only [hsy2]) hexp_half (Real.exp_pos _).le (by positivity)
    have hlog_nn' : 0 ≤ Real.log ((q : ℝ) * x ^ 2) + 6 := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1 : (1 : ℝ) ≤ (q : ℝ) * x ^ 2 := by nlinarith only [hq1R, hx]
      linarith only [Real.log_nonneg h1]
    exact mul_le_mul h3 hlg hlog_nn' (by positivity)
  have hden_ge : (4 / x) * x ^ 4 ≤ δ ^ 2 * (x ^ 2) ^ 2 := by
    have hδ2 : 4 / x ≤ δ ^ 2 := by
      calc 4 / x = (2 / Real.sqrt x) ^ 2 := by rw [div_pow, Real.sq_sqrt hx0.le]; norm_num
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_lo 2
    nlinarith only [hδ2, hx0, sq_nonneg x]
  have h4x3 : (4 : ℝ) * x ^ 3 = (4 / x) * x ^ 4 := by field_simp [hx0.ne']
  have hden : 4 * x ^ 3 ≤ δ ^ 2 * (x ^ 2) ^ 2 := by linarith only [h4x3, hden_ge]
  calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q : ℝ) * x ^ 2) + 6) / (δ ^ 2 * (x ^ 2) ^ 2)
      ≤ (32 * (1.5 * Real.sqrt x) * 2 * (7 * Real.sqrt x)) / (4 * x ^ 3) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden
    _ = 168 / x ^ 2 := by
        have hs2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        calc (32 * (1.5 * Real.sqrt x) * 2 * (7 * Real.sqrt x)) / (4 * x ^ 3)
            = (672 * (Real.sqrt x * Real.sqrt x)) / (4 * x ^ 3) := by ring
          _ = (672 * x) / (4 * x ^ 3) := by rw [hs2]
          _ = 168 / x ^ 2 := by field_simp [hx0.ne']; ring
    _ ≤ 168 / (340000 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hx])
    _ ≤ 0.002 := by norm_num

lemma primitiveCharacter_zero_tail {d : ℕ} (hd1 : 1 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    {x δ : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) (hδ0 : 0 < δ) (hδ_lo : 2 / Real.sqrt x ≤ δ) :
    (2 / δ) ^ 2 * nUpper (qmaxNat d) (x ^ 2) / (x ^ 2) ^ 3 ≤ 0.002 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
  have hU_le_sx : 2 / δ ≤ Real.sqrt x := by
    rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hU2_le : (2 / δ) ^ 2 ≤ x := by
    calc (2 / δ) ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (by positivity) hU_le_sx 2
      _ = x := Real.sq_sqrt hx0.le
  have hqm_le_x : (qmaxNat d : ℝ) ≤ x := by
    have h1 : (qmaxNat d : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqm_le_d
    linarith only [h1, hd_lt, hsx_le_x]
  have hn_le : nUpper (qmaxNat d) (x ^ 2) ≤ 3 * x ^ 2 * Real.sqrt x := by
    unfold nUpper
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pie : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      nlinarith only [Real.pi_gt_three, h1]
    have hlog_qt : Real.log ((qmaxNat d : ℝ) * x ^ 2) ≤ 6 * Real.sqrt x := by
      have h1 : (qmaxNat d : ℝ) * x ^ 2 ≤ x ^ 3 := by nlinarith only [hqm_le_x, hx]
      have h2 : Real.log ((qmaxNat d : ℝ) * x ^ 2) ≤ 3 * Real.log x := by
        calc Real.log ((qmaxNat d : ℝ) * x ^ 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
      linarith only [h2, log_le_two_mul_sqrt hx0.le]
    have hlog1 : Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤ 6 * Real.sqrt x :=
      (Real.log_le_log (by positivity) (div_le_self (by positivity) h2pie)).trans hlog_qt
    have hdiv3 : (x ^ 2 / Real.pi) * Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) ≤
        2 * x ^ 2 * Real.sqrt x := by
      have h3 : x ^ 2 / Real.pi ≤ x ^ 2 / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 3) hpi3.le
      calc (x ^ 2 / Real.pi) * Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1))
          ≤ (x ^ 2 / Real.pi) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ ≤ (x ^ 2 / 3) * (6 * Real.sqrt x) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * x ^ 2 * Real.sqrt x := by ring
    have hx2 : (10 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    have hrem : 0.35 * Real.log ((qmaxNat d : ℝ) * x ^ 2) + 6.5 ≤ x ^ 2 * Real.sqrt x := by
      have h0 : 0.35 * (6 * Real.sqrt x) + 6.5 ≤ x ^ 2 * Real.sqrt x := by nlinarith only [hx2, hsx_ge]
      linarith only [h0, hlog_qt]
    linarith only [hdiv3, hrem]
  have hn_nn : 0 ≤ nUpper (qmaxNat d) (x ^ 2) := by
    unfold nUpper
    have hq1 : (1 : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hd1
    have hx2_ge20 : (20 : ℝ) ≤ (qmaxNat d : ℝ) * x ^ 2 := by nlinarith only [hq1, hx]
    have h2pie : 2 * Real.pi * Real.exp 1 ≤ 20 := by
      have hpe : Real.pi * Real.exp 1 ≤ 3.1416 * 2.7183 :=
        mul_le_mul Real.pi_lt_d4.le (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by positivity)
      linarith only [hpe]
    have hl1 : 0 ≤ Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      linarith only [hx2_ge20, h2pie]
    have hl2 : 0 ≤ Real.log ((qmaxNat d : ℝ) * x ^ 2) := Real.log_nonneg (by linarith only [hx2_ge20])
    have ht1 : 0 ≤ x ^ 2 / Real.pi * Real.log ((qmaxNat d : ℝ) * x ^ 2 / (2 * Real.pi * Real.exp 1)) := by positivity
    linarith only [ht1, hl2]
  calc (2 / δ) ^ 2 * nUpper (qmaxNat d) (x ^ 2) / (x ^ 2) ^ 3
      ≤ x * (3 * x ^ 2 * Real.sqrt x) / (x ^ 2) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul hU2_le hn_le hn_nn hx0.le) (by positivity)
    _ = 3 * Real.sqrt x / x ^ 3 := by field_simp [hx0.ne']
    _ ≤ 3 * x / x ^ 3 := div_le_div_of_nonneg_right (by linarith only [hsx_le_x]) (by positivity)
    _ = 3 / x ^ 2 := by field_simp [hx0.ne']
    _ ≤ 3 / (340000 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hx])
    _ ≤ 0.002 := by norm_num

lemma primitiveCharacter_zero_sum_le {q d : ℕ} (hq2 : 2 ≤ q) (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d)
    {δ U T : ℝ} (hδ0 : 0 < δ) (hU36 : 36 ≤ U) (hT0 : 0 < T)
    (hztail : U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 ≤ 0.002) :
    (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log U) -
        0.416 * Real.log U + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have h12_nn : 0 ≤ zeroSumPart12 (qmaxNat d) U := zeroSumPart12_nonneg hqm2 hU36
  have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
  have h12_q : zeroSumPart12 q U ≤ zeroSumPart12 (qmaxNat d) U := by
    unfold zeroSumPart12 nUpper
    have hlU2 : 0 ≤ Real.log U - Real.log 2 := by
      have := Real.log_le_log (by norm_num) (by linarith only [hU36] : (2 : ℝ) ≤ U)
      linarith only [this]
    have h1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((qmaxNat d : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log ((q : ℝ) * 2) ≤ Real.log ((qmaxNat d : ℝ) * 2) := Real.log_le_log (by positivity) (by gcongr)
    have h3 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((qmaxNat d : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h4 : Real.log (q : ℝ) ≤ Real.log (qmaxNat d : ℝ) := Real.log_le_log hq0' hqmR'
    have hp1 : (2 / Real.pi) * Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) ≤
        (2 / Real.pi) * Real.log ((qmaxNat d : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hp2 : (1 / Real.pi) * (Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2)) ≤
        (1 / Real.pi) * (Real.log ((qmaxNat d : ℝ) / (2 * Real.pi * Real.exp 1)) * (Real.log U - Real.log 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hlU2) (by positivity)
    linarith only [hp1, hp2, h2, h4]
  have h3_q : zeroSumPart3 q U ≤ zeroSumPart3 (qmaxNat d) U := by
    unfold zeroSumPart3
    have h3 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((qmaxNat d : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h4 : Real.log (q : ℝ) ≤ Real.log (qmaxNat d : ℝ) := Real.log_le_log hq0' hqmR'
    gcongr
  have hqt : nUpper q T ≤ nUpper (qmaxNat d) T := by
    unfold nUpper
    have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) := Real.log_le_log (by positivity) (by gcongr)
    gcongr
  have h12_q_nn : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 (qmaxNat d) U :=
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U
        ≤ (1 + δ ^ 2 / 32) * zeroSumPart12 (qmaxNat d) U := by gcongr
      _ ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 (qmaxNat d) U := mul_le_mul_of_nonneg_right hCmCt h12_nn
  have hqt2 : U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 := by gcongr
  have h3_tail : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * (zeroSumPart3 (qmaxNat d) U + 0.002) := by
    gcongr
    linarith only [hqt2, hztail]
  have hzb := zeroSum_bound_36 hqm2 le_rfl hU36
  calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
      ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 (qmaxNat d) U + zeroSumPart3 (qmaxNat d) U + 0.002) := by
        linarith only [h12_q_nn, h3_tail]
    _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log U) -
          0.416 * Real.log U + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hzb]

lemma primitiveCharacter_smooth_bound (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ_hi : δ ≤ 32 / Real.sqrt x)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by rw [div_le_iff₀ (by positivity)]; linarith only [hsx_ge])
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hsx_ge, hδ18]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 hqm χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU36]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hzs_ub := primitiveCharacter_zero_sum_le hqm2 le_rfl hqm2 hδ0 hU36 (by positivity) hztail
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 (qmaxNat d) U + (1 + δ ^ 2 / 8) * (zeroSumPart3 (qmaxNat d) U + U ^ 2 * nUpper (qmaxNat d) T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log U) -
            0.416 * Real.log U + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
              0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

lemma nonprincipal_smooth_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ_hi : δ ≤ 32 / Real.sqrt x)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
          0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by
    have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith)
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  haveI : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := primitiveCharacter_smooth_bound hGRH hq2 hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ_hi hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri, h1, hprim]

lemma part2_orth_sum_bound (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) {y : ℝ}
    (hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp ((min (d.totient : ℝ) 32 / Real.sqrt x) / 2))
    (hyl : x * Real.exp (-(min (d.totient : ℝ) 32 / Real.sqrt x)) ≤ y)
    (hyh : y ≤ x * Real.exp (min (d.totient : ℝ) 32 / Real.sqrt x)) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
    let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
    |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
  haveI : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ S_ap S_princ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hc2 : 2 ≤ c := le_min hφ2 (by norm_num)
  have hc32 : c ≤ 32 := min_le_right _ _
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 32 / Real.sqrt x := by dsimp [δ]; gcongr
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  rw [hdiff_eq]
  calc |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re|
      ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1))
          (fun χ => χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
        rw [norm_mul]
        have h1 : ‖χ (a : ZMod d)⁻¹‖ *
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
        exact h1.trans (nonprincipal_smooth_bound hGRH hd χ hχ1 hx hd_lt hδ_lo hδ_hi hyl hyh)
    _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcards]

lemma part2_norm_error_lo (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a := by
  haveI : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ err_lo
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hc2 : 2 ≤ c := le_min hφ2 (by norm_num)
  have hc32 : c ≤ 32 := min_le_right _ _
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 32 / Real.sqrt x := by dsimp [δ]; gcongr
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by rw [div_le_iff₀ hsx_pos]; linarith only [hsx_ge])
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  have hx_ge100 : (300000 : ℝ) ≤ x * Real.exp (-2 * δ) := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    nlinarith only [h1, hδ0, hδ18, hx]
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]; exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq, mul_div_cancel_left₀ _ hsx_pos.ne']
    exact Real.exp_le_exp.mpr (by linarith only [hδ0])
  have ho_raw := part2_orth_sum_bound hGRH hd ha hx hd_lt hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).1
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    linarith only [this, hx_ge100]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega)) (Real.log_nonneg (by linarith only [hx]))
  have hp123_pos : 0 ≤ (1 + δ ^ 2 / 8) * p123 := by
    have hdq0 : 0 ≤ Real.log (qmaxNat d : ℝ) := by
      apply Real.log_nonneg; unfold qmaxNat; split_ifs <;> exact_mod_cast (by omega : 1 ≤ _)
    have hU36 : 36 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hsx_ge, hδ18]
    have hlU0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU36])
    have hp_nn : 0 ≤ p123 := by
      dsimp [p123]
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
      have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
      have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) := by
        have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ) := by
          linarith only [mul_nonneg hdq0 hlU0]
        calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
          _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) :=
              mul_le_mul hinv4 h1 (by positivity) (by positivity)
      have hlin_u : 0 ≤ (Real.log (2 / δ)) ^ 2 / 8 - 0.416 * Real.log (2 / δ) + 11.232 := by
        have : 0 ≤ (Real.log (2 / δ) - 1.664) ^ 2 := sq_nonneg _; linarith only [this]
      linarith only [hquad, hlin_u, hdq0]
    positivity
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hp123_pos
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hcombine : x - φ * psiAP x d a ≤ Real.sqrt x * (φ * err_lo) := by
    have hsw' : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) ≤ psiAP x d a := by
      simpa only [← hy_def] using hsw_lo
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
    have h1 : φ * psiAP x d a ≥ x - Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) -
        (Real.log (d : ℝ) / Real.log 2) * Real.log x - Real.sqrt x * c -
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
      by linarith only [hmul_phi, ho, hprinc, hmain_lo, hx_sub_y, hcard_le, hnonp_mul]
    have halg : Real.sqrt x * (φ * err_lo) =
        (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        (Real.log (d : ℝ) / Real.log 2) * Real.log x + Real.sqrt x * c := by
      dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
    linarith only [h1, halg]
  rw [sub_le_iff_le_add]
  have hdiv : x / φ ≤ psiAP x d a + Real.sqrt x * err_lo := by
    refine (div_le_iff₀ hφpos).mpr ?_
    calc x = (x - φ * psiAP x d a) + φ * psiAP x d a := by ring
      _ ≤ Real.sqrt x * (φ * err_lo) + φ * psiAP x d a := add_le_add hcombine le_rfl
      _ = (psiAP x d a + Real.sqrt x * err_lo) * φ := by ring
  linarith only [hdiv]

lemma part2_norm_error_hi (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  haveI : NeZero d := ⟨by omega⟩
  intro c δ p123 extra φ err_hi
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (583 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hc2 : 2 ≤ c := le_min hφ2 (by norm_num)
  have hc32 : c ≤ 32 := min_le_right _ _
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_hi : δ ≤ 32 / Real.sqrt x := by dsimp [δ]; gcongr
  have hδ18 : δ ≤ 1 / 18 := hδ_hi.trans (by rw [div_le_iff₀ hsx_pos]; linarith only [hsx_ge])
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_ratio : Real.sqrt y / Real.sqrt x ≤ Real.exp (δ / 2) := by
    rw [hsy_sq]; field_simp [hsx_pos.ne']; exact le_rfl
  have ho_raw := part2_orth_sum_bound hGRH hd ha hx hd_lt hsy_ratio hyl hyh
  change |φ * (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)).re| ≤
      (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) at ho_raw
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ) := by
    simpa only [← hy_def] using hsw_hi
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 =
        Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 := by rw [hsy_sq]
    rw [hmul_sy] at ho
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hprinc, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

lemma part2_norm_error_bound (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ
    let err_hi : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    x / φ - Real.sqrt x * err_lo ≤ psiAP x d a ∧ psiAP x d a ≤ x / φ + Real.sqrt x * err_hi :=
  ⟨part2_norm_error_lo hGRH hd ha hx hd_lt, part2_norm_error_hi hGRH hd ha hx hd_lt⟩

lemma log_pow_div_sqrt_anti (k : ℕ) (hk : k ≤ 2) {x₀ x : ℝ}
    (hx₀ : 340000 ≤ x₀) (hx : x₀ ≤ x) :
    (Real.log x) ^ k / Real.sqrt x ≤ (Real.log x₀) ^ k / Real.sqrt x₀ := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog0 : 4 ≤ Real.log x₀ := by
    have hexp4 : Real.exp 4 ≤ 340000 := by
      calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
        _ ≤ (2.8 : ℝ) ^ 4 := by gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ 340000 := by norm_num
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log x₀ := Real.log_le_log (Real.exp_pos 4) (hexp4.trans hx₀)
  have ht : Real.log x₀ ≤ Real.log x := Real.log_le_log hx₀_pos hx
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-(1 / 2 : ℝ) * u)
  have hf_eq : ∀ y : ℝ, 0 < y → (Real.log y) ^ k / Real.sqrt y = f (Real.log y) := by
    intro y hy
    dsimp [f]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring_nf
  rw [hf_eq x hx_pos, hf_eq x₀ hx₀_pos]
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (((k : ℝ) * u ^ (k - 1) - u ^ k / 2) * Real.exp (-(1 / 2 : ℝ) * u)) u := by
    intro u
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u))
        (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) u := by
      have hlin : HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * u) (-(1 / 2 : ℝ)) u := by
        simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
      exact ((Real.hasDerivAt_exp (-(1 / 2 : ℝ) * u)).comp u hlin).congr_deriv (by ring)
    rcases k with _ | k'
    · simp only [Nat.cast_zero, pow_zero, zero_mul, zero_sub]
      have hf0 : f = fun u => Real.exp (-(1 / 2 : ℝ) * u) := by
        ext v; dsimp [f]; simp
      rw [hf0]
      exact hexp.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun u : ℝ => u ^ (k' + 1)) (((k' + 1 : ℕ) : ℝ) * u ^ k') u :=
        hasDerivAt_pow (k' + 1) u
      refine (h1.mul hexp).congr_deriv ?_
      simp; ring
  have hf_anti : AntitoneOn f (Set.Ici 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 4) ?_ ?_ ?_
    · exact ((continuous_id.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · intro u _
      exact (hf_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu4 : 4 ≤ u := interior_subset hu
      rw [(hf_deriv u).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      rcases k with _ | k'
      · norm_num
      · have hk1 : k' + 1 ≤ 2 := hk
        have : ((k' + 1 : ℕ) : ℝ) * u ^ k' - u ^ (k' + 1) / 2 = u ^ k' * ((k' + 1 : ℕ) - u / 2) := by
          rw [pow_succ']; ring
        simp only [Nat.add_sub_cancel]
        rw [this]
        have hu0 : 0 ≤ u ^ k' := pow_nonneg (by linarith) _
        have hneg : ((k' + 1 : ℕ) : ℝ) - u / 2 ≤ 0 := by
          have : ((k' + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hk1
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hu0 hneg
  exact hf_anti hlog0 (hlog0.trans ht) ht

lemma odd_le_totient_sq : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ m.totient ^ 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm_gt1 : 1 < m := by omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro h2
          have h2dvd : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
          exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2dvd)) hodd
        omega
      set k := m.factorization p
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hndvd : ¬ p ∣ m := (hp.dvd_iff_one_le_factorization (by omega)).not.mpr (by omega)
        exact hndvd (Nat.minFac_dvd m)
      set n := m / p ^ k
      have hmn : p ^ k * n = m := Nat.mul_div_cancel' hpk_dvd
      have hcop_base : Nat.Coprime p n := Nat.coprime_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) n := hcop_base.pow_left k
      have hn1 : 1 ≤ n := Nat.div_pos (Nat.le_of_dvd hm hpk_dvd) (pow_pos hp.pos _)
      have hn_lt : n < m := by
        rw [← hmn]
        calc n = 1 * n := (one_mul n).symm
          _ < p ^ k * n := by
              apply Nat.mul_lt_mul_of_pos_right _ hn1
              calc 1 < p := by omega
                _ ≤ p ^ k := Nat.le_self_pow (by omega) p
      have hn_odd : Odd n := by
        rcases hodd with ⟨t, ht⟩
        by_contra hev
        have h2n : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have h2m : 2 ∣ m := by rw [← hmn]; exact h2n.trans (dvd_mul_left n (p ^ k))
        rw [ht] at h2m
        omega
      have ihn := ih n hn_lt hn1 hn_odd
      have hpk_le : p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [Nat.totient_prime_pow hp hk1]
        have hpq : p ≤ (p - 1) ^ 2 := by
          zify [show 1 ≤ p by omega]
          nlinarith [show (3 : ℤ) ≤ p by omega]
        have hpow_le : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by nlinarith [Nat.one_le_pow (k - 1) p (by omega)]
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk1]
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hpq
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      rw [← hmn, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpk_le ihn

lemma two_mul_totient_sq_ge {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 * d.totient ^ 2 := by
  set k := d.factorization 2
  have h2k_dvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
  set m := d / 2 ^ k
  have hdm : 2 ^ k * m = d := Nat.mul_div_cancel' h2k_dvd
  have hcop_base : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := hcop_base.pow_left k
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hd h2k_dvd) (pow_pos (by norm_num) _)
  have hm_odd : Odd m := by
    have hnot2 : ¬ 2 ∣ m := (Nat.prime_two.coprime_iff_not_dvd).mp hcop_base
    exact Nat.not_even_iff_odd.mp (fun he => hnot2 (even_iff_two_dvd.mp he))
  have hm_sq := odd_le_totient_sq m hm1 hm_odd
  by_cases hk0 : k = 0
  · have hdm' : m = d := by simpa [hk0] using hdm
    rw [← hdm']
    nlinarith
  · have hk1 : 1 ≤ k := by omega
    have h2k_le : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two hk1]
      simp only [Nat.reduceSub, mul_one]
      have hexp : k ≤ 2 * (k - 1) + 1 := by omega
      calc 2 ^ k ≤ 2 ^ (2 * (k - 1) + 1) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = 2 * (2 ^ (k - 1)) ^ 2 := by rw [pow_succ', mul_comm 2 (k - 1), pow_mul]
    calc d = 2 ^ k * m := hdm.symm
      _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2k_le hm_sq
      _ = 2 * ((2 ^ k).totient * m.totient) ^ 2 := by ring
      _ = 2 * d.totient ^ 2 := by rw [← hdm, Nat.totient_mul hcop]

lemma part2_p123_bound_eq {x c : ℝ} (hc : 0 < c) (hx : 0 < x) :
    let δ : ℝ := c / Real.sqrt x
    let β : ℝ := Real.log (c / 2)
    Real.log (2 / δ) = Real.log x / 2 - β := by
  intro δ β
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have heq : 2 / δ = Real.sqrt x / (c / 2) := by dsimp [δ]; field_simp [hsx.ne', hc.ne']
  rw [heq, Real.log_div hsx.ne' (by positivity), Real.sqrt_eq_rpow, Real.log_rpow hx]
  dsimp [β]; ring


private lemma logLo_340000_eq : logLo 340000 = 12736696 := by decide
private lemma logHi_340000_eq : logHi 340000 = 12736719 := by decide
private def c2a_d0h (ph : ℕ) : ℕ := ((min ph 32) * 1000000 + 582) / 583
private def c2a_exp_mult (ph : ℕ) : ℕ := ((500000 + (3 * c2a_d0h ph + 9) / 10) * min ph 32 + 582) / 583
private def c2a_p123c (ph d : ℕ) : ℕ :=
  let c := min ph 32
  let qm := qmaxNat d
  let Dql := logLo qm
  let Dqh := logHi qm
  let bl := logLo (c / 2)
  let bh := logHi (c / 2)
  (if 1922 * Dqh * 31416 ≥ bl * Dql * 10 then
    (1922 * Dqh * 31416 - bl * Dql * 10 + 31415999) / 31416000
   else 0) +
  (bh * bh + 6282999) / 6283000 + (416 * bh + 999) / 1000 + 11232000
private def c2a_lpos (ph d : ℕ) : ℕ :=
  let dq := (logHi (qmaxNat d) * 1000 + 6282) / 6283
  let blt := (logLo (min ph 32 / 2) * 10000) / 62832 + 208000
  if dq ≥ blt then dq - blt else 0
private def c2a_p123L0 (ph d : ℕ) : ℕ :=
  let L0h := 12736719
  (((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 + (c2a_lpos ph d * L0h + 999999) / 1000000 + c2a_p123c ph d + 2000
private def c2a_mult (ph d : ℕ) : ℕ := (c2a_exp_mult ph / 1000 + 1) * (c2a_p123L0 ph d / 1000 + 1)
private def c2a_pd_num (ph : ℕ) : ℕ :=
  let L0h := 12736719
  ((103 * (L0h / 1000 + 1) ^ 2 + 423000 * (L0h / 1000 + 1) + 24000000 + 99) / 100) * min ph 32
private def c2a_princ_d (ph : ℕ) : ℕ := (c2a_pd_num ph * 1000 + (583 * 25132 - 1)) / (583 * 25132)
private def c2a_princ_sh (ph : ℕ) : ℕ := min ph 32 * (1000000 + (120 * c2a_d0h ph + 99) / 100)
private def c2a_low_ref (d : ℕ) : ℕ := (393 * logHi (qmaxNat d) + 99) / 100 + 17680000
private def c2a_triv_euler (ph d : ℕ) : ℕ :=
  (5000000 + (logHi d * 1000000 + 693146) / 693147) * ((12736719 + 2 * c2a_d0h ph + 999999) / 1000000)
private def c2a_add (ph d : ℕ) : ℕ := (c2a_low_ref d + c2a_triv_euler ph d + 20000 + 582) / 583
private def c2a_lhs_L (ph d : ℕ) : ℕ :=
  let Dl := logLo d
  let Dqh := logHi (qmaxNat d)
  let bl := logLo (min ph 32 / 2)
  750000 * ph +
    (if ph * Dl ≥ (ph - 1) * Dqh then ((ph * Dl - (ph - 1) * Dqh) * 10000) / 62832 else 0) +
    (ph - 1) * ((bl * 10000) / 62832 + 208000)
private def c2a_lhs_ph (ph d : ℕ) : ℕ := (c2a_lhs_L ph d * 12736696) / 1000000 + ph * logLo d / 2
private def c2a_rhs_ph (ph d : ℕ) : ℕ :=
  (ph - 1) * (c2a_p123c ph d + c2a_mult ph d + c2a_add ph d) + c2a_princ_d ph + c2a_princ_sh ph
private def c2a_errlo_ph (ph d : ℕ) : ℕ :=
  (ph - 1) * (c2a_p123c ph d + (((c2a_d0h ph / 1000 + 1) ^ 2 * (c2a_p123L0 ph d / 1000 + 1)) + 7999) / 8000 + c2a_add ph d) +
    ((logHi d * 1000 / 693147 + 1) * (12736719 / 1000 + 1) + 582) / 583 + min ph 32 * 1000000

private def case2aMarginPredAux (ph d : ℕ) : Bool :=
  decide (2 ≤ ph) && decide ((min ph 32) % 2 = 0) &&
    decide ((ph - 1) * logHi (qmaxNat d) ≤ ph * logLo d) &&
    decide (c2a_rhs_ph ph d ≤ c2a_lhs_ph ph d) &&
    decide (c2a_errlo_ph ph d ≤ c2a_lhs_ph ph d)

private def case2aMarginPred (d : ℕ) : Bool := case2aMarginPredAux (fastPhi d) d

lemma part2_case2a_margin_check :
    allRange 9 3 173 case2aMarginPred = true := by decide

lemma exp_half_mul_factor_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.055) :
    Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1 ≤ δ * (0.5 + 0.3 * δ) := by
  have hbnd := Real.exp_bound (x := δ / 2) (by rw [abs_of_nonneg (by linarith only [h0])]; linarith only [h1]) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hbnd
  have habs : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 / 2 + |δ / 2| ^ 3 * (4 / ((3 : ℕ).factorial * 3 : ℝ)) := by
    have := (abs_sub_le_iff.mp hbnd).1
    linarith only [this]
  rw [abs_of_nonneg (by linarith only [h0])] at habs
  have hfac : (4 / ((3 : ℕ).factorial * 3 : ℝ)) = 2 / 9 := by norm_num [Nat.factorial]
  rw [hfac] at habs
  have hexp : Real.exp (δ / 2) ≤ 1 + δ / 2 + δ ^ 2 / 8 + δ ^ 3 / 36 := by
    linarith only [habs]
  have h1p : 0 ≤ 1 + δ ^ 2 / 8 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hexp h1p
  have hsq : δ ^ 2 ≤ 0.003025 := by nlinarith only [h0, h1]
  have h3 : δ ^ 3 ≤ 0.055 * δ ^ 2 := by
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ 0.055 * δ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
  have h4 : δ ^ 4 ≤ 0.003025 * δ ^ 2 := by
    calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      _ ≤ 0.003025 * δ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg δ)
  have h5 : δ ^ 5 ≤ 0.00017 * δ ^ 2 := by
    have hδ3 : δ ^ 3 ≤ 0.00017 := by nlinarith only [h0, h1, hsq]
    calc δ ^ 5 = δ ^ 3 * δ ^ 2 := by ring
      _ ≤ 0.00017 * δ ^ 2 := mul_le_mul_of_nonneg_right hδ3 (sq_nonneg δ)
  nlinarith only [hmul, h0, h1, h3, h4, h5]

lemma exp_mul_log_sq_diff_le {L δ : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ δ) (h1 : δ ≤ 0.055) :
    Real.exp δ * (L + 2 * δ) ^ 2 - L ^ 2 ≤ δ * (1.03 * L ^ 2 + 4.23 * L + 0.24) := by
  have hbnd := Real.exp_bound (x := δ) (by rw [abs_of_nonneg h0]; linarith only [h1]) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hbnd
  have habs : Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + |δ| ^ 3 * (4 / ((3 : ℕ).factorial * 3 : ℝ)) := by
    have := (abs_sub_le_iff.mp hbnd).1
    linarith only [this]
  rw [abs_of_nonneg h0] at habs
  have hfac : (4 / ((3 : ℕ).factorial * 3 : ℝ)) = 2 / 9 := by norm_num [Nat.factorial]
  rw [hfac] at habs
  have hδ2 : δ ^ 2 ≤ 0.055 * δ := by nlinarith only [h0, h1]
  have hsq : δ ^ 2 ≤ 0.003025 := by nlinarith only [h0, h1]
  have hδ3 : δ ^ 3 ≤ 0.003025 * δ := by
    calc δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ 0.003025 * δ := mul_le_mul_of_nonneg_right hsq h0
  have hexp_sub : Real.exp δ - 1 ≤ 1.03 * δ := by
    have h1a : δ ^ 2 / 2 ≤ 0.0275 * δ := by linarith only [hδ2]
    have h1b : (2 / 9 : ℝ) * δ ^ 3 ≤ 0.0007 * δ := by linarith only [hδ3, h0]
    linarith only [habs, h1a, h1b, h0]
  have hexp_le : Real.exp δ ≤ 1.05665 := by linarith only [hexp_sub, h1]
  have hquad : Real.exp δ * (L + 2 * δ) ^ 2 - L ^ 2 =
      (Real.exp δ - 1) * L ^ 2 + (4 * Real.exp δ) * δ * L + (4 * Real.exp δ) * δ ^ 2 := by ring
  rw [hquad]
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have ht1 : (Real.exp δ - 1) * L ^ 2 ≤ (1.03 * δ) * L ^ 2 := mul_le_mul_of_nonneg_right hexp_sub hL2
  have ht2 : (4 * Real.exp δ) * δ * L ≤ (4.23 * δ) * L := by
    have : 4 * Real.exp δ * δ ≤ 4.23 * δ := by nlinarith only [hexp_le, h0]
    exact mul_le_mul_of_nonneg_right this hL
  have ht3 : (4 * Real.exp δ) * δ ^ 2 ≤ 0.24 * δ := by
    have : 4 * Real.exp δ * δ ≤ 4.23 * 0.055 := by nlinarith only [hexp_le, h0, h1]
    nlinarith only [this, h0]
  linarith only [ht1, ht2, ht3]

private lemma case2a_pi_bounds :
    (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) ∧
    (25132 : ℝ) < 8000 * Real.pi ∧ 6.283 < 2 * Real.pi ∧ 2 * Real.pi < 6.2832 := by
  refine ⟨Real.pi_gt_d4, Real.pi_lt_d4, by linarith only [Real.pi_gt_d4],
    by linarith only [Real.pi_gt_d4], by linarith only [Real.pi_lt_d4]⟩

private lemma part2_case2a_p123_rewrite {d : ℕ} {x : ℝ} (hc : 0 < ((min d.totient 32 : ℕ) : ℝ))
    (hx : 0 < x) :
    let c : ℝ := ((min d.totient 32 : ℕ) : ℝ)
    let δ : ℝ := c / Real.sqrt x
    let qm := qmaxNat d
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qm : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qm : ℝ) + 11.232
    let β : ℝ := Real.log (c / 2)
    p123 = (Real.log x) ^ 2 / (8 * Real.pi) +
      ((Real.log (qm : ℝ) - β) / (2 * Real.pi) - 0.208) * Real.log x +
      (β ^ 2 / (2 * Real.pi) + 0.416 * β + (1.922 * Real.log (qm : ℝ) - β * Real.log (qm : ℝ) / Real.pi) + 11.232) := by
  intro c δ qm p123 β
  have hlog := part2_p123_bound_eq hc hx
  dsimp only [p123, δ, β] at hlog ⊢
  rw [hlog]
  ring

private lemma part2_case2a_margin_facts {d : ℕ} (hd3 : 3 ≤ d) (hd175 : d ≤ 175) :
    2 ≤ d.totient ∧ (min d.totient 32) % 2 = 0 ∧ (d.totient - 1) * logHi (qmaxNat d) ≤ d.totient * logLo d ∧
      c2a_rhs_ph d.totient d ≤ c2a_lhs_ph d.totient d ∧ c2a_errlo_ph d.totient d ≤ c2a_lhs_ph d.totient d := by
  have hspec := allRange_spec 9 3 173 case2aMarginPred part2_case2a_margin_check d hd3 (by omega)
  have hphi : fastPhi d = d.totient := fastPhi_eq_totient (by omega) (by omega)
  change case2aMarginPredAux (fastPhi d) d = true at hspec
  rw [hphi] at hspec
  unfold case2aMarginPredAux at hspec
  have h1234 := (Bool.and_eq_true _ _).mp hspec
  have h5 : c2a_errlo_ph d.totient d ≤ c2a_lhs_ph d.totient d := decide_eq_true_eq.mp h1234.2
  have h123 := (Bool.and_eq_true _ _).mp h1234.1
  have h4 : c2a_rhs_ph d.totient d ≤ c2a_lhs_ph d.totient d := decide_eq_true_eq.mp h123.2
  have h12 := (Bool.and_eq_true _ _).mp h123.1
  have h3 : (d.totient - 1) * logHi (qmaxNat d) ≤ d.totient * logLo d := decide_eq_true_eq.mp h12.2
  have h1' := (Bool.and_eq_true _ _).mp h12.1
  have h2 : (min d.totient 32) % 2 = 0 := decide_eq_true_eq.mp h1'.2
  have h1 : 2 ≤ d.totient := decide_eq_true_eq.mp h1'.1
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma ceil_div_cast_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ ((a + (b - 1)) / b) * b := by
    have := Nat.lt_div_mul_add hb (a := a + (b - 1))
    omega
  exact_mod_cast h1

private lemma floor_div_cast_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma div_add_one_gt (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a < (a / b + 1) * b := by
    calc a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
      _ < b * (a / b) + b := Nat.add_lt_add_left (Nat.mod_lt a hb) _
      _ = (a / b + 1) * b := by ring
  exact_mod_cast h

private lemma case2a_p123_aux {d : ℕ} (hd3 : 3 ≤ d) (hd175 : d ≤ 175)
    {x : ℝ} (hx : 340000 ≤ x) :
    let ph := d.totient
    let cNat := min ph 32
    let c : ℝ := (cNat : ℝ)
    let δ : ℝ := c / Real.sqrt x
    let qm := qmaxNat d
    let bl := logLo (cNat / 2)
    let bh := logHi (cNat / 2)
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qm : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qm : ℝ) + 11.232
    let β : ℝ := Real.log (c / 2)
    583 ≤ Real.sqrt x ∧ δ ≤ (c2a_d0h ph : ℝ) / 1000000 ∧ δ ≤ 0.055 ∧
    (bl : ℝ) / 1000000 ≤ β ∧ β ≤ (bh : ℝ) / 1000000 ∧
    (β ^ 2 / (2 * Real.pi) + 0.416 * β + (1.922 * Real.log (qm : ℝ) - β * Real.log (qm : ℝ) / Real.pi) + 11.232) ≤ (c2a_p123c ph d : ℝ) / 1000000 ∧
    ((Real.log (qm : ℝ) - β) / (2 * Real.pi) - 0.208) ≤ (c2a_lpos ph d : ℝ) / 1000000 ∧
    p123 / Real.sqrt x ≤ ((c2a_p123L0 ph d : ℝ) / 1000000) / 583 := by
  intro ph cNat c δ qm bl bh p123 β
  set L0h : ℕ := 12736719
  set Dql := logLo qm
  set Dqh := logHi qm
  set S : ℕ := 1000000
  set p123_c_S : ℕ := c2a_p123c ph d
  set dq_term_S : ℕ := (Dqh * 1000 + 6282) / 6283
  set bl_term_S : ℕ := (bl * 10000) / 62832 + 208000
  set l_pos_S : ℕ := c2a_lpos ph d
  set p123_L0_S : ℕ := c2a_p123L0 ph d
  set d0h : ℕ := c2a_d0h ph
  obtain ⟨h2ph, hc_even, _, _, _⟩ := part2_case2a_margin_facts hd3 hd175
  have h583 : (583 : ℝ) ≤ Real.sqrt x := by
    calc (583 : ℝ) = Real.sqrt (583 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith only [hx])
  have hc_ge2 : 2 ≤ cNat := Nat.le_min.mpr ⟨h2ph, by norm_num⟩
  have hc_pos : (0 : ℝ) < c := by positivity
  have hc_le32 : c ≤ 32 := by dsimp [c, cNat]; exact_mod_cast Nat.min_le_right ph 32
  have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hd0h_ge : c / 583 ≤ (d0h : ℝ) / (S : ℝ) := by
    have hc := ceil_div_cast_ge (cNat * S) 583 (by norm_num)
    have hd0h_nat : d0h = (cNat * S + 582) / 583 := rfl
    calc c / 583 = ((cNat * S : ℕ) : ℝ) / 583 / (S : ℝ) := by dsimp [c, S]; push_cast; ring
      _ ≤ (((cNat * S + 582) / 583 : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (by positivity)
      _ = (d0h : ℝ) / (S : ℝ) := by rw [← hd0h_nat]
  have hδ_le_d0h : δ ≤ (d0h : ℝ) / (S : ℝ) := by
    calc δ = c / Real.sqrt x := rfl
      _ ≤ c / 583 := div_le_div_of_nonneg_left hc_pos.le (by norm_num) h583
      _ ≤ (d0h : ℝ) / (S : ℝ) := hd0h_ge
  have hδ_le_055 : δ ≤ 0.055 := by
    calc δ ≤ c / 583 := div_le_div_of_nonneg_left hc_pos.le (by norm_num) h583
      _ ≤ 32 / 583 := div_le_div_of_nonneg_right hc_le32 (by norm_num)
      _ ≤ 0.055 := by norm_num
  have hchalf_eq : ((cNat / 2 : ℕ) : ℝ) = c / 2 := by
    have hmod : cNat = 2 * (cNat / 2) := by omega
    have := congrArg (fun n : ℕ => (n : ℝ)) hmod
    push_cast at this
    linarith only [this]
  have hchalf_ge1 : 1 ≤ cNat / 2 := by omega
  obtain ⟨hbl_le, hbh_ge⟩ := logLo_le_log_le_logHi hchalf_ge1
  rw [hchalf_eq] at hbl_le hbh_ge
  have hbl_nonneg : 0 ≤ (bl : ℝ) / (S : ℝ) := by exact_mod_cast (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hqm_ge1 : 1 ≤ qm := by
    dsimp [qm, qmaxNat]
    split_ifs with h4
    · omega
    · omega
  obtain ⟨hDql_le, hDqh_ge⟩ := logLo_le_log_le_logHi hqm_ge1
  have hpi := case2a_pi_bounds
  have hDql_nonneg : 0 ≤ Real.log (qm : ℝ) := Real.log_nonneg (by exact_mod_cast hqm_ge1)
  have hβ_nonneg : 0 ≤ β := by linarith only [hbl_nonneg, hbl_le]
  -- p123_c_S bound
  have hp123c : (β ^ 2 / (2 * Real.pi) + 0.416 * β + (1.922 * Real.log (qm : ℝ) - β * Real.log (qm : ℝ) / Real.pi) + 11.232) ≤ (p123_c_S : ℝ) / (S : ℝ) := by
    have hbt1 : β ^ 2 / (2 * Real.pi) ≤ ((bh * bh + 6282999) / 6283000 : ℕ) / (S : ℝ) := by
      have hbh_sq : β ^ 2 ≤ ((bh : ℝ) / 1000000) ^ 2 :=
        sq_le_sq' (by linarith only [hβ_nonneg, hbh_ge]) hbh_ge
      have hdiv : β ^ 2 / (2 * Real.pi) ≤ ((bh : ℝ) ^ 2 / 6283000) / 1000000 := by
        calc β ^ 2 / (2 * Real.pi) ≤ ((bh : ℝ) / 1000000) ^ 2 / 6.283 := div_le_div₀ (by positivity) hbh_sq (by norm_num) hpi.2.2.2.1.le
          _ = ((bh : ℝ) ^ 2 / 6283000) / 1000000 := by ring
      have hcd := ceil_div_cast_ge (bh * bh) 6283000 (by norm_num)
      have h1 : ((bh : ℝ) ^ 2 / 6283000) ≤ (((bh * bh + 6282999) / 6283000 : ℕ) : ℝ) := by
        calc (bh : ℝ) ^ 2 / 6283000 = ((bh * bh : ℕ) : ℝ) / 6283000 := by push_cast; ring
          _ ≤ (((bh * bh + 6282999) / 6283000 : ℕ) : ℝ) := hcd
      exact hdiv.trans (div_le_div_of_nonneg_right h1 (by norm_num))
    have hbt2 : 0.416 * β ≤ ((416 * bh + 999) / 1000 : ℕ) / (S : ℝ) := by
      have hcd := ceil_div_cast_ge (416 * bh) 1000 (by norm_num)
      push_cast at hcd
      have h1 : 0.416 * ((bh : ℝ) / 1000000) = ((416 * (bh : ℝ)) / 1000) / 1000000 := by ring
      dsimp [S] at hbh_ge ⊢
      nlinarith only [hbh_ge, h1, hcd]
    have hbt3 : 1.922 * Real.log (qm : ℝ) - β * Real.log (qm : ℝ) / Real.pi ≤
        ((if 1922 * Dqh * 31416 ≥ bl * Dql * 10 then
          (1922 * Dqh * 31416 - bl * Dql * 10 + 31415999) / 31416000
         else 0) : ℕ) / (S : ℝ) := by
      have hmul : (bl : ℝ) / 1000000 * ((Dql : ℝ) / 1000000) ≤ β * Real.log (qm : ℝ) :=
        mul_le_mul hbl_le hDql_le (by positivity) hβ_nonneg
      have hdivpi : ((bl : ℝ) * (Dql : ℝ) / 1000000000000) / 3.1416 ≤ β * Real.log (qm : ℝ) / Real.pi := by
        calc ((bl : ℝ) * (Dql : ℝ) / 1000000000000) / 3.1416
            = ((bl : ℝ) / 1000000 * ((Dql : ℝ) / 1000000)) / 3.1416 := by ring
          _ ≤ (β * Real.log (qm : ℝ)) / 3.1416 := div_le_div_of_nonneg_right hmul (by norm_num)
          _ ≤ (β * Real.log (qm : ℝ)) / Real.pi := div_le_div_of_nonneg_left (mul_nonneg hβ_nonneg hDql_nonneg) Real.pi_pos hpi.2.1.le
      have hmain : 1.922 * Real.log (qm : ℝ) - β * Real.log (qm : ℝ) / Real.pi ≤
          ((1922 * (Dqh : ℝ) * 31416 - (bl : ℝ) * (Dql : ℝ) * 10) / 31416000) / 1000000 := by
        have h1 : 1.922 * Real.log (qm : ℝ) ≤ 1.922 * ((Dqh : ℝ) / 1000000) := by linarith only [hDqh_ge]
        have heq : 1.922 * ((Dqh : ℝ) / 1000000) - ((bl : ℝ) * (Dql : ℝ) / 1000000000000) / 3.1416 =
            ((1922 * (Dqh : ℝ) * 31416 - (bl : ℝ) * (Dql : ℝ) * 10) / 31416000) / 1000000 := by ring
        linarith only [h1, hdivpi, heq]
      split_ifs with hcond
      · have hcd := ceil_div_cast_ge (1922 * Dqh * 31416 - bl * Dql * 10) 31416000 (by norm_num)
        have hcast : ((1922 * Dqh * 31416 - bl * Dql * 10 : ℕ) : ℝ) =
            1922 * (Dqh : ℝ) * 31416 - (bl : ℝ) * (Dql : ℝ) * 10 := by
          rw [Nat.cast_sub hcond]; push_cast; ring
        rw [hcast] at hcd
        exact hmain.trans (div_le_div_of_nonneg_right hcd (by norm_num))
      · have hle0 : 1922 * (Dqh : ℝ) * 31416 - (bl : ℝ) * (Dql : ℝ) * 10 ≤ 0 := by
          have : 1922 * Dqh * 31416 < bl * Dql * 10 := Nat.lt_of_not_le hcond
          have : (1922 * Dqh * 31416 : ℝ) ≤ (bl * Dql * 10 : ℝ) := by exact_mod_cast this.le
          linarith only [this]
        have : ((1922 * (Dqh : ℝ) * 31416 - (bl : ℝ) * (Dql : ℝ) * 10) / 31416000) / 1000000 ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
          exact div_nonpos_of_nonpos_of_nonneg hle0 (by norm_num)
        simpa using hmain.trans this
    have hbt4 : (11.232 : ℝ) = ((11232000 : ℕ) : ℝ) / (S : ℝ) := by norm_num [S]
    have hp123c_nat : p123_c_S =
        (if 1922 * Dqh * 31416 ≥ bl * Dql * 10 then
          (1922 * Dqh * 31416 - bl * Dql * 10 + 31415999) / 31416000
         else 0) +
        (bh * bh + 6282999) / 6283000 + (416 * bh + 999) / 1000 + 11232000 := rfl
    rw [hp123c_nat, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    rw [add_div, add_div, add_div]
    linarith only [hbt1, hbt2, hbt3, hbt4]
  -- l_pos_S bound
  have hlpos : ((Real.log (qm : ℝ) - β) / (2 * Real.pi) - 0.208) ≤ (l_pos_S : ℝ) / (S : ℝ) := by
    have hq_le : Real.log (qm : ℝ) / (2 * Real.pi) ≤ (dq_term_S : ℝ) / (S : ℝ) := by
      have h1 : Real.log (qm : ℝ) / (2 * Real.pi) ≤ ((Dqh : ℝ) * 1000 / 6283) / 1000000 := by
        calc Real.log (qm : ℝ) / (2 * Real.pi) ≤ ((Dqh : ℝ) / 1000000) / 6.283 :=
              div_le_div₀ (by positivity) hDqh_ge (by norm_num) hpi.2.2.2.1.le
          _ = ((Dqh : ℝ) * 1000 / 6283) / 1000000 := by ring
      have hcd := ceil_div_cast_ge (Dqh * 1000) 6283 (by norm_num)
      push_cast at hcd
      exact h1.trans (div_le_div_of_nonneg_right hcd (by norm_num))
    have hb_ge : (bl_term_S : ℝ) / (S : ℝ) ≤ β / (2 * Real.pi) + 0.208 := by
      have hfd := floor_div_cast_le (bl * 10000) 62832 (by norm_num)
      push_cast at hfd
      have h1 : (((bl * 10000) / 62832 : ℕ) : ℝ) / 1000000 ≤ ((bl : ℝ) / 1000000) / 6.2832 := by
        calc (((bl * 10000) / 62832 : ℕ) : ℝ) / 1000000 ≤ (((bl : ℝ) * 10000) / 62832) / 1000000 := div_le_div_of_nonneg_right hfd (by norm_num)
          _ = ((bl : ℝ) / 1000000) / 6.2832 := by ring
      have h2 : ((bl : ℝ) / 1000000) / 6.2832 ≤ β / (2 * Real.pi) :=
        div_le_div₀ hβ_nonneg hbl_le (by positivity) hpi.2.2.2.2.le
      have h3 : (bl_term_S : ℝ) / (S : ℝ) = (((bl * 10000) / 62832 : ℕ) : ℝ) / 1000000 + 0.208 := by
        dsimp only [bl_term_S, S]; push_cast; ring
      linarith only [h1, h2, h3]
    have hsub : (Real.log (qm : ℝ) - β) / (2 * Real.pi) - 0.208 ≤ (dq_term_S : ℝ) / (S : ℝ) - (bl_term_S : ℝ) / (S : ℝ) := by
      have hsep : (Real.log (qm : ℝ) - β) / (2 * Real.pi) - 0.208 = Real.log (qm : ℝ) / (2 * Real.pi) - (β / (2 * Real.pi) + 0.208) := by ring
      linarith only [hsep, hq_le, hb_ge]
    have hlpos_nat : l_pos_S = if dq_term_S ≥ bl_term_S then dq_term_S - bl_term_S else 0 := rfl
    rw [hlpos_nat]
    split_ifs with hge
    · rw [Nat.cast_sub hge]
      linarith only [hsub, show ((dq_term_S : ℝ) - (bl_term_S : ℝ)) / (S : ℝ) = (dq_term_S : ℝ) / (S : ℝ) - (bl_term_S : ℝ) / (S : ℝ) from by ring]
    · have : (dq_term_S : ℝ) ≤ (bl_term_S : ℝ) := by exact_mod_cast (Nat.lt_of_not_le hge).le
      have : (dq_term_S : ℝ) / (S : ℝ) - (bl_term_S : ℝ) / (S : ℝ) ≤ 0 := by linarith only [div_le_div_of_nonneg_right this hS_pos.le]
      simpa using hsub.trans this
  -- p123 / sqrt x bound
  have hp123_div : p123 / Real.sqrt x ≤ ((p123_L0_S : ℝ) / (S : ℝ)) / 583 := by
    have hx_pos : 0 < x := by linarith only [hx]
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
    have hrw := part2_case2a_p123_rewrite (d := d) hc_pos hx_pos
    have hp123_le : p123 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + ((l_pos_S : ℝ) / (S : ℝ)) * Real.log x + (p123_c_S : ℝ) / (S : ℝ) := by
      have hl1 := hlpos
      have hp1 := hp123c
      dsimp only [β, c, cNat, ph, qm] at hl1 hp1
      dsimp only [p123, δ, c, cNat, ph, qm]
      rw [hrw]
      nlinarith only [hl1, hp1, hlogx_nonneg]
    have hdiv_le : p123 / Real.sqrt x ≤
        ((Real.log x) ^ 2 / Real.sqrt x) / (8 * Real.pi) +
        ((l_pos_S : ℝ) / (S : ℝ)) * (Real.log x / Real.sqrt x) +
        ((p123_c_S : ℝ) / (S : ℝ)) / Real.sqrt x := by
      have hmul := div_le_div_of_nonneg_right hp123_le hsx_pos.le
      calc p123 / Real.sqrt x ≤ ((Real.log x) ^ 2 / (8 * Real.pi) + ((l_pos_S : ℝ) / (S : ℝ)) * Real.log x + (p123_c_S : ℝ) / (S : ℝ)) / Real.sqrt x := hmul
        _ = ((Real.log x) ^ 2 / Real.sqrt x) / (8 * Real.pi) + ((l_pos_S : ℝ) / (S : ℝ)) * (Real.log x / Real.sqrt x) + ((p123_c_S : ℝ) / (S : ℝ)) / Real.sqrt x := by ring
    have ha2 := log_pow_div_sqrt_anti 2 (by decide) (le_refl (340000 : ℝ)) hx
    have ha1 := log_pow_div_sqrt_anti 1 (by decide) (le_refl (340000 : ℝ)) hx
    simp only [pow_one] at ha1
    have hs0 : (583 : ℝ) ≤ Real.sqrt 340000 := by
      calc (583 : ℝ) = Real.sqrt (583 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 340000 := Real.sqrt_le_sqrt (by norm_num)
    obtain ⟨_, hL0h_ge⟩ := logLo_le_log_le_logHi (n := 340000) (by norm_num)
    rw [logHi_340000_eq] at hL0h_ge
    have hL0_nonneg : 0 ≤ Real.log (340000 : ℝ) := Real.log_nonneg (by norm_num)
    have hq2 : ((Real.log x) ^ 2 / Real.sqrt x) / (8 * Real.pi) ≤
        ((((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 : ℕ) / (S : ℝ) / 583 := by
      have hsq : Real.log (340000 : ℝ) ^ 2 ≤ ((L0h : ℝ) / 1000000) ^ 2 :=
        sq_le_sq' (by linarith only [hL0_nonneg, hL0h_ge]) hL0h_ge
      have h1 : ((Real.log x) ^ 2 / Real.sqrt x) / (8 * Real.pi) ≤ (((L0h : ℝ) ^ 2 / 1000000 * 1000 / 25132) / 1000000) / 583 := by
        calc ((Real.log x) ^ 2 / Real.sqrt x) / (8 * Real.pi)
            ≤ (Real.log 340000 ^ 2 / Real.sqrt 340000) / (8 * Real.pi) := div_le_div_of_nonneg_right ha2 (by positivity)
          _ ≤ (((L0h : ℝ) / 1000000) ^ 2 / 583) / 25.132 :=
              div_le_div₀ (by positivity) (div_le_div₀ (by positivity) hsq (by norm_num) hs0) (by norm_num) (by linarith only [hpi.2.2.1])
          _ = (((L0h : ℝ) ^ 2 / 1000000 * 1000 / 25132) / 1000000) / 583 := by ring
      have hc1 := ceil_div_cast_ge (L0h * L0h) 1000000 (by norm_num)
      have hc2 := ceil_div_cast_ge (((L0h * L0h + 999999) / 1000000) * 1000) 25132 (by norm_num)
      have h2 : (L0h : ℝ) ^ 2 / 1000000 * 1000 / 25132 ≤ ((((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 : ℕ) := by
        have hstep1 : (L0h : ℝ) ^ 2 / 1000000 ≤ (((L0h * L0h + 999999) / 1000000 : ℕ) : ℝ) := by
          calc (L0h : ℝ) ^ 2 / 1000000 = ((L0h * L0h : ℕ) : ℝ) / 1000000 := by push_cast; ring
            _ ≤ (((L0h * L0h + 999999) / 1000000 : ℕ) : ℝ) := hc1
        have hstep2 : (((L0h * L0h + 999999) / 1000000 : ℕ) : ℝ) * 1000 / 25132 ≤
            ((((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 : ℕ) := by
          calc (((L0h * L0h + 999999) / 1000000 : ℕ) : ℝ) * 1000 / 25132
              = ((((L0h * L0h + 999999) / 1000000) * 1000 : ℕ) : ℝ) / 25132 := by push_cast; ring
            _ ≤ _ := hc2
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 (by norm_num)) (by norm_num)).trans hstep2
      exact h1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 (by norm_num)) (by norm_num))
    have hq1 : ((l_pos_S : ℝ) / (S : ℝ)) * (Real.log x / Real.sqrt x) ≤
        (((l_pos_S * L0h + 999999) / 1000000 : ℕ) : ℝ) / (S : ℝ) / 583 := by
      have h1 : ((l_pos_S : ℝ) / (S : ℝ)) * (Real.log x / Real.sqrt x) ≤ (((l_pos_S : ℝ) * (L0h : ℝ) / 1000000) / 1000000) / 583 := by
        have hm : Real.log x / Real.sqrt x ≤ ((L0h : ℝ) / 1000000) / 583 := by
          calc Real.log x / Real.sqrt x ≤ Real.log 340000 / Real.sqrt 340000 := ha1
            _ ≤ ((L0h : ℝ) / 1000000) / 583 := div_le_div₀ (by positivity) hL0h_ge (by norm_num) hs0
        calc ((l_pos_S : ℝ) / (S : ℝ)) * (Real.log x / Real.sqrt x)
            ≤ ((l_pos_S : ℝ) / 1000000) * (((L0h : ℝ) / 1000000) / 583) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = (((l_pos_S : ℝ) * (L0h : ℝ) / 1000000) / 1000000) / 583 := by ring
      have hc1 := ceil_div_cast_ge (l_pos_S * L0h) 1000000 (by norm_num)
      have h2 : (l_pos_S : ℝ) * (L0h : ℝ) / 1000000 ≤ (((l_pos_S * L0h + 999999) / 1000000 : ℕ) : ℝ) := by
        calc (l_pos_S : ℝ) * (L0h : ℝ) / 1000000 = ((l_pos_S * L0h : ℕ) : ℝ) / 1000000 := by push_cast; ring
          _ ≤ (((l_pos_S * L0h + 999999) / 1000000 : ℕ) : ℝ) := hc1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h2 (by norm_num)) (by norm_num))
    have hq0 : ((p123_c_S : ℝ) / (S : ℝ)) / Real.sqrt x ≤ ((p123_c_S : ℝ) / (S : ℝ)) / 583 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h583
    have hpL0_nat : p123_L0_S =
        (((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 +
        (l_pos_S * L0h + 999999) / 1000000 + p123_c_S + 2000 := rfl
    have hsplit : ((p123_L0_S : ℝ) / (S : ℝ)) / 583 =
        ((((L0h * L0h + 999999) / 1000000) * 1000 + 25131) / 25132 : ℕ) / (S : ℝ) / 583 +
        (((l_pos_S * L0h + 999999) / 1000000 : ℕ) : ℝ) / (S : ℝ) / 583 +
        ((p123_c_S : ℝ) / (S : ℝ)) / 583 + ((2000 : ℝ) / (S : ℝ)) / 583 := by
      rw [hpL0_nat]; push_cast; ring
    linarith only [hdiv_le, hq2, hq1, hq0, hsplit]
  exact ⟨h583, hδ_le_d0h, hδ_le_055, hbl_le, hbh_ge, hp123c, hlpos, hp123_div⟩

private lemma case2a_extra_aux {d : ℕ} (hd3 : 3 ≤ d) (hd175 : d ≤ 175)
    {x : ℝ} (hx : 340000 ≤ x) :
    let ph := d.totient
    let c : ℝ := ((min ph 32 : ℕ) : ℝ)
    let δ : ℝ := c / Real.sqrt x
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    extra / Real.sqrt x ≤ (c2a_add ph d : ℝ) / 1000000 ∧
    (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x ≤
      (((logHi d * 1000 / 693147 + 1) * (12736719 / 1000 + 1) + 582) / 583 : ℕ) / 1000000 := by
  intro ph c δ extra
  set cNat := min ph 32
  set qm := qmaxNat d
  set L0h : ℕ := 12736719
  set Dh := logHi d
  set Dqh := logHi qm
  set S : ℕ := 1000000
  set d0h : ℕ := c2a_d0h ph
  set low_ref_S : ℕ := c2a_low_ref d
  set triv_euler_S : ℕ := c2a_triv_euler ph d
  set add_S : ℕ := c2a_add ph d
  have haux := case2a_p123_aux hd3 hd175 hx
  obtain ⟨h583, hδ_le_d0h, _, _, _, _, _, _⟩ := haux
  have hqm_ge1 : 1 ≤ qm := by
    dsimp [qm, qmaxNat]; split_ifs <;> omega
  obtain ⟨_, hDqh_ge⟩ := logLo_le_log_le_logHi hqm_ge1
  obtain ⟨_, hDh_ge⟩ := logLo_le_log_le_logHi (by omega : 1 ≤ d)
  obtain ⟨_, hL0h_ge⟩ := logLo_le_log_le_logHi (n := 340000) (by norm_num)
  rw [logHi_340000_eq] at hL0h_ge
  have hd_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have heuler_fac : 5 + Real.log (d : ℝ) / Real.log 2 ≤ ((5000000 + (Dh * 1000000 + 693146) / 693147 : ℕ) : ℝ) / (S : ℝ) := by
    have h1 : Real.log (d : ℝ) / Real.log 2 ≤ ((Dh : ℝ) / 1000000) / 0.693147 :=
      div_le_div₀ (by positivity) hDh_ge (by norm_num) hlog2.le
    have hcd := ceil_div_cast_ge (Dh * 1000000) 693147 (by norm_num)
    push_cast at hcd
    have h2 : ((Dh : ℝ) / 1000000) / 0.693147 = ((Dh : ℝ) * 1000000 / 693147) / 1000000 := by ring
    have h3 : ((5000000 + (Dh * 1000000 + 693146) / 693147 : ℕ) : ℝ) / (S : ℝ) =
        5 + (((Dh * 1000000 + 693146) / 693147 : ℕ) : ℝ) / 1000000 := by
      dsimp only [S]; push_cast; ring
    linarith only [h1, h2, h3, hcd]
  have ha1 := log_pow_div_sqrt_anti 1 (by decide) (le_refl (340000 : ℝ)) hx
  simp only [pow_one] at ha1
  have hs0 : (583 : ℝ) ≤ Real.sqrt 340000 := by
    calc (583 : ℝ) = Real.sqrt (583 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 340000 := Real.sqrt_le_sqrt (by norm_num)
  have hL0_nonneg : 0 ≤ Real.log (340000 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogx_div : (Real.log x + 2 * δ) / Real.sqrt x ≤ (((L0h + 2 * d0h + 999999) / 1000000 : ℕ) : ℝ) / 583 := by
    have h1 : Real.log x / Real.sqrt x ≤ ((L0h : ℝ) / 1000000) / 583 := by
      calc Real.log x / Real.sqrt x ≤ Real.log 340000 / Real.sqrt 340000 := ha1
        _ ≤ ((L0h : ℝ) / 1000000) / 583 := div_le_div₀ (by positivity) hL0h_ge (by norm_num) hs0
    have h2 : 2 * δ / Real.sqrt x ≤ (2 * ((d0h : ℝ) / 1000000)) / 583 :=
      div_le_div₀ (by positivity) (by linarith only [hδ_le_d0h]) (by norm_num) h583
    have hcd := ceil_div_cast_ge (L0h + 2 * d0h) 1000000 (by norm_num)
    have h3 : ((L0h : ℝ) / 1000000 + 2 * ((d0h : ℝ) / 1000000)) ≤ (((L0h + 2 * d0h + 999999) / 1000000 : ℕ) : ℝ) := by
      calc (L0h : ℝ) / 1000000 + 2 * ((d0h : ℝ) / 1000000) = ((L0h + 2 * d0h : ℕ) : ℝ) / 1000000 := by push_cast; ring
        _ ≤ (((L0h + 2 * d0h + 999999) / 1000000 : ℕ) : ℝ) := hcd
    have hadd : (Real.log x + 2 * δ) / Real.sqrt x = Real.log x / Real.sqrt x + 2 * δ / Real.sqrt x := by ring
    linarith only [hadd, h1, h2, div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 583)]
  have hpart1 : extra / Real.sqrt x ≤ (add_S : ℝ) / (S : ℝ) := by
    have hlow : (3 / 2 : ℝ) * (2.62 * Real.log (qm : ℝ) + 11.78) + 0.012 ≤ ((low_ref_S + 20000 : ℕ) : ℝ) / (S : ℝ) := by
      have hcd := ceil_div_cast_ge (393 * Dqh) 100 (by norm_num)
      push_cast at hcd
      have h1 : 3.93 * Real.log (qm : ℝ) ≤ ((393 * Dqh + 99) / 100 : ℕ) / (S : ℝ) := by
        have : 3.93 * Real.log (qm : ℝ) ≤ (393 * (Dqh : ℝ) / 100) / 1000000 := by linarith only [hDqh_ge]
        exact this.trans (div_le_div_of_nonneg_right hcd (by norm_num))
      have hlow_nat : low_ref_S = (393 * Dqh + 99) / 100 + 17680000 := rfl
      have h2 : ((low_ref_S + 20000 : ℕ) : ℝ) / (S : ℝ) = ((393 * Dqh + 99) / 100 : ℕ) / (S : ℝ) + 17.70 := by
        rw [hlow_nat]; dsimp only [S]; push_cast; ring
      linarith only [h1, h2]
    have htriv : (5 + Real.log (d : ℝ) / Real.log 2) * ((Real.log x + 2 * δ) / Real.sqrt x) ≤ ((triv_euler_S : ℕ) : ℝ) / (S : ℝ) / 583 := by
      have hnn1 : 0 ≤ 5 + Real.log (d : ℝ) / Real.log 2 := by positivity
      have hnn2 : 0 ≤ (Real.log x + 2 * δ) / Real.sqrt x :=
        div_nonneg (add_nonneg (Real.log_nonneg (by linarith only [hx]))
          (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg x)))) (Real.sqrt_nonneg x)
      have hm := mul_le_mul heuler_fac hlogx_div hnn2 (by positivity)
      have htriv_nat : triv_euler_S = (5000000 + (Dh * 1000000 + 693146) / 693147) * ((L0h + 2 * d0h + 999999) / 1000000) := rfl
      rw [htriv_nat, Nat.cast_mul]; dsimp only [S] at hm ⊢
      exact hm.trans_eq (by ring)
    have hsplit : extra / Real.sqrt x =
        ((3 / 2 : ℝ) * (2.62 * Real.log (qm : ℝ) + 11.78) + 0.012) / Real.sqrt x +
        (5 + Real.log (d : ℝ) / Real.log 2) * ((Real.log x + 2 * δ) / Real.sqrt x) := by
      dsimp only [extra]; ring
    have hcd := ceil_div_cast_ge (low_ref_S + triv_euler_S + 20000) 583 (by norm_num)
    have hdiv1 : ((3 / 2 : ℝ) * (2.62 * Real.log (qm : ℝ) + 11.78) + 0.012) / Real.sqrt x ≤
        ((low_ref_S + 20000 : ℕ) : ℝ) / (S : ℝ) / 583 :=
      (div_le_div_of_nonneg_right hlow (Real.sqrt_nonneg x)).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h583)
    have hcombine : ((low_ref_S + 20000 : ℕ) : ℝ) / (S : ℝ) / 583 + ((triv_euler_S : ℕ) : ℝ) / (S : ℝ) / 583 ≤ (add_S : ℝ) / (S : ℝ) := by
      have hsum_eq : ((low_ref_S + 20000 : ℕ) : ℝ) / (S : ℝ) / 583 + ((triv_euler_S : ℕ) : ℝ) / (S : ℝ) / 583 =
          (((low_ref_S + triv_euler_S + 20000 : ℕ) : ℝ) / 583) / (S : ℝ) := by
        push_cast; ring
      have hadd_nat : add_S = (low_ref_S + triv_euler_S + 20000 + 582) / 583 := rfl
      rw [hsum_eq, hadd_nat]
      exact div_le_div_of_nonneg_right hcd (by positivity)
    linarith only [hsplit, hdiv1, htriv, hcombine]
  have hpart2 : (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x ≤
      (((Dh * 1000 / 693147 + 1) * (L0h / 1000 + 1) + 582) / 583 : ℕ) / (S : ℝ) := by
    have hf1 : Real.log (d : ℝ) / Real.log 2 ≤ ((Dh * 1000 / 693147 + 1 : ℕ) : ℝ) / 1000 := by
      have h1 : Real.log (d : ℝ) / Real.log 2 ≤ ((Dh : ℝ) / 1000000) / 0.693147 :=
        div_le_div₀ (by positivity) hDh_ge (by norm_num) hlog2.le
      have hlt := div_add_one_gt (Dh * 1000) 693147 (by norm_num)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hlt
      have h2 : ((Dh : ℝ) / 1000000) / 0.693147 = ((Dh * 1000 : ℝ) / 693147) / 1000 := by ring
      linarith only [h1, h2, hlt]
    have hf2 : Real.log x / Real.sqrt x ≤ (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) / 583 := by
      have h1 : Real.log x / Real.sqrt x ≤ ((L0h : ℝ) / 1000000) / 583 := by
        calc Real.log x / Real.sqrt x ≤ Real.log 340000 / Real.sqrt 340000 := ha1
          _ ≤ ((L0h : ℝ) / 1000000) / 583 := div_le_div₀ (by positivity) hL0h_ge (by norm_num) hs0
      have hlt := div_add_one_gt L0h 1000 (by norm_num)
      have hlt_div : ((L0h : ℝ) / 1000 / 1000) / 583 ≤ (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) / 583 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlt.le (by norm_num)) (by norm_num)
      have h2 : ((L0h : ℝ) / 1000000) / 583 = ((L0h : ℝ) / 1000 / 1000) / 583 := by ring
      linarith only [h1, h2, hlt_div]
    have hmul : (Real.log (d : ℝ) / Real.log 2) * (Real.log x / Real.sqrt x) ≤
        (((Dh * 1000 / 693147 + 1 : ℕ) : ℝ) * ((L0h / 1000 + 1 : ℕ) : ℝ)) / 583 / (S : ℝ) := by
      have hm := mul_le_mul hf1 hf2 (div_nonneg (Real.log_nonneg (by linarith only [hx])) (Real.sqrt_nonneg x)) (by positivity)
      simpa only [S, Nat.cast_ofNat] using hm.trans_eq (by ring)
    have hcd := ceil_div_cast_ge ((Dh * 1000 / 693147 + 1) * (L0h / 1000 + 1)) 583 (by norm_num)
    push_cast at hcd
    have hfinal : (((Dh * 1000 / 693147 + 1 : ℕ) : ℝ) * ((L0h / 1000 + 1 : ℕ) : ℝ)) / 583 / (S : ℝ) ≤
        (((Dh * 1000 / 693147 + 1) * (L0h / 1000 + 1) + 582) / 583 : ℕ) / (S : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcd
    have hassoc : (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x =
        (Real.log (d : ℝ) / Real.log 2) * (Real.log x / Real.sqrt x) := by ring
    rw [hassoc]
    exact hmul.trans hfinal
  exact ⟨hpart1, hpart2⟩

private lemma case2a_lhs_aux {d : ℕ} (hd3 : 3 ≤ d) (hd175 : d ≤ 175)
    {x : ℝ} (hx : 340000 ≤ x) :
    let ph := d.totient
    let c : ℝ := ((min ph 32 : ℕ) : ℝ)
    let β : ℝ := Real.log (c / 2)
    (c2a_lhs_ph ph d : ℝ) / 1000000 ≤
      (ph : ℝ) * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
      ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qmaxNat d : ℝ)) / (2 * Real.pi) * Real.log x +
      ((ph : ℝ) - 1) * (β / (2 * Real.pi) + 0.208) * Real.log x := by
  intro ph c β
  set cNat := min ph 32
  set qm := qmaxNat d
  set L0l : ℕ := 12736696
  set Dl := logLo d
  set Dqh := logHi qm
  set bl := logLo (cNat / 2)
  set S : ℕ := 1000000
  set lhs_L_S : ℕ := c2a_lhs_L ph d
  set lhs_ph_full : ℕ := c2a_lhs_ph ph d
  obtain ⟨h2ph, hc_even, hpd, _, _⟩ := part2_case2a_margin_facts hd3 hd175
  have hpi := case2a_pi_bounds
  have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  obtain ⟨hL0l_le, _⟩ := logLo_le_log_le_logHi (n := 340000) (by norm_num)
  rw [logLo_340000_eq] at hL0l_le
  have hL0l_le_x : (L0l : ℝ) / (S : ℝ) ≤ Real.log x := hL0l_le.trans (Real.log_le_log (by norm_num) hx)
  have hL0l_nonneg : 0 ≤ (L0l : ℝ) / (S : ℝ) := by positivity
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  obtain ⟨hDl_le, _⟩ := logLo_le_log_le_logHi (by omega : 1 ≤ d)
  have hqm_ge1 : 1 ≤ qm := by dsimp [qm, qmaxNat]; split_ifs <;> omega
  obtain ⟨_, hDqh_ge⟩ := logLo_le_log_le_logHi hqm_ge1
  have hc_ge2 : 2 ≤ cNat := Nat.le_min.mpr ⟨h2ph, by norm_num⟩
  have hchalf_eq : ((cNat / 2 : ℕ) : ℝ) = c / 2 := by
    have hmod : cNat = 2 * (cNat / 2) := by omega
    have := congrArg (fun n : ℕ => (n : ℝ)) hmod
    push_cast at this; linarith only [this]
  obtain ⟨hbl_le, _⟩ := logLo_le_log_le_logHi (by omega : 1 ≤ cNat / 2)
  rw [hchalf_eq] at hbl_le
  have hbl_nonneg : 0 ≤ (bl : ℝ) / (S : ℝ) := by positivity
  have hph1 : (0 : ℝ) ≤ (ph : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (ph : ℝ) := by exact_mod_cast (by omega : 1 ≤ ph)
    linarith only [this]
  have hterm1 : (750000 * (ph : ℝ)) / (S : ℝ) = (ph : ℝ) * (3 / 4 : ℝ) := by dsimp only [S]; push_cast; ring
  have hterm2 : ((if ph * Dl ≥ (ph - 1) * Dqh then ((ph * Dl - (ph - 1) * Dqh) * 10000) / 62832 else 0 : ℕ) : ℝ) / (S : ℝ) ≤
      ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) := by
    rw [if_pos hpd]
    have hfd := floor_div_cast_le ((ph * Dl - (ph - 1) * Dqh) * 10000) 62832 (by norm_num)
    have hcast : (((ph * Dl - (ph - 1) * Dqh : ℕ) : ℝ)) = (ph : ℝ) * (Dl : ℝ) - ((ph : ℝ) - 1) * (Dqh : ℝ) := by
      rw [Nat.cast_sub hpd, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ph), Nat.cast_one]
    rw [Nat.cast_mul, hcast] at hfd
    have h1 : (((((ph * Dl - (ph - 1) * Dqh) * 10000) / 62832 : ℕ) : ℝ) / (S : ℝ)) ≤
        (((ph : ℝ) * ((Dl : ℝ) / (S : ℝ)) - ((ph : ℝ) - 1) * ((Dqh : ℝ) / (S : ℝ))) / 6.2832) := by
      calc (((((ph * Dl - (ph - 1) * Dqh) * 10000) / 62832 : ℕ) : ℝ) / (S : ℝ))
          ≤ (((ph : ℝ) * (Dl : ℝ) - ((ph : ℝ) - 1) * (Dqh : ℝ)) * 10000 / 62832) / (S : ℝ) :=
            div_le_div_of_nonneg_right hfd (by positivity)
        _ = (((ph : ℝ) * ((Dl : ℝ) / (S : ℝ)) - ((ph : ℝ) - 1) * ((Dqh : ℝ) / (S : ℝ))) / 6.2832) := by
            dsimp only [S]; push_cast; ring
    have hnn : 0 ≤ (ph : ℝ) * ((Dl : ℝ) / (S : ℝ)) - ((ph : ℝ) - 1) * ((Dqh : ℝ) / (S : ℝ)) := by
      have : (0 : ℝ) ≤ ((ph * Dl - (ph - 1) * Dqh : ℕ) : ℝ) := by positivity
      have := hcast ▸ this
      nlinarith only [this, hS_pos]
    have hnn_rhs : 0 ≤ (ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ) := by
      nlinarith only [hnn, hDl_le, hDqh_ge, hph1]
    have h2 : ((ph : ℝ) * ((Dl : ℝ) / (S : ℝ)) - ((ph : ℝ) - 1) * ((Dqh : ℝ) / (S : ℝ))) / 6.2832 ≤
        ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) :=
      div_le_div₀ hnn_rhs (by nlinarith only [hDl_le, hDqh_ge, hph1]) (by positivity) hpi.2.2.2.2.le
    exact h1.trans h2
  have hterm3 : (((ph - 1) * ((bl * 10000) / 62832 + 208000) : ℕ) : ℝ) / (S : ℝ) ≤
      ((ph : ℝ) - 1) * (β / (2 * Real.pi) + 0.208) := by
    have hfd := floor_div_cast_le (bl * 10000) 62832 (by norm_num)
    push_cast at hfd
    have hβ_nn : 0 ≤ β := by linarith only [hbl_nonneg, hbl_le]
    have h1 : (((bl * 10000) / 62832 + 208000 : ℕ) : ℝ) / (S : ℝ) ≤ β / (2 * Real.pi) + 0.208 := by
      have ha : (((bl * 10000) / 62832 : ℕ) : ℝ) / (S : ℝ) ≤ ((bl : ℝ) / (S : ℝ)) / 6.2832 := by
        calc (((bl * 10000) / 62832 : ℕ) : ℝ) / (S : ℝ) ≤ ((bl : ℝ) * 10000 / 62832) / (S : ℝ) := div_le_div_of_nonneg_right hfd (by positivity)
          _ = ((bl : ℝ) / (S : ℝ)) / 6.2832 := by dsimp only [S]; push_cast; ring
      have hb : ((bl : ℝ) / (S : ℝ)) / 6.2832 ≤ β / (2 * Real.pi) :=
        div_le_div₀ hβ_nn hbl_le (by positivity) hpi.2.2.2.2.le
      dsimp only [S] at ha hb ⊢; push_cast
      linarith only [ha, hb]
    have hcast : (((ph - 1 : ℕ) : ℝ)) = (ph : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ ph), Nat.cast_one]
    rw [Nat.cast_mul, mul_div_assoc, hcast]
    exact mul_le_mul_of_nonneg_left h1 hph1
  have hL_coeff : (lhs_L_S : ℝ) / (S : ℝ) ≤
      (ph : ℝ) * (3 / 4 : ℝ) + ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) +
      ((ph : ℝ) - 1) * (β / (2 * Real.pi) + 0.208) := by
    have hlhsL_nat : lhs_L_S = 750000 * ph +
        (if ph * Dl ≥ (ph - 1) * Dqh then ((ph * Dl - (ph - 1) * Dqh) * 10000) / 62832 else 0) +
        (ph - 1) * ((bl * 10000) / 62832 + 208000) := rfl
    rw [hlhsL_nat, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rw [add_div, add_div]
    linarith only [hterm1, hterm2, hterm3]
  have hL_nonneg : 0 ≤ (lhs_L_S : ℝ) / (S : ℝ) := by positivity
  have hfd_main := floor_div_cast_le (lhs_L_S * L0l) S (by norm_num [S])
  have hfd_dl := floor_div_cast_le (ph * Dl) 2 (by norm_num)
  have hmul1 : (((lhs_L_S * L0l) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((lhs_L_S : ℝ) / (S : ℝ)) * Real.log x := by
    have h1 : (((lhs_L_S * L0l) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((lhs_L_S : ℝ) / (S : ℝ)) * ((L0l : ℝ) / (S : ℝ)) := by
      calc (((lhs_L_S * L0l) / S : ℕ) : ℝ) / (S : ℝ) ≤ (((lhs_L_S * L0l : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hfd_main (by positivity)
        _ = ((lhs_L_S : ℝ) / (S : ℝ)) * ((L0l : ℝ) / (S : ℝ)) := by push_cast; ring
    exact h1.trans (mul_le_mul_of_nonneg_left hL0l_le_x hL_nonneg)
  have hmul2 : ((ph * Dl / 2 : ℕ) : ℝ) / (S : ℝ) ≤ (ph : ℝ) * ((1 / 2 : ℝ) * Real.log (d : ℝ)) := by
    have h1 : ((ph * Dl / 2 : ℕ) : ℝ) / (S : ℝ) ≤ (ph : ℝ) * ((1 / 2 : ℝ) * ((Dl : ℝ) / (S : ℝ))) := by
      calc ((ph * Dl / 2 : ℕ) : ℝ) / (S : ℝ) ≤ (((ph * Dl : ℕ) : ℝ) / 2) / (S : ℝ) := div_le_div_of_nonneg_right hfd_dl (by positivity)
        _ = (ph : ℝ) * ((1 / 2 : ℝ) * ((Dl : ℝ) / (S : ℝ))) := by push_cast; ring
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hDl_le]) (Nat.cast_nonneg ph))
  have hprod : ((lhs_L_S : ℝ) / (S : ℝ)) * Real.log x ≤
      ((ph : ℝ) * (3 / 4 : ℝ) + ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) +
       ((ph : ℝ) - 1) * (β / (2 * Real.pi) + 0.208)) * Real.log x :=
    mul_le_mul_of_nonneg_right hL_coeff hlogx_nonneg
  have hlhsph_nat : lhs_ph_full = (lhs_L_S * L0l) / 1000000 + ph * Dl / 2 := rfl
  rw [hlhsph_nat]; dsimp only [S] at hmul1 hmul2 ⊢; push_cast; rw [add_div]
  linarith only [hmul1, hmul2, hprod]

lemma part2_case2a (hGRH : GRHHyp) {d a : ℕ} (hd3 : 3 ≤ d) (hd175 : d ≤ 175)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hbnd := part2_norm_error_bound hGRH hd3 ha hx hd_lt
  obtain ⟨h2ph, _, _, hrhs_ok, hlo_ok⟩ := part2_case2a_margin_facts hd3 hd175
  have hax := case2a_p123_aux hd3 hd175 hx
  obtain ⟨h583, hδ_le_d0h, hδ_le_055, _, _, hp123c, _, hp123_div⟩ := hax
  have hex := case2a_extra_aux hd3 hd175 hx
  have hlhs := case2a_lhs_aux hd3 hd175 hx
  set ph := d.totient
  set cNat := min ph 32
  set c : ℝ := (cNat : ℝ)
  have hc_cast : min (ph : ℝ) 32 = c := by
    dsimp [c, cNat]; rcases le_total ph 32 with h | h <;> simp [h]
  set δ : ℝ := c / Real.sqrt x
  set qm := qmaxNat d
  set S : ℕ := 1000000
  have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hph_pos : (0 : ℝ) < (ph : ℝ) := by exact_mod_cast (by omega : 0 < ph)
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith only [hx])
  have hx_pos : 0 < x := by linarith only [hx]
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hδ_nonneg : 0 ≤ δ := div_nonneg (Nat.cast_nonneg cNat) hsx_pos.le
  have hph1_nonneg : (0 : ℝ) ≤ (ph : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (ph : ℝ) := by exact_mod_cast (by omega : 1 ≤ ph)
    linarith only [this]
  have hc_pos : 0 < c := by dsimp [c]; exact_mod_cast (by omega : 0 < cNat)
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qm : ℝ) * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log (qm : ℝ) + 11.232
  set L0h : ℕ := 12736719
  set Dh := logHi d
  set d0h := c2a_d0h ph
  set p123_c_S : ℕ := c2a_p123c ph d
  set p123_L0_S : ℕ := c2a_p123L0 ph d
  set exp_mult := c2a_exp_mult ph
  set mult_S := c2a_mult ph d
  set pd_num := c2a_pd_num ph
  set ph_princ_delta_S := c2a_princ_d ph
  set ph_princ_sh_S := c2a_princ_sh ph
  set add_S : ℕ := c2a_add ph d
  set lhs_ph_full : ℕ := c2a_lhs_ph ph d
  set rhs_ph_full : ℕ := c2a_rhs_ph ph d
  set ph_err_lo_full : ℕ := c2a_errlo_ph ph d
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qm : ℝ) + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
  -- Rewrite p123 using part2_case2a_p123_rewrite
  have hrw := part2_case2a_p123_rewrite (d := d) hc_pos hx_pos
  -- 1. Lower bound: ph * err_lo ≤ ph * rhs_norm
  have hmult_lo_exp : δ ^ 2 / 8 * p123 ≤ ((((d0h / 1000 + 1) ^ 2 * (p123_L0_S / 1000 + 1) + 7999) / 8000 : ℕ) : ℝ) / (S : ℝ) := by
    have hd_lt1 : (d0h : ℝ) / 1000 < ((d0h / 1000 + 1 : ℕ) : ℝ) := div_add_one_gt d0h 1000 (by norm_num)
    have hp_lt1 : (p123_L0_S : ℝ) / 1000 < ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) := div_add_one_gt p123_L0_S 1000 (by norm_num)
    have hδ_lt : δ < ((d0h / 1000 + 1 : ℕ) : ℝ) / 1000 := by
      calc δ ≤ (d0h : ℝ) / (S : ℝ) := hδ_le_d0h
        _ = (d0h : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
        _ < ((d0h / 1000 + 1 : ℕ) : ℝ) / 1000 := div_lt_div_of_pos_right hd_lt1 (by norm_num)
    have hsq : δ ^ 2 ≤ (((d0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 := sq_le_sq' (by linarith only [hδ_nonneg, hδ_lt]) hδ_lt.le
    have hsq' : δ ^ 2 / Real.sqrt x ≤ ((((d0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2) / 583 :=
      div_le_div₀ (by positivity) hsq (by norm_num) h583
    have hc_le_d0h : c ≤ (d0h : ℝ) / (S : ℝ) * 583 := by
      have hcd := ceil_div_cast_ge (cNat * S) 583 (by norm_num)
      have hd0h_nat : d0h = (cNat * S + 582) / 583 := rfl
      have h1 : (cNat : ℝ) * (S : ℝ) / 583 ≤ (d0h : ℝ) := by
        rw [hd0h_nat]; exact_mod_cast hcd
      calc c = (cNat : ℝ) := rfl
        _ = ((cNat : ℝ) * (S : ℝ) / 583) / (S : ℝ) * 583 := by dsimp only [S]; push_cast; ring
        _ ≤ (d0h : ℝ) / (S : ℝ) * 583 := by nlinarith only [h1]
    have hδc : δ * c ≤ ((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 := by
      have h1 : δ * c ≤ ((d0h : ℝ) / (S : ℝ)) * ((d0h : ℝ) / (S : ℝ) * 583) :=
        mul_le_mul hδ_le_d0h hc_le_d0h hc_pos.le (by positivity)
      have h2 : (d0h : ℝ) / (S : ℝ) ≤ ((d0h / 1000 + 1 : ℕ) : ℝ) / 1000 := by
        calc (d0h : ℝ) / (S : ℝ) = (d0h : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
          _ ≤ ((d0h / 1000 + 1 : ℕ) : ℝ) / 1000 := div_le_div_of_nonneg_right hd_lt1.le (by norm_num)
      have h2sq : ((d0h : ℝ) / (S : ℝ)) ^ 2 ≤ (((d0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 :=
        sq_le_sq' (by linarith only [div_nonneg (Nat.cast_nonneg d0h) hS_pos.le, h2]) h2
      nlinarith only [h1, h2sq]
    have hδ2p : δ ^ 2 / 8 * p123 = (δ * c / 8) * (p123 / Real.sqrt x) := by dsimp [δ]; ring
    rw [hδ2p]
    have hmul : (δ * c / 8) * (p123 / Real.sqrt x) ≤
        (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 8000) / (S : ℝ) := by
      by_cases hneg : p123 ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hneg hsx_pos.le)).trans (by positivity)
      · push_neg at hneg
        have hm1 : (δ * c / 8) * (p123 / Real.sqrt x) ≤ (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) * (((p123_L0_S : ℝ) / (S : ℝ)) / 583) :=
          mul_le_mul (by linarith only [hδc]) hp123_div (div_pos hneg hsx_pos).le (by positivity)
        have hstep : (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) * (((p123_L0_S : ℝ) / (S : ℝ)) / 583) ≤
            (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 8000) / (S : ℝ) := by
          have h3 : (p123_L0_S : ℝ) / (S : ℝ) ≤ ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 1000 := by
            calc (p123_L0_S : ℝ) / (S : ℝ) = (p123_L0_S : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
              _ ≤ ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 1000 := div_le_div_of_nonneg_right hp_lt1.le (by norm_num)
          have hnn : 0 ≤ (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) / 583 := by positivity
          calc (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) * (((p123_L0_S : ℝ) / (S : ℝ)) / 583)
              = ((((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) / 583) * ((p123_L0_S : ℝ) / (S : ℝ)) := by ring
            _ ≤ ((((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * 583 / 1000000 / 8) / 583) * (((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_left h3 hnn
            _ = (((d0h / 1000 + 1 : ℕ) : ℝ) ^ 2 * ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 8000) / (S : ℝ) := by dsimp only [S]; push_cast; ring
        exact hm1.trans hstep
    have hcd := ceil_div_cast_ge ((d0h / 1000 + 1) ^ 2 * (p123_L0_S / 1000 + 1)) 8000 (by norm_num)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcd
    exact hmul.trans (div_le_div_of_nonneg_right hcd hS_pos.le)
  -- 2. Upper bound mult_S
  have hmult_hi_exp : (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 ≤ (mult_S : ℝ) / (S : ℝ) := by
    have hexp := exp_half_mul_factor_le hδ_nonneg hδ_le_055
    have hexd : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1 ≥ 0 := by
      have h1 : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by linarith only [hδ_nonneg])
      nlinarith only [h1, sq_nonneg δ]
    have he_exp_mult : (0.5 + 0.3 * δ) * c / 583 ≤ (exp_mult : ℝ) / (S : ℝ) := by
      have hc1 : 0.3 * δ ≤ (((3 * d0h + 9) / 10 : ℕ) : ℝ) / (S : ℝ) := by
        have hcd := ceil_div_cast_ge (3 * d0h) 10 (by norm_num)
        push_cast at hcd
        calc 0.3 * δ ≤ 0.3 * ((d0h : ℝ) / (S : ℝ)) := by linarith only [hδ_le_d0h]
          _ = ((3 * (d0h : ℝ)) / 10) / (S : ℝ) := by ring
          _ ≤ (((3 * d0h + 9) / 10 : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcd hS_pos.le
      have hc2 := ceil_div_cast_ge ((500000 + (3 * d0h + 9) / 10) * cNat) 583 (by norm_num)
      have hexp_nat : exp_mult = ((500000 + (3 * d0h + 9) / 10) * cNat + 582) / 583 := rfl
      have h3 : (0.5 + (((3 * d0h + 9) / 10 : ℕ) : ℝ) / (S : ℝ)) * c / 583 =
          ((((500000 + (3 * d0h + 9) / 10) * cNat : ℕ) : ℝ) / 583) / (S : ℝ) := by
        dsimp only [S, c]; push_cast; ring
      calc (0.5 + 0.3 * δ) * c / 583 ≤ (0.5 + (((3 * d0h + 9) / 10 : ℕ) : ℝ) / (S : ℝ)) * c / 583 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (by linarith only [hc1]) hc_pos.le
        _ = ((((500000 + (3 * d0h + 9) / 10) * cNat : ℕ) : ℝ) / 583) / (S : ℝ) := h3
        _ ≤ (exp_mult : ℝ) / (S : ℝ) := by rw [hexp_nat]; exact div_le_div_of_nonneg_right hc2 hS_pos.le
    by_cases hneg : p123 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hexd hneg).trans (by positivity)
    · push_neg at hneg
      have hm1 : (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 ≤ ((0.5 + 0.3 * δ) * c) * (p123 / Real.sqrt x) := by
        have h1 : (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 ≤ (δ * (0.5 + 0.3 * δ)) * p123 :=
          mul_le_mul_of_nonneg_right hexp hneg.le
        exact h1.trans_eq (by dsimp [δ]; ring)
      have hm2 : ((0.5 + 0.3 * δ) * c) * (p123 / Real.sqrt x) ≤ ((0.5 + 0.3 * δ) * c / 583) * ((p123_L0_S : ℝ) / (S : ℝ)) := by
        have hnn : 0 ≤ (0.5 + 0.3 * δ) * c := by positivity
        calc ((0.5 + 0.3 * δ) * c) * (p123 / Real.sqrt x)
            ≤ ((0.5 + 0.3 * δ) * c) * (((p123_L0_S : ℝ) / (S : ℝ)) / 583) := mul_le_mul_of_nonneg_left hp123_div hnn
          _ = ((0.5 + 0.3 * δ) * c / 583) * ((p123_L0_S : ℝ) / (S : ℝ)) := by ring
      have hm3 : ((0.5 + 0.3 * δ) * c / 583) * ((p123_L0_S : ℝ) / (S : ℝ)) ≤ ((exp_mult : ℝ) / (S : ℝ)) * ((p123_L0_S : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_right he_exp_mult (by positivity)
      have hlt1 : (exp_mult : ℝ) / (S : ℝ) ≤ ((exp_mult / 1000 + 1 : ℕ) : ℝ) / 1000 := by
        have hlt := div_add_one_gt exp_mult 1000 (by norm_num)
        calc (exp_mult : ℝ) / (S : ℝ) = (exp_mult : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
          _ ≤ ((exp_mult / 1000 + 1 : ℕ) : ℝ) / 1000 := div_le_div_of_nonneg_right hlt.le (by norm_num)
      have hlt2 : (p123_L0_S : ℝ) / (S : ℝ) ≤ ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 1000 := by
        have hlt := div_add_one_gt p123_L0_S 1000 (by norm_num)
        calc (p123_L0_S : ℝ) / (S : ℝ) = (p123_L0_S : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
          _ ≤ ((p123_L0_S / 1000 + 1 : ℕ) : ℝ) / 1000 := div_le_div_of_nonneg_right hlt.le (by norm_num)
      have hm4 : ((exp_mult : ℝ) / (S : ℝ)) * ((p123_L0_S : ℝ) / (S : ℝ)) ≤ (mult_S : ℝ) / (S : ℝ) := by
        have hm := mul_le_mul hlt1 hlt2 (by positivity) (by positivity)
        have hmult_nat : mult_S = (exp_mult / 1000 + 1) * (p123_L0_S / 1000 + 1) := rfl
        rw [hmult_nat, Nat.cast_mul]; dsimp only [S] at hm ⊢
        exact hm.trans_eq (by ring)
      exact hm1.trans (hm2.trans (hm3.trans hm4))
  -- 3. Principal delta & shift bounds
  have hprinc_d : Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) - (Real.log x) ^ 2 / (8 * Real.pi) ≤
      (ph_princ_delta_S : ℝ) / (S : ℝ) := by
    have hdiff := exp_mul_log_sq_diff_le hlogx_nonneg hδ_nonneg hδ_le_055
    have hdiv : (Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤
        ((1.03 * (Real.log x) ^ 2 / Real.sqrt x + 4.23 * Real.log x / Real.sqrt x + 0.24 / Real.sqrt x) * c) / (8 * Real.pi) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2
          ≤ δ * (1.03 * (Real.log x) ^ 2 + 4.23 * Real.log x + 0.24) := hdiff
        _ = (1.03 * (Real.log x) ^ 2 / Real.sqrt x + 4.23 * Real.log x / Real.sqrt x + 0.24 / Real.sqrt x) * c := by dsimp [δ]; ring
    have ha2 := log_pow_div_sqrt_anti 2 (by decide) (le_refl (340000 : ℝ)) hx
    have ha1 := log_pow_div_sqrt_anti 1 (by decide) (le_refl (340000 : ℝ)) hx
    simp only [pow_one] at ha1
    have hs0 : (583 : ℝ) ≤ Real.sqrt 340000 := by
      calc (583 : ℝ) = Real.sqrt (583 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 340000 := Real.sqrt_le_sqrt (by norm_num)
    obtain ⟨_, hL0h_ge⟩ := logLo_le_log_le_logHi (n := 340000) (by norm_num)
    rw [logHi_340000_eq] at hL0h_ge
    have hL0h_lt : (L0h : ℝ) / (S : ℝ) ≤ ((L0h / 1000 + 1 : ℕ) : ℝ) / 1000 := by
      have hlt := div_add_one_gt L0h 1000 (by norm_num)
      calc (L0h : ℝ) / (S : ℝ) = (L0h : ℝ) / 1000 / 1000 := by dsimp only [S]; push_cast; ring
        _ ≤ ((L0h / 1000 + 1 : ℕ) : ℝ) / 1000 := div_le_div_of_nonneg_right hlt.le (by norm_num)
    have hL_lt : Real.log 340000 ≤ ((L0h / 1000 + 1 : ℕ) : ℝ) / 1000 := hL0h_ge.trans hL0h_lt
    have hL_nn : 0 ≤ Real.log 340000 := Real.log_nonneg (by norm_num)
    have hsq : Real.log 340000 ^ 2 ≤ (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 := sq_le_sq' (by linarith only [hL_nn, hL_lt]) hL_lt
    have hnum_lt : 1.03 * ((Real.log x) ^ 2 / Real.sqrt x) + 4.23 * (Real.log x / Real.sqrt x) + 0.24 / Real.sqrt x ≤
        ((pd_num : ℝ) / (c : ℝ) / 1000000) / 583 := by
      have h0 : 1.03 * (Real.log 340000 ^ 2 / Real.sqrt 340000) + 4.23 * (Real.log 340000 / Real.sqrt 340000) + 0.24 / Real.sqrt x ≤
          (1.03 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 + 4.23 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) + 0.24) / 583 := by
        have ht1 : Real.log 340000 ^ 2 / Real.sqrt 340000 ≤ (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 / 583 :=
          div_le_div₀ (by positivity) hsq (by norm_num) hs0
        have ht2 : Real.log 340000 / Real.sqrt 340000 ≤ (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) / 583 :=
          div_le_div₀ (by positivity) hL_lt (by norm_num) hs0
        have ht3 : (0.24 : ℝ) / Real.sqrt x ≤ 0.24 / 583 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h583
        linarith only [ht1, ht2, ht3]
      have hcd := ceil_div_cast_ge (103 * (L0h / 1000 + 1) ^ 2 + 423000 * (L0h / 1000 + 1) + 24000000) 100 (by norm_num)
      have hnum_cast : ((103 * (L0h / 1000 + 1) ^ 2 + 423000 * (L0h / 1000 + 1) + 24000000 : ℕ) : ℝ) =
          103 * ((L0h / 1000 + 1 : ℕ) : ℝ) ^ 2 + 423000 * ((L0h / 1000 + 1 : ℕ) : ℝ) + 24000000 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          show ((103 : ℕ) : ℝ) = 103 from Nat.cast_ofNat,
          show ((423000 : ℕ) : ℝ) = 423000 from Nat.cast_ofNat,
          show ((24000000 : ℕ) : ℝ) = 24000000 from Nat.cast_ofNat]
      rw [hnum_cast] at hcd
      have hpd_ge : (1.03 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 + 4.23 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) + 0.24) ≤
          (pd_num : ℝ) / (c : ℝ) / 1000000 := by
        have hpd_nat : pd_num = ((103 * (L0h / 1000 + 1) ^ 2 + 423000 * (L0h / 1000 + 1) + 24000000 + 99) / 100) * cNat := by
          dsimp only [pd_num, c2a_pd_num, cNat, L0h]
        have hpd_eq : (pd_num : ℝ) / (c : ℝ) / 1000000 =
            (((103 * (L0h / 1000 + 1) ^ 2 + 423000 * (L0h / 1000 + 1) + 24000000 + 99) / 100 : ℕ) : ℝ) / 1000000 := by
          rw [hpd_nat, Nat.cast_mul]; dsimp only [c]; rw [mul_div_cancel_right₀ _ hc_pos.ne']
        rw [hpd_eq]
        have hcalc : (103 * ((L0h / 1000 + 1 : ℕ) : ℝ) ^ 2 + 423000 * ((L0h / 1000 + 1 : ℕ) : ℝ) + 24000000) / 100 / 1000000 =
            1.03 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) ^ 2 + 4.23 * (((L0h / 1000 + 1 : ℕ) : ℝ) / 1000) + 0.24 := by ring
        linarith only [hcalc, div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 1000000)]
      have hm1 : 1.03 * ((Real.log x) ^ 2 / Real.sqrt x) + 4.23 * (Real.log x / Real.sqrt x) + 0.24 / Real.sqrt x ≤
          1.03 * (Real.log 340000 ^ 2 / Real.sqrt 340000) + 4.23 * (Real.log 340000 / Real.sqrt 340000) + 0.24 / Real.sqrt x := by
        linarith only [ha2, ha1]
      linarith only [hm1, h0, div_le_div_of_nonneg_right hpd_ge (by norm_num : (0 : ℝ) ≤ 583)]
    have hpi := case2a_pi_bounds
    have hcd2 := ceil_div_cast_ge (pd_num * 1000) (583 * 25132) (by norm_num)
    have hcast_n : ((pd_num * 1000 : ℕ) : ℝ) = (pd_num : ℝ) * 1000 := by rw [Nat.cast_mul, Nat.cast_ofNat]
    have hcast_d : ((583 * 25132 : ℕ) : ℝ) = 583 * 25132 := by norm_num
    rw [hcast_n, hcast_d] at hcd2
    have hfin : ((pd_num : ℝ) / (c : ℝ) / 1000000 / 583 * c) / (8 * Real.pi) ≤ (ph_princ_delta_S : ℝ) / (S : ℝ) := by
      have h1 : ((pd_num : ℝ) / (c : ℝ) / 1000000 / 583 * c) / (8 * Real.pi) ≤ ((pd_num : ℝ) * 1000 / (583 * 25132)) / (S : ℝ) := by
        have hnum_eq : ((pd_num : ℝ) / (c : ℝ) / 1000000 / 583 * c) = (pd_num : ℝ) / 583 / (S : ℝ) := by
          dsimp only [S]; field_simp [hc_pos.ne']; ring
        rw [hnum_eq]
        have hpi8 : (25.132 : ℝ) ≤ 8 * Real.pi := by linarith only [hpi.2.2.1]
        have hdivpi : ((pd_num : ℝ) / 583 / (S : ℝ)) / (8 * Real.pi) ≤ ((pd_num : ℝ) / 583 / (S : ℝ)) / 25.132 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi8
        exact hdivpi.trans_eq (by ring)
      have hpd_d_nat : ph_princ_delta_S = (pd_num * 1000 + (583 * 25132 - 1)) / (583 * 25132) := rfl
      rw [hpd_d_nat]
      exact h1.trans (div_le_div_of_nonneg_right hcd2 hS_pos.le)
    have hdiv_eq : Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) - (Real.log x) ^ 2 / (8 * Real.pi) =
        (Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) := by ring
    rw [hdiv_eq]
    have hnum_lt' : (1.03 * (Real.log x) ^ 2 / Real.sqrt x + 4.23 * Real.log x / Real.sqrt x + 0.24 / Real.sqrt x) * c ≤
        ((pd_num : ℝ) / (c : ℝ) / 1000000 / 583) * c := by
      have hsame : 1.03 * (Real.log x) ^ 2 / Real.sqrt x + 4.23 * Real.log x / Real.sqrt x + 0.24 / Real.sqrt x =
          1.03 * ((Real.log x) ^ 2 / Real.sqrt x) + 4.23 * (Real.log x / Real.sqrt x) + 0.24 / Real.sqrt x := by ring
      rw [hsame]
      exact mul_le_mul_of_nonneg_right hnum_lt hc_pos.le
    have h2 : ((1.03 * (Real.log x) ^ 2 / Real.sqrt x + 4.23 * Real.log x / Real.sqrt x + 0.24 / Real.sqrt x) * c) / (8 * Real.pi) ≤
        ((pd_num : ℝ) / (c : ℝ) / 1000000 / 583 * c) / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hnum_lt' (by positivity)
    exact hdiv.trans (h2.trans hfin)
  have hsh : c * (1 + 1.2 * δ) ≤ (ph_princ_sh_S : ℝ) / (S : ℝ) := by
    have hcd := ceil_div_cast_ge (120 * d0h) 100 (by norm_num)
    push_cast at hcd
    have h1 : 1.2 * δ ≤ ((120 * d0h + 99) / 100 : ℕ) / (S : ℝ) := by
      calc 1.2 * δ ≤ 1.2 * ((d0h : ℝ) / (S : ℝ)) := by linarith only [hδ_le_d0h]
        _ = (120 * (d0h : ℝ) / 100) / (S : ℝ) := by ring
        _ ≤ (((120 * d0h + 99) / 100 : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcd hS_pos.le
    have h2 : c * (1 + 1.2 * δ) ≤ c * ((S : ℝ) / (S : ℝ) + ((120 * d0h + 99) / 100 : ℕ) / (S : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hc_pos.le
      have : (S : ℝ) / (S : ℝ) = 1 := div_self hS_pos.ne'
      linarith only [h1, this]
    have hsh_nat : ph_princ_sh_S = cNat * (1000000 + (120 * d0h + 99) / 100) := rfl
    rw [hsh_nat]; dsimp only [c, S] at h2 ⊢; push_cast
    exact h2.trans_eq (by ring)
  -- Final combination of lower & upper bounds!
  set rhs := (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)
  have hlo_cmp : (ph : ℝ) * (((ph : ℝ) - 1) / (ph : ℝ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      1 / (ph : ℝ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      1 / (ph : ℝ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / (ph : ℝ)) ≤
      (ph : ℝ) * rhs := by
    have hdiff_id : (ph : ℝ) * (((ph : ℝ) - 1) / (ph : ℝ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
        1 / (ph : ℝ) * (Real.log x) ^ 2 / (8 * Real.pi) +
        1 / (ph : ℝ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / (ph : ℝ)) =
        ((ph : ℝ) - 1) * (p123 + δ ^ 2 / 8 * p123 + extra / Real.sqrt x) +
        (Real.log x) ^ 2 / (8 * Real.pi) + (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c := by
      field_simp [hph_pos.ne']
    have hrhs_id : (ph : ℝ) * rhs - (((ph : ℝ) - 1) * p123 + (Real.log x) ^ 2 / (8 * Real.pi)) =
        ((ph : ℝ) * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
         ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) * Real.log x +
         ((ph : ℝ) - 1) * (Real.log (c / 2) / (2 * Real.pi) + 0.208) * Real.log x) -
        ((ph : ℝ) - 1) * (Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
          (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232) := by
      dsimp only [p123, δ, qm, rhs]; rw [hrw]; dsimp only [c, cNat, ph]; ring
    have hlo_cast : (ph_err_lo_full : ℝ) / (S : ℝ) ≤ (lhs_ph_full : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo_ok) hS_pos.le
    have hcomb : ((ph : ℝ) - 1) * (δ ^ 2 / 8 * p123 + extra / Real.sqrt x) +
        (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c +
        ((ph : ℝ) - 1) * (Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
          (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232) ≤
        (ph_err_lo_full : ℝ) / (S : ℝ) := by
      have hp_c : ((Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
            (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232)) ≤
            (c2a_p123c ph d : ℝ) / 1000000 := by
        dsimp only [c, cNat, qm, ph] at hp123c ⊢
        exact hp123c
      have hS_real : (S : ℝ) = 1000000 := by norm_num [S]
      have hm1 := mul_le_mul_of_nonneg_left (add_le_add hmult_lo_exp hex.1) hph1_nonneg
      have hm2 := mul_le_mul_of_nonneg_left hp_c hph1_nonneg
      have hex2 := hex.2
      dsimp only [extra, c, cNat, δ, qm, ph, p123_c_S, add_S, Dh, L0h] at hm1 hm2 hex2 ⊢
      rw [hS_real] at hm1 ⊢
      have hc_eq : ((min d.totient 32 : ℕ) : ℝ) = ((min d.totient 32 * 1000000 : ℕ) : ℝ) / 1000000 := by
        push_cast; ring
      have hcast1 : (((d.totient - 1 : ℕ) : ℝ)) = (d.totient : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ ph), Nat.cast_one]
      have herrlo_nat : ph_err_lo_full =
          (ph - 1) * (p123_c_S + ((d0h / 1000 + 1) ^ 2 * (p123_L0_S / 1000 + 1) + 7999) / 8000 + add_S) +
          ((Dh * 1000 / 693147 + 1) * (L0h / 1000 + 1) + 582) / 583 + cNat * 1000000 := rfl
      have herrlo_div : (ph_err_lo_full : ℝ) / 1000000 =
          ((d.totient : ℝ) - 1) * ((((d0h / 1000 + 1) ^ 2 * (p123_L0_S / 1000 + 1) + 7999) / 8000 : ℕ) / 1000000 + (c2a_add d.totient d : ℝ) / 1000000) +
          (((logHi d * 1000 / 693147 + 1) * (12736719 / 1000 + 1) + 582) / 583 : ℕ) / 1000000 +
          ((min d.totient 32 * 1000000 : ℕ) : ℝ) / 1000000 + ((d.totient : ℝ) - 1) * ((c2a_p123c d.totient d : ℝ) / 1000000) := by
        dsimp only [ph, cNat, Dh, L0h, p123_c_S, add_S] at herrlo_nat ⊢
        rw [herrlo_nat, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcast1]; ring
      rw [herrlo_div]
      linarith only [hm1, hm2, hex2, hc_eq]
    linarith only [hdiff_id, hrhs_id, hlo_cast, hcomb, hlhs]
  have hhi_cmp : (ph : ℝ) * (((ph : ℝ) - 1) / (ph : ℝ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      1 / (ph : ℝ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) + c / (ph : ℝ) * (1 + 1.2 * δ)) ≤
      (ph : ℝ) * rhs := by
    have hdiff_id : (ph : ℝ) * (((ph : ℝ) - 1) / (ph : ℝ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
        1 / (ph : ℝ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) + c / (ph : ℝ) * (1 + 1.2 * δ)) =
        ((ph : ℝ) - 1) * (p123 + (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 + extra / Real.sqrt x) +
        (Real.log x) ^ 2 / (8 * Real.pi) +
        (Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) - (Real.log x) ^ 2 / (8 * Real.pi)) +
        c * (1 + 1.2 * δ) := by
      field_simp [hph_pos.ne']; ring
    have hrhs_id : (ph : ℝ) * rhs - (((ph : ℝ) - 1) * p123 + (Real.log x) ^ 2 / (8 * Real.pi)) =
        ((ph : ℝ) * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
         ((ph : ℝ) * Real.log (d : ℝ) - ((ph : ℝ) - 1) * Real.log (qm : ℝ)) / (2 * Real.pi) * Real.log x +
         ((ph : ℝ) - 1) * (Real.log (c / 2) / (2 * Real.pi) + 0.208) * Real.log x) -
        ((ph : ℝ) - 1) * (Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
          (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232) := by
      dsimp only [p123, δ, qm, rhs]; rw [hrw]; dsimp only [c, cNat, ph]; ring
    have hhi_cast : (rhs_ph_full : ℝ) / (S : ℝ) ≤ (lhs_ph_full : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrhs_ok) hS_pos.le
    have hcomb : ((ph : ℝ) - 1) * ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 + extra / Real.sqrt x) +
        (Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) - (Real.log x) ^ 2 / (8 * Real.pi)) +
        c * (1 + 1.2 * δ) +
        ((ph : ℝ) - 1) * (Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
          (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232) ≤
        (rhs_ph_full : ℝ) / (S : ℝ) := by
      have hp_c : ((Real.log (c / 2) ^ 2 / (2 * Real.pi) + 0.416 * Real.log (c / 2) +
            (1.922 * Real.log (qm : ℝ) - Real.log (c / 2) * Real.log (qm : ℝ) / Real.pi) + 11.232)) ≤
            (c2a_p123c ph d : ℝ) / 1000000 := by
        dsimp only [c, cNat, qm, ph] at hp123c ⊢
        exact hp123c
      have hS_real : (S : ℝ) = 1000000 := by norm_num [S]
      have hm1 := mul_le_mul_of_nonneg_left (add_le_add hmult_hi_exp hex.1) hph1_nonneg
      have hm2 := mul_le_mul_of_nonneg_left hp_c hph1_nonneg
      have hpr := hprinc_d
      have hsh' := hsh
      dsimp only [extra, c, cNat, δ, qm, ph, p123_c_S, add_S] at hm1 hm2 hpr hsh' ⊢
      rw [hS_real] at hm1 hpr hsh' ⊢
      have hcast1 : (((d.totient - 1 : ℕ) : ℝ)) = (d.totient : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ ph), Nat.cast_one]
      have hrhs_nat : rhs_ph_full = (ph - 1) * (p123_c_S + mult_S + add_S) + ph_princ_delta_S + ph_princ_sh_S := rfl
      have hrhs_div : (rhs_ph_full : ℝ) / 1000000 =
          ((d.totient : ℝ) - 1) * ((mult_S : ℝ) / 1000000 + (c2a_add d.totient d : ℝ) / 1000000) +
          (ph_princ_delta_S : ℝ) / 1000000 + (ph_princ_sh_S : ℝ) / 1000000 +
          ((d.totient : ℝ) - 1) * ((c2a_p123c d.totient d : ℝ) / 1000000) := by
        dsimp only [ph, p123_c_S, add_S] at hrhs_nat ⊢
        rw [hrhs_nat, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcast1]; ring
      rw [hrhs_div]
      linarith only [hm1, hm2, hpr, hsh']
    linarith only [hdiff_id, hrhs_id, hhi_cast, hcomb, hlhs]
  have herr_lo_le : ((ph : ℝ) - 1) / (ph : ℝ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      1 / (ph : ℝ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      1 / (ph : ℝ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / (ph : ℝ) ≤ rhs :=
    le_of_mul_le_mul_left hlo_cmp hph_pos
  have herr_hi_le : ((ph : ℝ) - 1) / (ph : ℝ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      1 / (ph : ℝ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) + c / (ph : ℝ) * (1 + 1.2 * δ) ≤ rhs :=
    le_of_mul_le_mul_left hhi_cmp hph_pos
  rw [abs_sub_le_iff]
  change psiAP x d a - x / (ph : ℝ) ≤ Real.sqrt x * rhs ∧
    x / (ph : ℝ) - psiAP x d a ≤ Real.sqrt x * rhs
  constructor
  · have hhi := mul_le_mul_of_nonneg_left herr_hi_le hsx_pos.le
    dsimp only [ph, c, cNat, δ, qm, p123, extra] at hhi hbnd ⊢
    rw [← show min (d.totient : ℝ) 32 = ((min d.totient 32 : ℕ) : ℝ) from hc_cast] at hhi
    linarith only [hbnd.2, hhi]
  · have hlo := mul_le_mul_of_nonneg_left herr_lo_le hsx_pos.le
    dsimp only [ph, c, cNat, δ, qm, p123, extra] at hlo hbnd ⊢
    rw [← show min (d.totient : ℝ) 32 = ((min d.totient 32 : ℕ) : ℝ) from hc_cast] at hlo
    linarith only [hbnd.1, hlo]

private lemma case2b_quad_div_sqrt_anti {x₀ x : ℝ} (hx₀ : 600000 ≤ x₀) (hx : x₀ ≤ x) :
    ((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x ≤
      ((Real.log x₀) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x₀ + 13.61) / Real.sqrt x₀ := by
  have hx₀_pos : 0 < x₀ := by linarith only [hx₀]
  have hx_pos : 0 < x := by linarith only [hx₀, hx]
  have hsx₀_pos : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀_pos
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog600 : (13.3 : ℝ) ≤ Real.log 600000 := by
    obtain ⟨h1, _⟩ := logLo_le_log_le_logHi (n := 600000) (by norm_num)
    have hdec : (13300000 : ℕ) ≤ logLo 600000 := by decide
    have hcast : (13.3 : ℝ) ≤ (logLo 600000 : ℝ) / 1000000 := by
      have : (13300000 : ℝ) ≤ (logLo 600000 : ℝ) := by exact_mod_cast hdec
      linarith only [this]
    exact hcast.trans h1
  have hL₀ : (13.3 : ℝ) ≤ Real.log x₀ := hlog600.trans (Real.log_le_log (by norm_num) hx₀)
  set L₀ := Real.log x₀
  set t := Real.log x - Real.log x₀
  have ht_nn : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hx₀_pos hx)
  have hL_eq : Real.log x = L₀ + t := by dsimp [L₀, t]; ring
  have hexp_sq : Real.sqrt x / Real.sqrt x₀ = Real.exp (t / 2) := by
    have hdiv : Real.sqrt x / Real.sqrt x₀ = (x / x₀) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hx_pos.le hx₀_pos.le]
    have hlog_div : t / 2 = Real.log (x / x₀) * (1 / 2 : ℝ) := by
      dsimp [t]; rw [Real.log_div hx_pos.ne' hx₀_pos.ne']; ring
    rw [hdiv, hlog_div, Real.exp_mul, Real.exp_log (div_pos hx_pos hx₀_pos)]
  have hexp_lb : 1 + t / 2 + t ^ 2 / 8 ≤ Real.exp (t / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := t / 2) (by linarith only [ht_nn]) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith only [hsum]
  have hsx_lb : Real.sqrt x₀ * (1 + t / 2 + t ^ 2 / 8) ≤ Real.sqrt x := by
    have h1 := mul_le_mul_of_nonneg_left hexp_lb hsx₀_pos.le
    calc Real.sqrt x₀ * (1 + t / 2 + t ^ 2 / 8) ≤ Real.sqrt x₀ * Real.exp (t / 2) := h1
      _ = Real.sqrt x := by rw [← hexp_sq]; field_simp [hsx₀_pos.ne']
  have hpi_l : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  set a : ℝ := 1 / (8 * Real.pi)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lo : 1 / (8 * 3.141593 : ℝ) ≤ a := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi_h])
  have ha_hi : a ≤ 1 / (8 * 3.141592 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi_l])
  set F₀ := a * L₀ ^ 2 - 0.649 * L₀ + 13.61
  have hF₀_pos : 0 < F₀ := by
    dsimp [F₀]; nlinarith only [ha_lo, hL₀, sq_nonneg (L₀ - 13.3)]
  have h_num_le : a * (L₀ + t) ^ 2 - 0.649 * (L₀ + t) + 13.61 ≤ F₀ * (1 + t / 2 + t ^ 2 / 8) := by
    have ht_diff : F₀ / 2 - (2 * a * L₀ - 0.649) ≥ 0 := by
      dsimp [F₀]; nlinarith only [ha_lo, ha_hi, hL₀, sq_nonneg (L₀ - 13.3)]
    have ht2_diff : F₀ / 8 - a ≥ 0 := by
      dsimp [F₀]; nlinarith only [ha_lo, ha_hi, hL₀, sq_nonneg (L₀ - 13.3)]
    have hid : F₀ * (1 + t / 2 + t ^ 2 / 8) - (a * (L₀ + t) ^ 2 - 0.649 * (L₀ + t) + 13.61) =
        (F₀ / 2 - (2 * a * L₀ - 0.649)) * t + (F₀ / 8 - a) * t ^ 2 := by
      dsimp [F₀]; ring
    nlinarith only [hid, ht_diff, ht2_diff, ht_nn, sq_nonneg t]
  rw [hL_eq, div_le_div_iff₀ hsx_pos hsx₀_pos]
  have hgoal : (a * (L₀ + t) ^ 2 - 0.649 * (L₀ + t) + 13.61) * Real.sqrt x₀ ≤ F₀ * Real.sqrt x := by
    calc (a * (L₀ + t) ^ 2 - 0.649 * (L₀ + t) + 13.61) * Real.sqrt x₀
        ≤ (F₀ * (1 + t / 2 + t ^ 2 / 8)) * Real.sqrt x₀ := mul_le_mul_of_nonneg_right h_num_le hsx₀_pos.le
      _ = F₀ * (Real.sqrt x₀ * (1 + t / 2 + t ^ 2 / 8)) := by ring
      _ ≤ F₀ * Real.sqrt x := mul_le_mul_of_nonneg_left hsx_lb hF₀_pos.le
  convert hgoal using 1 <;> dsimp only [a, F₀] <;> ring

private lemma part2_case2b_p123_bounds {d : ℕ} (hd : 176 ≤ d) (hφ32 : 32 ≤ d.totient)
    {x : ℝ} (hx : 600000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let qm := qmaxNat d
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qm : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (qm : ℝ) + 11.232
    c = 32 ∧ 0 < δ ∧ δ ≤ 0.042 ∧ (774 : ℝ) ≤ Real.sqrt x ∧ (13.3 : ℝ) ≤ Real.log x ∧
    p123 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
      0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 ∧
    (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 ≤ p123 := by
  intro c δ qm p123
  have hc_eq : c = 32 := min_eq_right (by exact_mod_cast hφ32)
  have h774 : (774 : ℝ) ≤ Real.sqrt x := by
    calc (774 : ℝ) = Real.sqrt (774 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith only [hx])
  have hδ_pos : 0 < δ := by dsimp [δ]; rw [hc_eq]; positivity
  have hδ_le : δ ≤ 0.042 := by
    dsimp [δ]; rw [hc_eq]
    calc (32 : ℝ) / Real.sqrt x ≤ 32 / 774 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h774
      _ ≤ 0.042 := by norm_num
  have hlogx_13 : (13.3 : ℝ) ≤ Real.log x := by
    obtain ⟨h1, _⟩ := logLo_le_log_le_logHi (n := 600000) (by norm_num)
    have hdec : (13300000 : ℕ) ≤ logLo 600000 := by decide
    have h2 : (13.3 : ℝ) ≤ (logLo 600000 : ℝ) / 1000000 := by
      have : (13300000 : ℝ) ≤ (logLo 600000 : ℝ) := by exact_mod_cast hdec
      linarith only [this]
    exact (h2.trans h1).trans (Real.log_le_log (by norm_num) hx)
  have h16 : (2.772588 : ℝ) ≤ Real.log (32 / 2 : ℝ) ∧ Real.log (32 / 2 : ℝ) ≤ 2.772595 := by
    have heq : (32 / 2 : ℝ) = ((16 : ℕ) : ℝ) := by norm_num
    rw [heq]
    obtain ⟨h1, h2⟩ := logLo_le_log_le_logHi (n := 16) (by norm_num)
    have d1 : (2772588 : ℕ) ≤ logLo 16 := by decide
    have d2 : logHi 16 ≤ 2772595 := by decide
    constructor
    · have : (2772588 : ℝ) ≤ (logLo 16 : ℝ) := by exact_mod_cast d1
      linarith only [this, h1]
    · have : (logHi 16 : ℝ) ≤ 2772595 := by exact_mod_cast d2
      linarith only [this, h2]
  have hqm_ge88 : 88 ≤ qm := by dsimp [qm, qmaxNat]; split_ifs <;> omega
  have hqm_le : qm ≤ d := by dsimp [qm, qmaxNat]; split_ifs <;> omega
  have hlogqm_lo : (4.477 : ℝ) ≤ Real.log (qm : ℝ) := by
    obtain ⟨h1, _⟩ := logLo_le_log_le_logHi (n := 88) (by norm_num)
    have d1 : (4477000 : ℕ) ≤ logLo 88 := by decide
    have : (4477000 : ℝ) ≤ (logLo 88 : ℝ) := by exact_mod_cast d1
    exact (by linarith only [this, h1] : (4.477 : ℝ) ≤ Real.log (88 : ℝ)).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hqm_ge88))
  have hlogqm_le_d : Real.log (qm : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < qm)) (by exact_mod_cast hqm_le)
  have hpi_l : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hrw := part2_p123_bound_eq (x := x) (c := c) (by rw [hc_eq]; norm_num) (by linarith only [hx])
  dsimp only [δ] at hrw
  have hβ_eq : Real.log (c / 2) = Real.log (32 / 2 : ℝ) := by rw [hc_eq]
  set β := Real.log (32 / 2 : ℝ)
  have hp_id : p123 = (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (qm : ℝ) / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * Real.log x +
      (β ^ 2 / (2 * Real.pi) + 0.416 * β + (1.922 - β / Real.pi) * Real.log (qm : ℝ) + 11.232) := by
    dsimp [p123]; rw [hrw, hβ_eq]; ring
  have hp_hi : p123 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
      0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by
    rw [hp_id]
    have hlogx_nn : 0 ≤ Real.log x := by linarith only [hlogx_13]
    have hlogqm_nn : 0 ≤ Real.log (qm : ℝ) := by linarith only [hlogqm_lo]
    have ht1 : Real.log (qm : ℝ) / (2 * Real.pi) * Real.log x ≤ Real.log (d : ℝ) * Real.log x / (2 * Real.pi) := by
      have hdiv : Real.log (qm : ℝ) / (2 * Real.pi) ≤ Real.log (d : ℝ) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hlogqm_le_d (by positivity)
      exact (mul_le_mul_of_nonneg_right hdiv hlogx_nn).trans_eq (by ring)
    have ht2 : (- β / (2 * Real.pi) - 0.208) * Real.log x ≤ -0.649 * Real.log x := by
      have hdiv : (2.772588 : ℝ) / (2 * 3.141593) ≤ β / (2 * Real.pi) :=
        div_le_div₀ (by linarith only [h16.1]) h16.1 (by positivity) (by linarith only [hpi_h])
      have hneg : - β / (2 * Real.pi) = -(β / (2 * Real.pi)) := by ring
      have hcoef : - β / (2 * Real.pi) - 0.208 ≤ -0.649 := by linarith only [hdiv, hneg]
      exact mul_le_mul_of_nonneg_right hcoef hlogx_nn
    have ht3 : (1.922 - β / Real.pi) * Real.log (qm : ℝ) ≤ 1.04 * Real.log (d : ℝ) := by
      have hdiv : (2.772588 : ℝ) / 3.141593 ≤ β / Real.pi :=
        div_le_div₀ (by linarith only [h16.1]) h16.1 (by positivity) hpi_h.le
      have hcoef : 1.922 - β / Real.pi ≤ 1.04 := by linarith only [hdiv]
      have hpos : (0 : ℝ) ≤ 1.04 := by norm_num
      exact (mul_le_mul_of_nonneg_right hcoef hlogqm_nn).trans (mul_le_mul_of_nonneg_left hlogqm_le_d hpos)
    have ht4 : β ^ 2 / (2 * Real.pi) + 0.416 * β + 11.232 ≤ 13.61 := by
      have hsq : β ^ 2 ≤ (2.772595 : ℝ) ^ 2 := sq_le_sq' (by linarith only [h16.1, h16.2]) h16.2
      have hdiv : β ^ 2 / (2 * Real.pi) ≤ (2.772595 : ℝ) ^ 2 / (2 * 3.141592) :=
        div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_l])
      linarith only [hdiv, h16.2]
    have hmid : (Real.log (qm : ℝ) / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * Real.log x =
        Real.log (qm : ℝ) / (2 * Real.pi) * Real.log x + (- β / (2 * Real.pi) - 0.208) * Real.log x := by ring
    linarith only [hmid, ht1, ht2, ht3, ht4]
  have hp_lo : (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 ≤ p123 := by
    rw [hp_id]
    have hlogx_nn : 0 ≤ Real.log x := by linarith only [hlogx_13]
    have ht1 : 0 ≤ (Real.log (qm : ℝ) / (2 * Real.pi) - β / (2 * Real.pi) - 0.208) * Real.log x := by
      have h1 : (4.477 : ℝ) / (2 * 3.141593) ≤ Real.log (qm : ℝ) / (2 * Real.pi) :=
        div_le_div₀ (by linarith only [hlogqm_lo]) hlogqm_lo (by positivity) (by linarith only [hpi_h])
      have h2 : β / (2 * Real.pi) ≤ (2.772595 : ℝ) / (2 * 3.141592) :=
        div_le_div₀ (by linarith only [h16.1, h16.2]) h16.2 (by positivity) (by linarith only [hpi_l])
      have hcoef : 0 ≤ Real.log (qm : ℝ) / (2 * Real.pi) - β / (2 * Real.pi) - 0.208 := by linarith only [h1, h2]
      exact mul_nonneg hcoef hlogx_nn
    have ht2 : 15.8 ≤ β ^ 2 / (2 * Real.pi) + 0.416 * β + (1.922 - β / Real.pi) * Real.log (qm : ℝ) + 11.232 := by
      have hsq : (2.772588 : ℝ) ^ 2 ≤ β ^ 2 := sq_le_sq' (by linarith only [h16.1]) h16.1
      have hdiv1 : (2.772588 : ℝ) ^ 2 / (2 * 3.141593) ≤ β ^ 2 / (2 * Real.pi) :=
        div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_h])
      have hdiv2 : β / Real.pi ≤ (2.772595 : ℝ) / 3.141592 :=
        div_le_div₀ (by linarith only [h16.1, h16.2]) h16.2 (by positivity) hpi_l.le
      have h3 : (1.922 - 2.772595 / 3.141592) * 4.477 ≤ (1.922 - β / Real.pi) * Real.log (qm : ℝ) := by
        have hm1 : 1.922 - 2.772595 / 3.141592 ≤ 1.922 - β / Real.pi := by linarith only [hdiv2]
        have hpos : (0 : ℝ) ≤ 1.922 - 2.772595 / 3.141592 := by norm_num
        exact mul_le_mul hm1 hlogqm_lo (by norm_num) (by linarith only [hpos, hm1])
      linarith only [hdiv1, h16.1, h3]
    linarith only [ht1, ht2]
  exact ⟨hc_eq, hδ_pos, hδ_le, h774, hlogx_13, hp_hi, hp_lo⟩

private lemma part2_case2b_combine {d a : ℕ} {x : ℝ} (hGRH : GRHHyp) (hd : 176 ≤ d)
    (hφ32 : 32 ≤ d.totient) (ha : Nat.Coprime a d) (hx : 600000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    {φmin M_mult M_extra M_princ M_sh M_rem : ℝ} (hφ : φmin ≤ (d.totient : ℝ)) (hφmin : 32 ≤ φmin)
    (hM1 : ((Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1) *
      ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61)) ≤ M_mult)
    (hM2 : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x ≤ M_extra)
    (hM3 : (1 / φmin) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤ M_princ)
    (hM4 : (1 / φmin) * (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) ≤ M_sh)
    (hM5 : 0.75 * Real.log x + 0.5 * Real.log (d : ℝ) - (-0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≥ M_rem)
    (hMargin : M_mult + M_extra + M_princ + M_sh ≤ M_rem)
    (hLoExtra : (1 / φmin) * ((Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + 32 - 15.8) ≤ M_princ + M_sh)
    (hLoMult : ((32 / Real.sqrt x) ^ 2 / 8) * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≤ M_mult) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hbnd := part2_norm_error_bound hGRH (by omega : 3 ≤ d) ha (by linarith only [hx]) hd_lt
  have hp := part2_case2b_p123_bounds hd hφ32 hx hd_lt
  obtain ⟨hc_eq, hδ_pos, hδ_le, _, hlogx13, hp_hi, hp_lo⟩ := hp
  set φ : ℝ := (d.totient : ℝ)
  set c : ℝ := min φ 32
  set δ : ℝ := c / Real.sqrt x
  set qm := qmaxNat d
  have hδ_eq : δ = 32 / Real.sqrt x := by dsimp [δ]; rw [hc_eq]
  have hqm_le : qm ≤ d := by dsimp [qm, qmaxNat]; split_ifs <;> omega
  have hqm_pos : 0 < qm := by dsimp [qm, qmaxNat]; split_ifs <;> omega
  have hlogqm_le : Real.log (qm : ℝ) ≤ Real.log (d : ℝ) := Real.log_le_log (by exact_mod_cast hqm_pos) (by exact_mod_cast hqm_le)
  have hφ_pos : 0 < φ := by linarith only [hφ, hφmin]
  have hφ1_nn : 0 ≤ (φ - 1) / φ := div_nonneg (by linarith only [hφ, hφmin]) hφ_pos.le
  have hinv_le : 1 / φ ≤ 1 / φmin := one_div_le_one_div_of_le (by linarith only [hφmin]) hφ
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qm : ℝ) * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log (qm : ℝ) + 11.232
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qm : ℝ) + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
  have hextra_nn : 0 ≤ extra := by
    have h1 : 0 ≤ Real.log (qm : ℝ) := Real.log_nonneg (by exact_mod_cast hqm_pos)
    have h2 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have h3 : 0 ≤ Real.log x := by linarith only [hlogx13]
    have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hextra_le : extra ≤ (3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * (32 / Real.sqrt x)) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x)) := by
    dsimp [extra]; rw [hδ_eq]; linarith only [hlogqm_le]
  have hextra_div : extra / Real.sqrt x ≤ M_extra :=
    (div_le_div_of_nonneg_right hextra_le (Real.sqrt_nonneg x)).trans hM2
  have h_mult_pos : 0 ≤ Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1 := by
    have h1 : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by linarith only [hδ_pos])
    nlinarith only [h1, sq_nonneg δ]
  have hp123_pos : 0 ≤ p123 := by
    have : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 := by positivity
    linarith only [this, hp_lo]
  -- err_hi ≤ p123 + (1/φ)*(exp(δ)*(log x + 2δ)^2/(8*π) + 32*(1 + 1.2δ) - p123) + (φ-1)/φ * (...)
  set RHS_in := (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)
  have herr_hi_le : ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) + (c / φ) * (1 + 1.2 * δ) ≤ RHS_in := by
    have hsplit : ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
        (1 / φ) * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) + (c / φ) * (1 + 1.2 * δ) =
        p123 + (φ - 1) / φ * ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 + extra / Real.sqrt x) +
        (1 / φ) * ((Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          c * (1 + 1.2 * δ) - (p123 - (Real.log x) ^ 2 / (8 * Real.pi))) := by
      field_simp [hφ_pos.ne']; ring
    have hphi_le1 : (φ - 1) / φ ≤ 1 := by rw [div_le_one hφ_pos]; linarith only
    have hm1 : (φ - 1) / φ * ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 + extra / Real.sqrt x) ≤ M_mult + M_extra := by
      have ha : (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 ≤ M_mult := by
        calc (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123
            ≤ (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * ((Real.log x) ^ 2 / (8 * Real.pi) +
                Real.log (d : ℝ) * Real.log x / (2 * Real.pi) - 0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) :=
              mul_le_mul_of_nonneg_left hp_hi h_mult_pos
          _ ≤ M_mult := by rw [hδ_eq]; exact hM1
      have hnn : 0 ≤ (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) - 1) * p123 + extra / Real.sqrt x :=
        (add_nonneg (mul_nonneg h_mult_pos hp123_pos) (div_nonneg hextra_nn (Real.sqrt_nonneg x)))
      exact (mul_le_of_le_one_left hnn hphi_le1).trans (add_le_add ha hextra_div)
    have hq_sub : (Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
        c * (1 + 1.2 * δ) - (p123 - (Real.log x) ^ 2 / (8 * Real.pi)) ≤
        (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
        (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) := by
      rw [hc_eq, hδ_eq]; linarith only [hp_lo]
    have hq_nonneg : 0 ≤ (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
        (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) := by
      have he1 : 1 ≤ Real.exp (32 / Real.sqrt x) := Real.one_le_exp (by positivity)
      have h0 : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ Real.log x := by linarith only [hlogx13]
      have hnum : 0 ≤ Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2 := by
        nlinarith only [he1, h0, h2, div_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.sqrt_nonneg x)]
      have hpos_div : 0 ≤ (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) :=
        div_nonneg hnum (by positivity)
      linarith only [hpos_div, div_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.sqrt_nonneg x)]
    have hm2 : (1 / φ) * ((Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
        c * (1 + 1.2 * δ) - (p123 - (Real.log x) ^ 2 / (8 * Real.pi))) ≤ M_princ + M_sh := by
      have ha : (1 / φ) * ((Real.exp δ * (Real.log x + 2 * δ) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          c * (1 + 1.2 * δ) - (p123 - (Real.log x) ^ 2 / (8 * Real.pi))) ≤
          (1 / φ) * ((Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8)) :=
        mul_le_mul_of_nonneg_left hq_sub (by positivity)
      have hb : (1 / φ) * ((Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8)) ≤
          (1 / φmin) * ((Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8)) :=
        mul_le_mul_of_nonneg_right hinv_le hq_nonneg
      have hc1 : (1 / φmin) * ((Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8)) =
          (1 / φmin) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) +
          (1 / φmin) * (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) := by ring
      linarith only [ha, hb, hc1, hM3, hM4]
    have hp_rest_le : p123 - (Real.log x) ^ 2 / (8 * Real.pi) - Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤
        -0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by linarith only [hp_hi]
    have hrem_hi : p123 + M_mult + M_extra + M_princ + M_sh ≤ RHS_in := by
      dsimp only [RHS_in]
      linarith only [hp_rest_le, hM5, hMargin]
    linarith only [hsplit, hm1, hm2, hrem_hi]
  have herr_lo_le : ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ ≤ RHS_in := by
    have hsplit : ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
        (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
        (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c / φ =
        p123 + (φ - 1) / φ * ((δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
        (1 / φ) * ((Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c - (p123 - (Real.log x) ^ 2 / (8 * Real.pi))) := by
      field_simp [hφ_pos.ne']; ring
    have hphi_le1 : (φ - 1) / φ ≤ 1 := by rw [div_le_one hφ_pos]; linarith only
    have hm1 : (φ - 1) / φ * ((δ ^ 2 / 8) * p123 + extra / Real.sqrt x) ≤ M_mult + M_extra := by
      have ha : (δ ^ 2 / 8) * p123 ≤ M_mult := by
        have h1 : (δ ^ 2 / 8) * p123 ≤ ((32 / Real.sqrt x) ^ 2 / 8) * ((Real.log x) ^ 2 / (8 * Real.pi) +
            Real.log (d : ℝ) * Real.log x / (2 * Real.pi) - 0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) := by
          rw [hδ_eq]; exact mul_le_mul_of_nonneg_left hp_hi (by positivity)
        exact h1.trans hLoMult
      have hnn : 0 ≤ (δ ^ 2 / 8) * p123 + extra / Real.sqrt x :=
        (add_nonneg (mul_nonneg (by positivity) hp123_pos) (div_nonneg hextra_nn (Real.sqrt_nonneg x)))
      exact (mul_le_of_le_one_left hnn hphi_le1).trans (add_le_add ha hextra_div)
    have hq_sub : (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c - (p123 - (Real.log x) ^ 2 / (8 * Real.pi)) ≤
        (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + 32 - 15.8 := by
      rw [hc_eq]; linarith only [hp_lo]
    have hq_nn : 0 ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + 32 - 15.8 := by
      have h1 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
      have h2 : 0 ≤ Real.log x := by linarith only [hlogx13]
      have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h4 : 0 ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x := by positivity
      linarith only [h4]
    have hm2 : (1 / φ) * ((Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + c - (p123 - (Real.log x) ^ 2 / (8 * Real.pi))) ≤
        M_princ + M_sh := by
      have ha := mul_le_mul_of_nonneg_left hq_sub (by positivity : 0 ≤ 1 / φ)
      have hb := mul_le_mul_of_nonneg_right hinv_le hq_nn
      exact ha.trans (hb.trans hLoExtra)
    have hp_rest_le : p123 - (Real.log x) ^ 2 / (8 * Real.pi) - Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤
        -0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by linarith only [hp_hi]
    have hrem_lo : p123 + M_mult + M_extra + M_princ + M_sh ≤ RHS_in := by
      dsimp only [RHS_in]
      linarith only [hp_rest_le, hM5, hMargin]
    linarith only [hsplit, hm1, hm2, hrem_lo]
  have hsx_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [abs_sub_le_iff]
  change _ ≤ Real.sqrt x * RHS_in ∧ _ ≤ Real.sqrt x * RHS_in
  constructor
  · have hhi := mul_le_mul_of_nonneg_left herr_hi_le hsx_nn
    dsimp only [φ, c, δ, qm, p123, extra] at hhi
    linarith only [hbnd.2, hhi]
  · have hlo := mul_le_mul_of_nonneg_left herr_lo_le hsx_nn
    dsimp only [φ, c, δ, qm, p123, extra] at hlo
    linarith only [hbnd.1, hlo]

private lemma part2_case2b_large_x (hGRH : GRHHyp) {d a : ℕ} (hd : 176 ≤ d)
    (hφ32 : 32 ≤ d.totient) (ha : Nat.Coprime a d) {x : ℝ} (hx : 1200000 ≤ x)
    (hd_lt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hx600 : (600000 : ℝ) ≤ x := by linarith only [hx]
  have h1095 : (1095 : ℝ) ≤ Real.sqrt x := by
    calc (1095 : ℝ) = Real.sqrt (1095 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith only [hx])
  have hs0 : (1095 : ℝ) ≤ Real.sqrt 1200000 := by
    calc (1095 : ℝ) = Real.sqrt (1095 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 1200000 := Real.sqrt_le_sqrt (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_le : Real.log (d : ℝ) ≤ Real.log x / 2 := by
    have h1 := Real.log_le_log hd_pos hd_lt.le
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith only [hx])] at h1
    linarith only [h1]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hx_pos : 0 < x := by linarith only [hx]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hδ : 32 / Real.sqrt x ≤ 0.03 := by
    calc 32 / Real.sqrt x ≤ 32 / 1095 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1095
      _ ≤ 0.03 := by norm_num
  have hδ_nn : 0 ≤ 32 / Real.sqrt x := by positivity
  have hL0 : (13.997 : ℝ) ≤ Real.log 1200000 ∧ Real.log 1200000 ≤ 13.999 := by
    obtain ⟨h1, h2⟩ := logLo_le_log_le_logHi (n := 1200000) (by norm_num)
    have d1 : (13997000 : ℕ) ≤ logLo 1200000 := by decide
    have d2 : logHi 1200000 ≤ 13999000 := by decide
    exact ⟨by linarith only [show (13997000 : ℝ) ≤ (logLo 1200000 : ℝ) from by exact_mod_cast d1, h1],
           by linarith only [show (logHi 1200000 : ℝ) ≤ 13999000 from by exact_mod_cast d2, h2]⟩
  have hLx_lo : (13.997 : ℝ) ≤ Real.log x := hL0.1.trans (Real.log_le_log (by norm_num) hx)
  have ha2 := log_pow_div_sqrt_anti 2 (by decide) (by norm_num : (340000 : ℝ) ≤ 1200000) hx
  have ha1 := log_pow_div_sqrt_anti 1 (by decide) (by norm_num : (340000 : ℝ) ≤ 1200000) hx
  simp only [pow_one] at ha1
  have haq := case2b_quad_div_sqrt_anti (by norm_num : (600000 : ℝ) ≤ 1200000) hx
  have hpi_l : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hq0_le : ((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x ≤ 0.0113 := by
    have h1 : ((Real.log 1200000) ^ 2 / (8 * Real.pi) - 0.649 * Real.log 1200000 + 13.61) / Real.sqrt 1200000 ≤
        (13.999 ^ 2 / (8 * 3.141592) - 0.649 * 13.997 + 13.61) / 1095 := by
      have hnum : (Real.log 1200000) ^ 2 / (8 * Real.pi) - 0.649 * Real.log 1200000 + 13.61 ≤
          13.999 ^ 2 / (8 * 3.141592) - 0.649 * 13.997 + 13.61 := by
        have hsq : (Real.log 1200000) ^ 2 ≤ 13.999 ^ 2 := sq_le_sq' (by linarith only [hL0.1]) hL0.2
        have hdiv : (Real.log 1200000) ^ 2 / (8 * Real.pi) ≤ 13.999 ^ 2 / (8 * 3.141592) :=
          div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_l])
        linarith only [hdiv, hL0.1]
      have hnum_nn : (0 : ℝ) ≤ 13.999 ^ 2 / (8 * 3.141592) - 0.649 * 13.997 + 13.61 := by norm_num
      exact div_le_div₀ hnum_nn hnum (by norm_num) hs0
    linarith only [haq, h1]
  have hd_t1 : (Real.log x) ^ 2 / (4 * Real.pi) / Real.sqrt x ≤ 0.0143 := by
    have h1 : (Real.log 1200000) ^ 2 / Real.sqrt 1200000 ≤ 13.999 ^ 2 / 1095 :=
      div_le_div₀ (by positivity) (sq_le_sq' (by linarith only [hL0.1]) hL0.2) (by norm_num) hs0
    have h2 : (Real.log x) ^ 2 / (4 * Real.pi) / Real.sqrt x = ((Real.log x) ^ 2 / Real.sqrt x) / (4 * Real.pi) := by ring
    rw [h2]
    have h3 : ((Real.log x) ^ 2 / Real.sqrt x) / (4 * Real.pi) ≤ (13.999 ^ 2 / 1095) / (4 * 3.141592) :=
      div_le_div₀ (by positivity) (ha2.trans h1) (by positivity) (by linarith only [hpi_l])
    linarith only [h3]
  have hd_t2 : 0.52 * Real.log x / Real.sqrt x ≤ 0.0067 := by
    have h1 : Real.log 1200000 / Real.sqrt 1200000 ≤ 13.999 / 1095 :=
      div_le_div₀ (by linarith only [hL0.1]) hL0.2 (by norm_num) hs0
    calc 0.52 * Real.log x / Real.sqrt x = 0.52 * (Real.log x / Real.sqrt x) := by ring
      _ ≤ 0.52 * (13.999 / 1095) := mul_le_mul_of_nonneg_left (ha1.trans h1) (by norm_num)
      _ ≤ 0.0067 := by norm_num
  have hM1 : ((Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1) *
      ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61)) ≤ 0.54 := by
    have hex := exp_half_mul_factor_le hδ_nn (by linarith only [hδ])
    have he1 : Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1 ≤ 0.509 * (32 / Real.sqrt x) := by
      have : (32 / Real.sqrt x) * (0.5 + 0.3 * (32 / Real.sqrt x)) ≤ 0.509 * (32 / Real.sqrt x) := by nlinarith only [hδ, hδ_nn]
      linarith only [hex, this]
    have hhe : 0 ≤ Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1 := by
      have h1 := Real.one_le_exp (by positivity : 0 ≤ 32 / Real.sqrt x / 2)
      nlinarith only [h1, sq_nonneg (32 / Real.sqrt x)]
    have hup : (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 ≤
        ((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) + (Real.log x) ^ 2 / (4 * Real.pi) + 0.52 * Real.log x := by
      have hm := mul_le_mul_of_nonneg_right hlogd_le hlogx_nn
      have hdiv : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤ (Real.log x) ^ 2 / (4 * Real.pi) := by
        calc Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤ (Real.log x / 2 * Real.log x) / (2 * Real.pi) := div_le_div_of_nonneg_right hm (by positivity)
          _ = (Real.log x) ^ 2 / (4 * Real.pi) := by ring
      linarith only [hdiv, hlogd_le]
    have hnn_up : 0 ≤ ((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) + (Real.log x) ^ 2 / (4 * Real.pi) + 0.52 * Real.log x := by
      have hp := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt
      have h0 : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 := by positivity
      linarith only [h0, hp.2.2.2.2.2.2, hp.2.2.2.2.2.1, hup]
    calc _ ≤ (0.509 * (32 / Real.sqrt x)) * (((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) + (Real.log x) ^ 2 / (4 * Real.pi) + 0.52 * Real.log x) :=
          mul_le_mul he1 hup (by have hp := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt; linarith only [hp.2.2.2.2.2.2, hp.2.2.2.2.2.1, show 0 ≤ (Real.log x)^2/(8*Real.pi) + 15.8 by positivity]) (by positivity)
      _ = (0.509 * 32) * ((((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x) +
          ((Real.log x) ^ 2 / (4 * Real.pi) / Real.sqrt x) + (0.52 * Real.log x / Real.sqrt x)) := by ring
      _ ≤ (0.509 * 32) * (0.0113 + 0.0143 + 0.0067) := by nlinarith only [hq0_le, hd_t1, hd_t2]
      _ ≤ 0.54 := by norm_num
  have hM2 : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x ≤ 0.25 := by
    have hlogx_div : Real.log x / Real.sqrt x ≤ 13.999 / 1095 :=
      ha1.trans (div_le_div₀ (by linarith only [hL0.1]) hL0.2 (by norm_num) hs0)
    have hinv_s : 1 / Real.sqrt x ≤ 1 / 1095 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1095
    have hsq_div : (Real.log x) ^ 2 / Real.sqrt x ≤ 13.999 ^ 2 / 1095 :=
      ha2.trans (div_le_div₀ (by positivity) (sq_le_sq' (by linarith only [hL0.1]) hL0.2) (by norm_num) hs0)
    have ht_a : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012) / Real.sqrt x ≤ 0.042 := by
      have h1 : (3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 ≤ 1.965 * Real.log x + 17.682 := by
        linarith only [hlogd_le]
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg x)
      have hsep : (1.965 * Real.log x + 17.682) / Real.sqrt x = 1.965 * (Real.log x / Real.sqrt x) + 17.682 * (1 / Real.sqrt x) := by ring
      nlinarith only [h2, hsep, hlogx_div, hinv_s]
    have ht_b : 5 * (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x ≤ 0.0645 := by
      calc 5 * (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x
          = 5 * (Real.log x / Real.sqrt x) + 10 * (32 / Real.sqrt x) * (1 / Real.sqrt x) := by ring
        _ ≤ 5 * (13.999 / 1095) + 10 * 0.03 * (1 / 1095) := by gcongr
        _ ≤ 0.0645 := by norm_num
    have ht_c : (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x ≤ 0.1305 := by
      have h0 : Real.log (d : ℝ) / Real.log 2 ≤ (Real.log x / 2) / 0.693147 :=
        div_le_div₀ (div_nonneg hlogx_nn (by norm_num)) hlogd_le (by norm_num) hlog2.le
      have h1 : (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x)) ≤
          ((Real.log x / 2) / 0.693147) * (Real.log x + 0.06) := by
        apply mul_le_mul h0 (by linarith only [hδ]) (by positivity) (by positivity)
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg x)
      have hsep : ((Real.log x / 2) / 0.693147) * (Real.log x + 0.06) / Real.sqrt x =
          (1 / (2 * 0.693147)) * ((Real.log x) ^ 2 / Real.sqrt x) + (0.06 / (2 * 0.693147)) * (Real.log x / Real.sqrt x) := by ring
      nlinarith only [h2, hsep, hsq_div, hlogx_div]
    have hsplit : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
        (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x =
        ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012) / Real.sqrt x +
        5 * (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x +
        (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x := by ring
    linarith only [hsplit, ht_a, ht_b, ht_c]
  have hM3 : (1 / (32 : ℝ)) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤ 0.011 := by
    have hed := exp_mul_log_sq_diff_le hlogx_nn hδ_nn (by linarith only [hδ])
    have hsq_div : (Real.log x) ^ 2 / Real.sqrt x ≤ 13.999 ^ 2 / 1095 :=
      ha2.trans (div_le_div₀ (by positivity) (sq_le_sq' (by linarith only [hL0.1]) hL0.2) (by norm_num) hs0)
    have hlogx_div : Real.log x / Real.sqrt x ≤ 13.999 / 1095 :=
      ha1.trans (div_le_div₀ (by linarith only [hL0.1]) hL0.2 (by norm_num) hs0)
    have hinv_s : 1 / Real.sqrt x ≤ 1 / 1095 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1095
    have hnum : (32 / Real.sqrt x) * (1.03 * (Real.log x) ^ 2 + 4.23 * Real.log x + 0.24) ≤ 32 * 0.24 := by
      have heq : (32 / Real.sqrt x) * (1.03 * (Real.log x) ^ 2 + 4.23 * Real.log x + 0.24) =
          32 * (1.03 * ((Real.log x) ^ 2 / Real.sqrt x) + 4.23 * (Real.log x / Real.sqrt x) + 0.24 * (1 / Real.sqrt x)) := by ring
      rw [heq]; nlinarith only [hsq_div, hlogx_div, hinv_s]
    have hdiv : (1 / (32 : ℝ)) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤
        0.24 / (8 * 3.141592) := by
      have h1 := (hed.trans hnum)
      have h2 : (1 / (32 : ℝ)) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) ≤ 0.24 := by linarith only [h1]
      exact (div_le_div₀ (by norm_num) h2 (by positivity) (by linarith only [hpi_l]))
    linarith only [hdiv]
  have hM4 : (1 / (32 : ℝ)) * (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) ≤ 0.55 := by nlinarith only [hδ]
  have hM5 : 0.75 * Real.log x + 0.5 * Real.log (d : ℝ) - (-0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≥ 2.18 := by
    nlinarith only [hlogd_le, hLx_lo]
  have hLoEx : (1 / (32 : ℝ)) * ((Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + 32 - 15.8) ≤ 0.011 + 0.55 := by
    have hsq_div : (Real.log x) ^ 2 / Real.sqrt x ≤ 13.999 ^ 2 / 1095 :=
      ha2.trans (div_le_div₀ (by positivity) (sq_le_sq' (by linarith only [hL0.1]) hL0.2) (by norm_num) hs0)
    have h0 : (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x ≤ ((Real.log x / 2) / 0.693147) * Real.log x / Real.sqrt x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div₀ (div_nonneg hlogx_nn (by norm_num)) hlogd_le (by norm_num) hlog2.le) hlogx_nn) (Real.sqrt_nonneg x)
    have h1 : ((Real.log x / 2) / 0.693147) * Real.log x / Real.sqrt x = (1 / (2 * 0.693147)) * ((Real.log x) ^ 2 / Real.sqrt x) := by ring
    nlinarith only [h0, h1, hsq_div]
  have hLoMu : ((32 / Real.sqrt x) ^ 2 / 8) * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
      0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≤ 0.54 := by
    have he1 : (32 / Real.sqrt x) ^ 2 / 8 ≤ 0.509 * (32 / Real.sqrt x) := by nlinarith only [hδ, hδ_nn]
    have hex := exp_half_mul_factor_le hδ_nn (by linarith only [hδ])
    have he_ge : (32 / Real.sqrt x) ^ 2 / 8 ≤ Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1 := by
      have h1 := Real.one_le_exp (by positivity : 0 ≤ 32 / Real.sqrt x / 2)
      nlinarith only [h1, sq_nonneg (32 / Real.sqrt x)]
    have hp := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt
    have hnn : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by
      have : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 := by positivity
      linarith only [this, hp.2.2.2.2.2.2, hp.2.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_right he_ge hnn).trans hM1
  exact part2_case2b_combine hGRH hd hφ32 ha hx600 hd_lt (by exact_mod_cast hφ32) (le_refl 32)
    hM1 hM2 hM3 hM4 hM5 (by norm_num) hLoEx hLoMu

private lemma part2_case2b_mid_x (hGRH : GRHHyp) {d a : ℕ} (hd : 176 ≤ d)
    (hφ32 : 32 ≤ d.totient) (ha : Nat.Coprime a d) {x₀ x : ℝ} (hx₀ : 600000 ≤ x₀) (hx : x₀ ≤ x)
    (hd_lt : (d : ℝ) < Real.sqrt x) {sx₀ φmin L0l L0h Dh M_mult M_extra M_princ M_sh M_rem : ℝ}
    (hsx₀ : sx₀ ≤ Real.sqrt x₀) (hsx₀_pos : 0 < sx₀)
    (hL0 : L0l ≤ Real.log x₀ ∧ Real.log x₀ ≤ L0h) (hL0_pos : 0 < L0l)
    (hd_log : Real.log (d : ℝ) ≤ Dh) (hd_log_nn : 0 ≤ Dh)
    (hφ : φmin ≤ (d.totient : ℝ)) (hφmin : 32 ≤ φmin)
    (hC1 : 16.416 * ((L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61 + Dh * L0h / (2 * 3.141592) + 1.04 * Dh) / sx₀) ≤ M_mult)
    (hC2 : ((3 / 2 : ℝ) * (2.62 * Dh + 11.78) + 0.012 + (5 + Dh / 0.693147) * (L0h + 0.084)) / sx₀ ≤ M_extra)
    (hC3 : (1 / φmin) * 32 * ((1.03 * L0h ^ 2 + 4.23 * L0h + 0.24) / sx₀) / (8 * 3.141592) ≤ M_princ)
    (hC4 : (1 / φmin) * (32 * (1 + 1.2 * (32 / sx₀)) - 15.8) ≤ M_sh)
    (hC5 : 1.399 * L0l - 0.54 * Dh - 13.61 ≥ M_rem)
    (hMargin : M_mult + M_extra + M_princ + M_sh ≤ M_rem)
    (hLoEx : (1 / φmin) * ((Dh / 0.693147) * (L0h / sx₀) + 32 - 15.8) ≤ M_princ + M_sh) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hx600 : 600000 ≤ x := by linarith only [hx₀, hx]
  have hsx_ge : sx₀ ≤ Real.sqrt x := hsx₀.trans (Real.sqrt_le_sqrt hx)
  have hδ : 32 / Real.sqrt x ≤ 0.042 := by
    obtain ⟨hc32, _, hδ0, _⟩ := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt
    rw [hc32] at hδ0
    exact hδ0
  have hδ_nn : 0 ≤ 32 / Real.sqrt x := by positivity
  have hLx_lo : L0l ≤ Real.log x := hL0.1.trans (Real.log_le_log (by linarith only [hx₀]) hx)
  have ha2 := log_pow_div_sqrt_anti 2 (by decide) (by linarith only [hx₀]) hx
  have ha1 := log_pow_div_sqrt_anti 1 (by decide) (by linarith only [hx₀]) hx
  simp only [pow_one] at ha1
  have haq := case2b_quad_div_sqrt_anti hx₀ hx
  have hpi_l : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hlog2 : (0.693147 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hlogx_nn : 0 ≤ Real.log x := by linarith only [hL0_pos, hLx_lo]
  have hL0h_ge : 0 ≤ L0h := by linarith only [hL0_pos, hL0.1, hL0.2]
  have hq0_le : ((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x ≤
      (L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61) / sx₀ := by
    have hnum : (Real.log x₀) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x₀ + 13.61 ≤
        L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61 := by
      have hsq : (Real.log x₀) ^ 2 ≤ L0h ^ 2 := sq_le_sq' (by linarith only [hL0_pos, hL0.1, hL0.2]) hL0.2
      have hdiv : (Real.log x₀) ^ 2 / (8 * Real.pi) ≤ L0h ^ 2 / (8 * 3.141592) :=
        div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_l])
      linarith only [hdiv, hL0.1]
    have hnn : 0 ≤ L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61 := by
      have hs := div_nonneg (sq_nonneg (L0h - 8.156)) (by norm_num : (0 : ℝ) ≤ 8 * 3.141592)
      have hs_eq : (L0h - 8.156) ^ 2 / (8 * 3.141592) =
          L0h ^ 2 / (8 * 3.141592) - (16.312 / (8 * 3.141592)) * L0h + 66.520336 / (8 * 3.141592) := by ring
      have h1 : (0 : ℝ) ≤ L0h ^ 2 / (8 * 3.141592) - 0.649 * L0h + 13.61 := by
        linarith only [hs, hs_eq, hL0h_ge]
      linarith only [h1, hL0.1, hL0.2]
    exact haq.trans (div_le_div₀ hnn hnum hsx₀_pos hsx₀)
  have hlogx_div : Real.log x / Real.sqrt x ≤ L0h / sx₀ :=
    ha1.trans (div_le_div₀ hL0h_ge hL0.2 hsx₀_pos hsx₀)
  have hsq_div : (Real.log x) ^ 2 / Real.sqrt x ≤ L0h ^ 2 / sx₀ :=
    ha2.trans (div_le_div₀ (by positivity) (sq_le_sq' (by linarith only [hL0_pos, hL0.1, hL0.2]) hL0.2) hsx₀_pos hsx₀)
  have hinv_s : 1 / Real.sqrt x ≤ 1 / sx₀ := div_le_div_of_nonneg_left (by norm_num) hsx₀_pos hsx_ge
  have hM1 : ((Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1) *
      ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61)) ≤ M_mult := by
    have hex := exp_half_mul_factor_le hδ_nn (by linarith only [hδ])
    have he1 : Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1 ≤ 0.513 * (32 / Real.sqrt x) := by
      have : (32 / Real.sqrt x) * (0.5 + 0.3 * (32 / Real.sqrt x)) ≤ 0.513 * (32 / Real.sqrt x) := by nlinarith only [hδ, hδ_nn]
      linarith only [hex, this]
    have hp := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt
    have hnn : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by
      have : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 := by positivity
      linarith only [this, hp.2.2.2.2.2.2, hp.2.2.2.2.2.1]
    have hmul := mul_le_mul_of_nonneg_right he1 hnn
    have hfac : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) / Real.sqrt x ≤ Dh * L0h / (2 * 3.141592) / sx₀ := by
      have h1 : Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤ Dh * (L0h / sx₀) :=
        mul_le_mul hd_log hlogx_div (div_nonneg hlogx_nn (Real.sqrt_nonneg x)) hd_log_nn
      have h2 : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) / Real.sqrt x =
          (Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) / (2 * Real.pi) := by ring
      have h2pi : 2 * (3.141592 : ℝ) ≤ 2 * Real.pi := by linarith only [hpi_l]
      have h3 : (Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) / (2 * Real.pi) ≤ (Dh * (L0h / sx₀)) / (2 * 3.141592) :=
        div_le_div₀ (by positivity) h1 (by positivity) h2pi
      rw [h2]; exact h3.trans_eq (by ring)
    have hd_div : 1.04 * Real.log (d : ℝ) / Real.sqrt x ≤ 1.04 * Dh / sx₀ := by
      have h1 := mul_le_mul hd_log hinv_s (by positivity) hd_log_nn
      have h2 : 1.04 * Real.log (d : ℝ) / Real.sqrt x = 1.04 * (Real.log (d : ℝ) * (1 / Real.sqrt x)) := by ring
      have h3 : 1.04 * Dh / sx₀ = 1.04 * (Dh * (1 / sx₀)) := by ring
      nlinarith only [h1, h2, h3]
    have heq : (0.513 * (32 / Real.sqrt x)) * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) - 0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) =
        16.416 * (((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x +
          Real.log (d : ℝ) * Real.log x / (2 * Real.pi) / Real.sqrt x + 1.04 * Real.log (d : ℝ) / Real.sqrt x) := by ring
    have hsum_le : (((Real.log x) ^ 2 / (8 * Real.pi) - 0.649 * Real.log x + 13.61) / Real.sqrt x +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) / Real.sqrt x + 1.04 * Real.log (d : ℝ) / Real.sqrt x) ≤
        ((L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61 + Dh * L0h / (2 * 3.141592) + 1.04 * Dh) / sx₀) := by
      have heq2 : (L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61 + Dh * L0h / (2 * 3.141592) + 1.04 * Dh) / sx₀ =
          (L0h ^ 2 / (8 * 3.141592) - 0.649 * L0l + 13.61) / sx₀ + Dh * L0h / (2 * 3.141592) / sx₀ + 1.04 * Dh / sx₀ := by ring
      linarith only [hq0_le, hfac, hd_div, heq2]
    exact hmul.trans (by rw [heq]; exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans hC1)
  have hM2 : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x ≤ M_extra := by
    have hd2 : Real.log (d : ℝ) / Real.log 2 ≤ Dh / 0.693147 := div_le_div₀ hd_log_nn hd_log (by norm_num) hlog2.le
    have hnum_le : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
        (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x ≤
        (((3 / 2 : ℝ) * (2.62 * Dh + 11.78) + 0.012) / sx₀) +
        (5 + Dh / 0.693147) * (L0h / sx₀ + 0.084 / sx₀) := by
      have ha : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012) / Real.sqrt x ≤
          ((3 / 2 : ℝ) * (2.62 * Dh + 11.78) + 0.012) / sx₀ :=
        div_le_div₀ (by positivity) (by linarith only [hd_log]) hsx₀_pos hsx_ge
      have hb : (5 + Real.log (d : ℝ) / Real.log 2) * ((Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x) ≤
          (5 + Dh / 0.693147) * (L0h / sx₀ + 0.084 / sx₀) := by
        have h1 : (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x ≤ L0h / sx₀ + 0.084 / sx₀ := by
          have h0 : 2 * (32 / Real.sqrt x) / Real.sqrt x ≤ 0.084 / sx₀ :=
            div_le_div₀ (by norm_num) (by linarith only [hδ]) hsx₀_pos hsx_ge
          have hsep : (Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x = Real.log x / Real.sqrt x + 2 * (32 / Real.sqrt x) / Real.sqrt x := by ring
          linarith only [hsep, hlogx_div, h0]
        exact mul_le_mul (by linarith only [hd2]) h1 (by positivity) (by positivity)
      have hsep : ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012 +
          5 * (Real.log x + 2 * (32 / Real.sqrt x)) +
          (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * (32 / Real.sqrt x))) / Real.sqrt x =
          ((3 / 2 : ℝ) * (2.62 * Real.log (d : ℝ) + 11.78) + 0.012) / Real.sqrt x +
          (5 + Real.log (d : ℝ) / Real.log 2) * ((Real.log x + 2 * (32 / Real.sqrt x)) / Real.sqrt x) := by ring
      linarith only [hsep, ha, hb]
    have heq : (((3 / 2 : ℝ) * (2.62 * Dh + 11.78) + 0.012) / sx₀) + (5 + Dh / 0.693147) * (L0h / sx₀ + 0.084 / sx₀) =
        ((3 / 2 : ℝ) * (2.62 * Dh + 11.78) + 0.012 + (5 + Dh / 0.693147) * (L0h + 0.084)) / sx₀ := by ring
    linarith only [hnum_le, heq, hC2]
  have hM3 : (1 / φmin) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤ M_princ := by
    have hed := exp_mul_log_sq_diff_le hlogx_nn hδ_nn (by linarith only [hδ])
    have hnum : (32 / Real.sqrt x) * (1.03 * (Real.log x) ^ 2 + 4.23 * Real.log x + 0.24) ≤
        32 * ((1.03 * L0h ^ 2 + 4.23 * L0h + 0.24) / sx₀) := by
      have heq : (32 / Real.sqrt x) * (1.03 * (Real.log x) ^ 2 + 4.23 * Real.log x + 0.24) =
          32 * (1.03 * ((Real.log x) ^ 2 / Real.sqrt x) + 4.23 * (Real.log x / Real.sqrt x) + 0.24 * (1 / Real.sqrt x)) := by ring
      have heq2 : 32 * ((1.03 * L0h ^ 2 + 4.23 * L0h + 0.24) / sx₀) =
          32 * (1.03 * (L0h ^ 2 / sx₀) + 4.23 * (L0h / sx₀) + 0.24 * (1 / sx₀)) := by ring
      rw [heq, heq2]; nlinarith only [hsq_div, hlogx_div, hinv_s]
    have hdiv : (1 / φmin) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) / (8 * Real.pi) ≤
        (1 / φmin) * 32 * ((1.03 * L0h ^ 2 + 4.23 * L0h + 0.24) / sx₀) / (8 * 3.141592) := by
      have h1 : (1 / φmin) * (Real.exp (32 / Real.sqrt x) * (Real.log x + 2 * (32 / Real.sqrt x)) ^ 2 - (Real.log x) ^ 2) ≤
          (1 / φmin) * 32 * ((1.03 * L0h ^ 2 + 4.23 * L0h + 0.24) / sx₀) := by
        have := mul_le_mul_of_nonneg_left (hed.trans hnum) (by positivity : 0 ≤ 1 / φmin)
        linarith only [this]
      exact div_le_div₀ (by positivity) h1 (by positivity) (by linarith only [hpi_l])
    exact hdiv.trans hC3
  have hM4 : (1 / φmin) * (32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8) ≤ M_sh := by
    have h1 : 32 * (1 + 1.2 * (32 / Real.sqrt x)) - 15.8 ≤ 32 * (1 + 1.2 * (32 / sx₀)) - 15.8 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 32) hsx₀_pos hsx_ge
      linarith only [this]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / φmin)).trans hC4
  have hM5 : 0.75 * Real.log x + 0.5 * Real.log (d : ℝ) - (-0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≥ M_rem := by
    nlinarith only [hLx_lo, hd_log, hC5]
  have hLoEx' : (1 / φmin) * ((Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x + 32 - 15.8) ≤ M_princ + M_sh := by
    have h1 : (Real.log (d : ℝ) / Real.log 2) * (Real.log x / Real.sqrt x) ≤ (Dh / 0.693147) * (L0h / sx₀) :=
      mul_le_mul (div_le_div₀ hd_log_nn hd_log (by norm_num) hlog2.le) hlogx_div (by positivity) (by positivity)
    have h2 : (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x = (Real.log (d : ℝ) / Real.log 2) * (Real.log x / Real.sqrt x) := by ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity : 0 ≤ 1 / φmin)).trans hLoEx
  have hLoMu : ((32 / Real.sqrt x) ^ 2 / 8) * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
      0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61) ≤ M_mult := by
    have he_ge : (32 / Real.sqrt x) ^ 2 / 8 ≤ Real.exp (32 / Real.sqrt x / 2) * (1 + (32 / Real.sqrt x) ^ 2 / 8) - 1 := by
      have h1 := Real.one_le_exp (by positivity : 0 ≤ 32 / Real.sqrt x / 2)
      nlinarith only [h1, sq_nonneg (32 / Real.sqrt x)]
    have hp := part2_case2b_p123_bounds hd hφ32 hx600 hd_lt
    have hnn : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) -
        0.649 * Real.log x + 1.04 * Real.log (d : ℝ) + 13.61 := by
      have : 0 ≤ (Real.log x) ^ 2 / (8 * Real.pi) + 15.8 := by positivity
      linarith only [this, hp.2.2.2.2.2.2, hp.2.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_right he_ge hnn).trans hM1
  exact part2_case2b_combine hGRH hd hφ32 ha hx600 hd_lt hφ hφmin hM1 hM2 hM3 hM4 hM5 hMargin hLoEx' hLoMu

private lemma case2b_phi32_check :
    allRange 12 176 1747 (fun d => decide (32 ≤ fastPhi d)) = true := by decide +kernel

private lemma case2b_mid_split_check :
    allRange 11 176 920 (fun d =>
      let ph := fastPhi d
      decide (128 ≤ ph || (64 ≤ ph && d ≤ 462) || (32 ≤ ph && d ≤ 210))) = true := by decide +kernel

private lemma case2b_totient_ge32 {d : ℕ} (hd : 176 ≤ d) : 32 ≤ d.totient := by
  by_cases h1923 : d < 1923
  · have h := allRange_spec 12 176 1747 _ case2b_phi32_check d hd (by omega)
    rw [fastPhi_eq_totient (by omega) (by omega)] at h
    exact decide_eq_true_eq.mp h
  · have h2 := two_mul_totient_sq_ge (by omega : 1 ≤ d)
    by_contra hlt
    push_neg at hlt
    have : d.totient ≤ 31 := by omega
    nlinarith only [h2, this, show 1923 ≤ d from by omega]

private lemma case2b_log_val {n a b : ℕ} (hn : 1 ≤ n) (ha : a ≤ logLo n) (hb : logHi n ≤ b) :
    (a : ℝ) / 1000000 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (b : ℝ) / 1000000 := by
  obtain ⟨h1, h2⟩ := logLo_le_log_le_logHi hn
  have ha' : (a : ℝ) ≤ (logLo n : ℝ) := by exact_mod_cast ha
  have hb' : (logHi n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  exact ⟨by linarith only [ha', h1], by linarith only [hb', h2]⟩

lemma part2_case2b (hGRH : GRHHyp) {d a : ℕ} (hd : 176 ≤ d) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : 600000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hφ32 := case2b_totient_ge32 hd
  by_cases hx1200 : 1200000 ≤ x
  · exact part2_case2b_large_x hGRH hd hφ32 ha hx1200 hd_lt
  · have hd_lt_1200 : (d : ℝ) < Real.sqrt 1200000 := hd_lt.trans (Real.sqrt_lt_sqrt (by linarith only [hx]) (by linarith only [hx1200]))
    have hd_le_1095 : d ≤ 1095 := by
      have : (d : ℝ) < 1096 := hd_lt_1200.trans (by
        calc Real.sqrt 1200000 < Real.sqrt (1096 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 1096 := Real.sqrt_sq (by norm_num))
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hspec := allRange_spec 11 176 920 _ case2b_mid_split_check d hd (by omega)
    rw [fastPhi_eq_totient (by omega) (by omega)] at hspec
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true] at hspec
    have hL600 := case2b_log_val (n := 600000) (by norm_num) (by decide : 13304680 ≤ logLo 600000) (by decide : logHi 600000 ≤ 13304710)
    have hL810 := case2b_log_val (n := 810000) (by norm_num) (by decide : 13604780 ≤ logLo 810000) (by decide : logHi 810000 ≤ 13604810)
    have hs774 : (774 : ℝ) ≤ Real.sqrt 600000 := by
      calc (774 : ℝ) = Real.sqrt (774 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 600000 := Real.sqrt_le_sqrt (by norm_num)
    have hs900 : (900 : ℝ) ≤ Real.sqrt 810000 := by
      calc (900 : ℝ) = Real.sqrt (900 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 810000 := Real.sqrt_le_sqrt (by norm_num)
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rcases hspec with (h128 | ⟨h64, hd462⟩) | ⟨h32, hd210⟩
    · by_cases hx810 : 810000 ≤ x
      · have hD := case2b_log_val (n := 1095) (by norm_num) (by decide : 6998500 ≤ logLo 1095) (by decide : logHi 1095 ≤ 6998525)
        have hd_log := (Real.log_le_log hd_real_pos (by exact_mod_cast hd_le_1095)).trans hD.2
        exact part2_case2b_mid_x hGRH hd hφ32 ha (by norm_num) hx810 hd_lt hs900 (by norm_num)
          hL810 (by norm_num) hd_log (by norm_num) (by exact_mod_cast h128 : (128 : ℝ) ≤ (d.totient : ℝ)) (by norm_num)
          (by norm_num : _ ≤ (0.64 : ℝ)) (by norm_num : _ ≤ (0.29 : ℝ)) (by norm_num : _ ≤ (0.004 : ℝ))
          (by norm_num : _ ≤ (0.14 : ℝ)) (by norm_num : (1.64 : ℝ) ≤ _) (by norm_num) (by norm_num)
      · have hd_lt_810 : (d : ℝ) < Real.sqrt 810000 := hd_lt.trans (Real.sqrt_lt_sqrt (by linarith only [hx]) (by linarith only [hx810]))
        have hd_le_899 : d ≤ 899 := by
          have : (d : ℝ) < 900 := hd_lt_810.trans_eq (by
            calc Real.sqrt 810000 = Real.sqrt (900 ^ 2) := by norm_num
              _ = 900 := Real.sqrt_sq (by norm_num))
          exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
        have hD := case2b_log_val (n := 899) (by norm_num) (by decide : 6801200 ≤ logLo 899) (by decide : logHi 899 ≤ 6801295)
        have hd_log := (Real.log_le_log hd_real_pos (by exact_mod_cast hd_le_899)).trans hD.2
        exact part2_case2b_mid_x hGRH hd hφ32 ha (by norm_num) hx hd_lt hs774 (by norm_num)
          hL600 (by norm_num) hd_log (by norm_num) (by exact_mod_cast h128 : (128 : ℝ) ≤ (d.totient : ℝ)) (by norm_num)
          (by norm_num : _ ≤ (0.72 : ℝ)) (by norm_num : _ ≤ (0.32 : ℝ)) (by norm_num : _ ≤ (0.004 : ℝ))
          (by norm_num : _ ≤ (0.14 : ℝ)) (by norm_num : (1.33 : ℝ) ≤ _) (by norm_num) (by norm_num)
    · have hD := case2b_log_val (n := 462) (by norm_num) (by decide : 6135500 ≤ logLo 462) (by decide : logHi 462 ≤ 6135575)
      have hd_log := (Real.log_le_log hd_real_pos (by exact_mod_cast hd462)).trans hD.2
      exact part2_case2b_mid_x hGRH hd hφ32 ha (by norm_num) hx hd_lt hs774 (by norm_num)
        hL600 (by norm_num) hd_log (by norm_num) (by exact_mod_cast h64 : (64 : ℝ) ≤ (d.totient : ℝ)) (by norm_num)
        (by norm_num : _ ≤ (0.67 : ℝ)) (by norm_num : _ ≤ (0.30 : ℝ)) (by norm_num : _ ≤ (0.007 : ℝ))
        (by norm_num : _ ≤ (0.28 : ℝ)) (by norm_num : (1.68 : ℝ) ≤ _) (by norm_num) (by norm_num)
    · have hD := case2b_log_val (n := 210) (by norm_num) (by decide : 5347100 ≤ logLo 210) (by decide : logHi 210 ≤ 5347120)
      have hd_log := (Real.log_le_log hd_real_pos (by exact_mod_cast hd210)).trans hD.2
      exact part2_case2b_mid_x hGRH hd hφ32 ha (by norm_num) hx hd_lt hs774 (by norm_num)
        hL600 (by norm_num) hd_log (by norm_num) (by exact_mod_cast h32 : (32 : ℝ) ≤ (d.totient : ℝ)) (by norm_num)
        (by norm_num : _ ≤ (0.62 : ℝ)) (by norm_num : _ ≤ (0.28 : ℝ)) (by norm_num : _ ≤ (0.013 : ℝ))
        (by norm_num : _ ≤ (0.56 : ℝ)) (by norm_num : (2.11 : ℝ) ≤ _) (by norm_num) (by norm_num)

lemma part2_region (hGRH : GRHHyp) {x : ℝ} {d a : ℕ} (hd3 : 3 ≤ d) (ha : Nat.Coprime a d)
    (hd_lt : (d : ℝ) < Real.sqrt x) (hreg : (d ≤ 175 ∧ 340000 ≤ x) ∨ (176 ≤ d ∧ 600000 ≤ x)) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  rcases hreg with ⟨hd175, hx340⟩ | ⟨hd176, hx600⟩
  · exact part2_case2a hGRH hd3 hd175 ha hx340 hd_lt
  · exact part2_case2b hGRH hd176 ha hx600 hd_lt

end Part2Region

section Part3Wheel

lemma psiAP_nonneg (x : ℝ) (d a : ℕ) : 0 ≤ psiAP x d a := by
  unfold psiAP
  exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma card_modEq_coprime_le {N W d a : ℕ} (hW : 1 ≤ W) (hd : 1 ≤ d) (hcop : Nat.Coprime W d) :
    ((Finset.Icc 1 N).filter (fun n => Nat.ModEq d n a ∧ Nat.Coprime n W)).card ≤
      (N / (W * d) + 1) * W.totient := by
  let S := (Finset.Icc 1 N).filter (fun n => Nat.ModEq d n a ∧ Nat.Coprime n W)
  let T := Finset.range (N / (W * d) + 1) ×ˢ (Finset.range W).filter (fun u => W.Coprime u)
  have hT_card : T.card = (N / (W * d) + 1) * W.totient := by
    rw [Finset.card_product, Finset.card_range, ← Nat.totient_eq_card_coprime]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun n => (n / (W * d), n % W)) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hW, ?_⟩
    have hg : Nat.gcd W (n % W) = 1 := by
      rw [Nat.gcd_comm W (n % W), ← Nat.gcd_rec W n, Nat.gcd_comm]
      exact hn.2.2
    exact Nat.coprime_iff_gcd_eq_one.mpr hg
  · intro m hm n hn heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm hn
    have hdiv : m / (W * d) = n / (W * d) := (Prod.ext_iff.mp heq).1
    have hmodW : m % W = n % W := (Prod.ext_iff.mp heq).2
    have hmod_d : Nat.ModEq d m n := hm.2.1.trans hn.2.1.symm
    have hmod_W : Nat.ModEq W m n := hmodW
    have hmod_Wd : Nat.ModEq (W * d) m n := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_W, hmod_d⟩
    have hm_eq := Nat.div_add_mod m (W * d)
    have hn_eq := Nat.div_add_mod n (W * d)
    have hmul_div : W * d * (m / (W * d)) = W * d * (n / (W * d)) := congrArg (W * d * ·) hdiv
    change m % (W * d) = n % (W * d) at hmod_Wd
    omega

lemma psiAP_le_wheel_bound {x : ℝ} (hx : 1 ≤ x) {d a W : ℕ} (hW : 1 ≤ W) (hd : 1 ≤ d)
    (hcop : Nat.Coprime W d) :
    psiAP x d a ≤ (((⌊x⌋₊ / (W * d) + 1) * W.totient + W.primeFactors.card : ℕ) : ℝ) * Real.log x := by
  unfold psiAP
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a)
  let S₁ := S.filter (fun n => Nat.Coprime n W)
  let S₂ := S.filter (fun n => ¬ Nat.Coprime n W)
  have hsplit : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n) + ∑ n ∈ S₂, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => Nat.Coprime n W)]
  have hS₁_le : ∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n ≤ ((S₁.card : ℕ) : ℝ) * Real.log x := by
    calc ∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ S₁, Real.log x := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hn
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hn.1.1.1) (Nat.floor_le (by linarith only [hx]) |>.trans' (by exact_mod_cast hn.1.1.2)))
      _ = ((S₁.card : ℕ) : ℝ) * Real.log x := by simp [Finset.sum_const, nsmul_eq_mul]
  have hS₁_card : S₁.card ≤ (⌊x⌋₊ / (W * d) + 1) * W.totient := by
    have hsub : S₁ = (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a ∧ Nat.Coprime n W) := by
      ext n; simp only [S₁, S, Finset.mem_filter]; tauto
    rw [hsub]
    exact card_modEq_coprime_le hW hd hcop
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hS₂_le : ∑ n ∈ S₂, ArithmeticFunction.vonMangoldt n ≤ (W.primeFactors.card : ℝ) * Real.log x := by
    have hsub : S₂ ⊆ (Finset.range (⌊x⌋₊ + 1)).filter (fun k => ¬ Nat.Coprime k W) := by
      intro n hn
      simp only [S₂, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      exact ⟨Nat.lt_succ_of_le hn.1.1.2, hn.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n) hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 := Conjectures.Goldbach.FiniteFixedNonunitMangoldt W ⌊x⌋₊ hW hfl_ge1
    have h3 : (W.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ (W.primeFactors.card : ℝ) * Real.log x :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hfl_ge1) (Nat.floor_le (by linarith only [hx])))
        (Nat.cast_nonneg _)
    exact h1.trans (h2.trans h3)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hS₁_cast : ((S₁.card : ℕ) : ℝ) ≤ (((⌊x⌋₊ / (W * d) + 1) * W.totient : ℕ) : ℝ) := by exact_mod_cast hS₁_card
  have hS₁_mul : ((S₁.card : ℕ) : ℝ) * Real.log x ≤ (((⌊x⌋₊ / (W * d) + 1) * W.totient : ℕ) : ℝ) * Real.log x :=
    mul_le_mul_of_nonneg_right hS₁_cast hlog_nn
  change ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ _
  rw [hsplit, Nat.cast_add, add_mul]
  linarith only [hS₁_le, hS₁_mul, hS₂_le]

def wheelPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

def targetLoS (xl d : ℕ) : ℕ :=
  let Ll := logLo xl
  let Dl := logLo d
  Nat.sqrt xl * ((Ll * Ll) / 25132744 + (Dl * Ll) / 6283186 + (3 * Ll) / 4 + Dl / 2)

def wheelCheckAux (xh d rhs Lh ph W phW kW : ℕ) : List ℕ → Bool
  | [] => decide (((xh / (W * d) + 1) * phW + kW) * Lh * ph ≤ rhs)
  | p :: ps =>
      decide (((xh / (W * d) + 1) * phW + kW) * Lh * ph ≤ rhs) ||
      (if Nat.gcd p d == 1 then
        if xh < W * p * d then
          decide (((xh / (W * p * d) + 1) * (phW * (p - 1)) + (kW + 1)) * Lh * ph ≤ rhs)
        else
          wheelCheckAux xh d rhs Lh ph (W * p) (phW * (p - 1)) (kW + 1) ps
      else
        wheelCheckAux xh d rhs Lh ph W phW kW ps)

def part3IntervalOkCore (xl xh d sxl Ll Lh ph Dl : ℕ) : Bool :=
  let tlo := sxl * ((Ll * Ll) / 25132744 + (Dl * Ll) / 6283186 + (3 * Ll) / 4 + Dl / 2)
  decide (xh * 1000000 ≤ ph * tlo) &&
  wheelCheckAux xh d (xl * 1000000 + ph * tlo) Lh ph 1 1 0 wheelPrimes

def part3IntervalOk (xl xh d : ℕ) : Bool :=
  part3IntervalOkCore xl xh d (Nat.sqrt xl) (logLo xl) (logHi xh) (fastPhi d) (logLo d)

private lemma targetLoS_le_rhsBound {xl d : ℕ} (hxl : 1 ≤ xl) (hd : 1 ≤ d) {x : ℝ} (hx : (xl : ℝ) ≤ x) :
    (targetLoS xl d : ℝ) / 1000000 ≤ rhsBound x d := by
  have hpi_h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hx_ge1 : 1 ≤ x := (by exact_mod_cast hxl : (1 : ℝ) ≤ (xl : ℝ)).trans hx
  obtain ⟨hLl_le, _⟩ := logLo_le_log_le_logHi hxl
  obtain ⟨hDl_le, _⟩ := logLo_le_log_le_logHi hd
  have hLl_x : (logLo xl : ℝ) / 1000000 ≤ Real.log x := hLl_le.trans (Real.log_le_log (by exact_mod_cast hxl) hx)
  have hLl_nn : 0 ≤ (logLo xl : ℝ) / 1000000 := by positivity
  have hDl_nn : 0 ≤ (logLo d : ℝ) / 1000000 := by positivity
  have ht1 : (((logLo xl * logLo xl) / 25132744 : ℕ) : ℝ) / 1000000 ≤ (Real.log x) ^ 2 / (8 * Real.pi) := by
    have hfd := floor_div_cast_le (logLo xl * logLo xl) 25132744 (by norm_num)
    push_cast at hfd
    have h1 : (((logLo xl * logLo xl) / 25132744 : ℕ) : ℝ) / 1000000 ≤ ((logLo xl : ℝ) / 1000000) ^ 2 / 25.132744 := by
      have := div_le_div_of_nonneg_right hfd (by norm_num : (0 : ℝ) ≤ 1000000)
      exact this.trans_eq (by ring)
    have hsq := sq_le_sq' (by linarith only [hLl_nn, hLl_x]) hLl_x
    have h2 : ((logLo xl : ℝ) / 1000000) ^ 2 / 25.132744 ≤ (Real.log x) ^ 2 / (8 * Real.pi) :=
      div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_h])
    exact h1.trans h2
  have ht2 : (((logLo d * logLo xl) / 6283186 : ℕ) : ℝ) / 1000000 ≤ Real.log (d : ℝ) * Real.log x / (2 * Real.pi) := by
    have hfd := floor_div_cast_le (logLo d * logLo xl) 6283186 (by norm_num)
    push_cast at hfd
    have h1 : (((logLo d * logLo xl) / 6283186 : ℕ) : ℝ) / 1000000 ≤ ((logLo d : ℝ) / 1000000) * ((logLo xl : ℝ) / 1000000) / 6.283186 := by
      have := div_le_div_of_nonneg_right hfd (by norm_num : (0 : ℝ) ≤ 1000000)
      exact this.trans_eq (by ring)
    have hm := mul_le_mul hDl_le hLl_x hLl_nn (Real.log_nonneg (by exact_mod_cast hd))
    have h2 : ((logLo d : ℝ) / 1000000) * ((logLo xl : ℝ) / 1000000) / 6.283186 ≤ Real.log (d : ℝ) * Real.log x / (2 * Real.pi) :=
      div_le_div₀ (mul_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (Real.log_nonneg hx_ge1)) hm (by positivity) (by linarith only [hpi_h])
    exact h1.trans h2
  have ht3 : (((3 * logLo xl) / 4 : ℕ) : ℝ) / 1000000 ≤ (3 / 4 : ℝ) * Real.log x := by
    have hfd := floor_div_cast_le (3 * logLo xl) 4 (by norm_num)
    push_cast at hfd
    nlinarith only [hfd, hLl_x]
  have ht4 : ((logLo d / 2 : ℕ) : ℝ) / 1000000 ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) := by
    have hfd := floor_div_cast_le (logLo d) 2 (by norm_num)
    push_cast at hfd
    nlinarith only [hfd, hDl_le]
  have hsum : (((logLo xl * logLo xl) / 25132744 + (logLo d * logLo xl) / 6283186 + (3 * logLo xl) / 4 + logLo d / 2 : ℕ) : ℝ) / 1000000 ≤
      (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ) := by
    push_cast
    linarith only [ht1, ht2, ht3, ht4]
  have hsq : (Nat.sqrt xl : ℝ) ≤ Real.sqrt x := (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hx)
  dsimp only [targetLoS, rhsBound]
  push_cast at hsum ⊢
  rw [mul_div_assoc]
  exact mul_le_mul hsq hsum (by positivity) (Real.sqrt_nonneg x)

private lemma wheelCheckAux_spec :
    ∀ (ps : List ℕ) (maxP xh d rhs Lh ph W phW kW : ℕ),
      ps.Pairwise (· < ·) →
      (∀ p ∈ ps, Nat.Prime p ∧ maxP < p) →
      1 ≤ W → Nat.Coprime W d → W.totient = phW → W.primeFactors.card ≤ kW →
      (∀ q ∈ W.primeFactors, q ≤ maxP) →
      wheelCheckAux xh d rhs Lh ph W phW kW ps = true →
      ∃ W' : ℕ, 1 ≤ W' ∧ Nat.Coprime W' d ∧
        ((xh / (W' * d) + 1) * W'.totient + W'.primeFactors.card) * Lh * ph ≤ rhs
  | [], maxP, xh, d, rhs, Lh, ph, W, phW, kW, _, _, hW, hWd, hphW, hkW, _, hok => by
      simp only [wheelCheckAux, decide_eq_true_eq] at hok
      refine ⟨W, hW, hWd, ?_⟩
      calc ((xh / (W * d) + 1) * W.totient + W.primeFactors.card) * Lh * ph
          ≤ ((xh / (W * d) + 1) * phW + kW) * Lh * ph := by
            rw [hphW]; gcongr
        _ ≤ rhs := hok
  | p :: ps, maxP, xh, d, rhs, Lh, ph, W, phW, kW, hpair, hps, hW, hWd, hphW, hkW, hmax, hok => by
      simp only [wheelCheckAux, Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with hnow | hrec
      · refine ⟨W, hW, hWd, ?_⟩
        calc ((xh / (W * d) + 1) * W.totient + W.primeFactors.card) * Lh * ph
            ≤ ((xh / (W * d) + 1) * phW + kW) * Lh * ph := by rw [hphW]; gcongr
          _ ≤ rhs := hnow
      · have hp_mem := hps p (by simp)
        have hp_prime : Nat.Prime p := hp_mem.1
        have hp_gt : maxP < p := hp_mem.2
        have hpair_tail : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
        have hps_tail : ∀ q ∈ ps, Nat.Prime q ∧ p < q := fun q hq =>
          ⟨(hps q (by simp [hq])).1, (List.pairwise_cons.mp hpair).1 q hq⟩
        have hps_tail_max : ∀ q ∈ ps, Nat.Prime q ∧ maxP < q := fun q hq => hps q (by simp [hq])
        split_ifs at hrec with hgcd hlt
        · rw [beq_iff_eq] at hgcd
          have hpd : Nat.Coprime p d := hgcd
          have hp_not_dvd : ¬ p ∣ W := by
            intro hdvd
            have hmem : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
            have := hmax p hmem
            omega
          have hWp : Nat.Coprime W p := (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd).symm
          have hWp_ge : 1 ≤ W * p := Nat.mul_pos hW hp_prime.pos
          have hWpd : Nat.Coprime (W * p) d := hWd.mul_left hpd
          have hWp_tot : (W * p).totient = phW * (p - 1) := by
            rw [Nat.totient_mul hWp, hphW, Nat.totient_prime hp_prime]
          have hWp_pf : (W * p).primeFactors.card ≤ kW + 1 := by
            have heq : (W * p).primeFactors = W.primeFactors ∪ {p} := by
              rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, Nat.Prime.primeFactors hp_prime]
            rw [heq]
            exact (Finset.card_union_le _ _).trans (by simp [hkW])
          · rw [decide_eq_true_eq] at hrec
            refine ⟨W * p, hWp_ge, hWpd, ?_⟩
            calc ((xh / (W * p * d) + 1) * (W * p).totient + (W * p).primeFactors.card) * Lh * ph
                ≤ ((xh / (W * p * d) + 1) * (phW * (p - 1)) + (kW + 1)) * Lh * ph := by
                  rw [hWp_tot]; gcongr
              _ ≤ rhs := hrec
        · rw [beq_iff_eq] at hgcd
          have hpd : Nat.Coprime p d := hgcd
          have hp_not_dvd : ¬ p ∣ W := by
            intro hdvd
            have hmem : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
            have := hmax p hmem
            omega
          have hWp : Nat.Coprime W p := (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd).symm
          have hWp_ge : 1 ≤ W * p := Nat.mul_pos hW hp_prime.pos
          have hWpd : Nat.Coprime (W * p) d := hWd.mul_left hpd
          have hWp_tot : (W * p).totient = phW * (p - 1) := by
            rw [Nat.totient_mul hWp, hphW, Nat.totient_prime hp_prime]
          have hWp_pf : (W * p).primeFactors.card ≤ kW + 1 := by
            have heq : (W * p).primeFactors = W.primeFactors ∪ {p} := by
              rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, Nat.Prime.primeFactors hp_prime]
            rw [heq]
            exact (Finset.card_union_le _ _).trans (by simp [hkW])
          have hmax_wp : ∀ q ∈ (W * p).primeFactors, q ≤ p := by
            intro q hq
            rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, Nat.Prime.primeFactors hp_prime] at hq
            rcases Finset.mem_union.mp hq with h1 | h2
            · exact (hmax q h1).trans hp_gt.le
            · simp only [Finset.mem_singleton] at h2; omega
          exact wheelCheckAux_spec ps p xh d rhs Lh ph (W * p) (phW * (p - 1)) (kW + 1)
            hpair_tail hps_tail hWp_ge hWpd hWp_tot hWp_pf hmax_wp hrec
        · exact wheelCheckAux_spec ps maxP xh d rhs Lh ph W phW kW
            hpair_tail hps_tail_max hW hWd hphW hkW hmax hrec

lemma part3IntervalOk_spec {xl xh d a : ℕ} (hxl : 1 ≤ xl) (hd3 : 3 ≤ d) (hd2400 : d < 2400)
    (ha : Nat.Coprime a d) (hok : part3IntervalOk xl xh d = true)
    {x : ℝ} (hlo : (xl : ℝ) ≤ x) (hhi : x ≤ (xh : ℝ)) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  simp only [part3IntervalOk, part3IntervalOkCore, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hphi : fastPhi d = d.totient := fastPhi_eq_totient (by omega) hd2400
  rw [hphi] at hok
  have hpair : wheelPrimes.Pairwise (· < ·) := by decide
  have hprimes : ∀ p ∈ wheelPrimes, Nat.Prime p ∧ 1 < p := by decide
  obtain ⟨W, hW, hWd, hW_le⟩ := wheelCheckAux_spec wheelPrimes 1 xh d
    (xl * 1000000 + d.totient * targetLoS xl d) (logHi xh) d.totient 1 1 0
    hpair hprimes (le_refl 1) (Nat.coprime_one_left d) Nat.totient_one (by simp) (by simp) hok.2
  have hph_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htlo_le := targetLoS_le_rhsBound hxl (by omega : 1 ≤ d) hlo
  have hxh_ge1 : 1 ≤ xh := by
    have : (xl : ℝ) ≤ (xh : ℝ) := hlo.trans hhi
    exact_mod_cast (by linarith only [this, show (1 : ℝ) ≤ (xl : ℝ) from by exact_mod_cast hxl] : (1 : ℝ) ≤ (xh : ℝ))
  have hlo_err : x / (d.totient : ℝ) - psiAP x d a ≤ rhsBound x d := by
    have h1 : (xh : ℝ) / (d.totient : ℝ) ≤ (targetLoS xl d : ℝ) / 1000000 := by
      rw [div_le_div_iff₀ hph_pos (by norm_num)]
      have hok1 : xh * 1000000 ≤ d.totient * targetLoS xl d := by
        dsimp only [targetLoS]; exact hok.1
      rw [mul_comm (targetLoS xl d : ℝ)]
      exact_mod_cast hok1
    have h2 : x / (d.totient : ℝ) ≤ (xh : ℝ) / (d.totient : ℝ) :=
      div_le_div_of_nonneg_right hhi hph_pos.le
    linarith only [psiAP_nonneg x d a, h2, h1, htlo_le]
  have hhi_err : psiAP x d a - x / (d.totient : ℝ) ≤ rhsBound x d := by
    have hx1 : 1 ≤ x := (by exact_mod_cast hxl : (1 : ℝ) ≤ (xl : ℝ)).trans hlo
    have hwheel := psiAP_le_wheel_bound hx1 hW (by omega : 1 ≤ d) hWd (a := a)
    have hfl_le : ⌊x⌋₊ ≤ xh := Nat.floor_le_of_le hhi
    have hdiv_le : ⌊x⌋₊ / (W * d) ≤ xh / (W * d) := Nat.div_le_div_right hfl_le
    obtain ⟨_, hLh_ge⟩ := logLo_le_log_le_logHi hxh_ge1
    have hlogx_le : Real.log x ≤ (logHi xh : ℝ) / 1000000 :=
      (Real.log_le_log (by linarith only [hx1]) hhi).trans hLh_ge
    have hpsi_le : psiAP x d a ≤ (((xh / (W * d) + 1) * W.totient + W.primeFactors.card : ℕ) : ℝ) * ((logHi xh : ℝ) / 1000000) := by
      have hcnt : (((⌊x⌋₊ / (W * d) + 1) * W.totient + W.primeFactors.card : ℕ) : ℝ) ≤
          (((xh / (W * d) + 1) * W.totient + W.primeFactors.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hdiv_le)) _
      have hm := mul_le_mul hcnt hlogx_le (Real.log_nonneg hx1) (by positivity)
      exact hwheel.trans hm
    have hcast_W : ((((xh / (W * d) + 1) * W.totient + W.primeFactors.card : ℕ) : ℝ) * ((logHi xh : ℝ) / 1000000)) ≤
        (xl : ℝ) / (d.totient : ℝ) + (targetLoS xl d : ℝ) / 1000000 := by
      have hW_real : (((((xh / (W * d) + 1) * W.totient + W.primeFactors.card) * logHi xh * d.totient : ℕ) : ℝ)) ≤
          (((xl * 1000000 + d.totient * targetLoS xl d : ℕ) : ℝ)) := by exact_mod_cast hW_le
      have hdiv := div_le_div_of_nonneg_right hW_real (by positivity : (0 : ℝ) ≤ 1000000 * (d.totient : ℝ))
      push_cast at hdiv ⊢
      have hL : ((((↑(xh / (W * d)) + 1) * ↑W.totient + ↑W.primeFactors.card : ℝ) * (↑(logHi xh) / 1000000))) =
          ((↑(xh / (W * d)) + 1) * ↑W.totient + ↑W.primeFactors.card) * ↑(logHi xh) * ↑d.totient / (1000000 * ↑d.totient) := by
        field_simp [hph_pos.ne']
      have hR : (xl : ℝ) / (d.totient : ℝ) + (targetLoS xl d : ℝ) / 1000000 =
          (↑xl * 1000000 + ↑d.totient * ↑(targetLoS xl d)) / (1000000 * ↑d.totient) := by
        field_simp [hph_pos.ne']
      rw [hL, hR]
      exact hdiv.trans_eq (by ring)
    have hxl_div : (xl : ℝ) / (d.totient : ℝ) ≤ x / (d.totient : ℝ) :=
      div_le_div_of_nonneg_right hlo hph_pos.le
    linarith only [hpsi_le, hcast_W, hxl_div, htlo_le]
  rw [abs_sub_le_iff]
  exact ⟨hhi_err, hlo_err⟩

def part3Grid : List ℕ :=
  [14400, 17569, 21435, 26151, 31905, 38925, 47489, 57937, 70684, 86235,
   105207, 128353, 156591, 191042, 233072, 252000, 272000, 292000, 302000,
   312000, 322000, 331000, 336000, 340000, 375000, 414801, 458000, 506058,
   540000, 570000, 585000, 600000]

def part3PairOk (xl xh : ℕ) : Bool :=
  let dlo := if xh ≤ 340000 then 121 else 176
  let sxl := Nat.sqrt xl
  let Ll := logLo xl
  let Lh := logHi xh
  allRange 11 dlo (775 - dlo) (fun d =>
    if xh ≤ d * d then true else part3IntervalOkCore xl xh d sxl Ll Lh (fastPhi d) (logLo d))

def part3GridCheck : List ℕ → Bool
  | xl :: xh :: rest =>
      decide (14400 ≤ xl ∧ xl ≤ xh ∧ (xh ≤ 340000 ∨ 340000 ≤ xl)) &&
        part3PairOk xl xh && part3GridCheck (xh :: rest)
  | _ => true

lemma part3_grid_ok : part3GridCheck part3Grid = true := by decide +kernel

private lemma part3GridCheck_spec :
    ∀ (xs : List ℕ) (x0 : ℕ),
      part3GridCheck (x0 :: xs) = true →
      ∀ {x : ℝ} {d a : ℕ}, (x0 : ℝ) ≤ x → x < ((x0 :: xs).getLast (by simp) : ℝ) →
        d ≤ 774 → (d : ℝ) < Real.sqrt x → Nat.Coprime a d →
        (x < 340000 → 121 ≤ d) → (340000 ≤ x → 176 ≤ d) →
        |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d
  | [], x0, _, x, _, _, hx_lo, hx_hi, _, _, _, _, _ => by
      simp only [List.getLast_singleton] at hx_hi
      linarith only [hx_lo, hx_hi]
  | x1 :: rest, x0, hchk, x, d, a, hx_lo, hx_hi, hd774, hd_lt, ha, hlt340, hge340 => by
      simp only [part3GridCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hx1 : x < (x1 : ℝ)
      · obtain ⟨h144, _, hsplit⟩ := hchk.1.1
        have h_pair := hchk.1.2
        dsimp only [part3PairOk] at h_pair
        set dlo := if x1 ≤ 340000 then 121 else 176
        have hd_ge_dlo : dlo ≤ d := by
          dsimp only [dlo]
          split_ifs with h340
          · exact hlt340 (hx1.trans_le (by exact_mod_cast h340))
          · rcases hsplit with hle | hge
            · contradiction
            · exact hge340 ((by exact_mod_cast hge : (340000 : ℝ) ≤ (x0 : ℝ)).trans hx_lo)
        have hspec := allRange_spec 11 dlo (775 - dlo) _ h_pair d hd_ge_dlo (by dsimp [dlo] at hd_ge_dlo ⊢; split_ifs <;> omega)
        have hdd_lt : d * d < x1 := by
          have hx0_nn : 0 ≤ x := (by exact_mod_cast (by omega : 0 ≤ x0) : (0 : ℝ) ≤ (x0 : ℝ)).trans hx_lo
          have hsq : ((d * d : ℕ) : ℝ) < x := by
            have := pow_lt_pow_left₀ hd_lt (Nat.cast_nonneg d) (by decide : 2 ≠ 0)
            rw [Real.sq_sqrt hx0_nn] at this
            push_cast; linarith only [this]
          exact_mod_cast hsq.trans hx1
        rw [if_neg (by omega : ¬ x1 ≤ d * d)] at hspec
        have hd3 : 3 ≤ d := by dsimp [dlo] at hd_ge_dlo; split_ifs at hd_ge_dlo <;> omega
        exact part3IntervalOk_spec (by omega : 1 ≤ x0) hd3 (by omega : d < 2400) ha hspec hx_lo hx1.le
      · push_neg at hx1
        have hget : ((x0 :: x1 :: rest).getLast (by simp)) = ((x1 :: rest).getLast (by simp)) := by
          simp
        rw [hget] at hx_hi
        exact part3GridCheck_spec rest x1 hchk.2 hx1 hx_hi hd774 hd_lt ha hlt340 hge340

lemma part3_region {x : ℝ} {d a : ℕ} (ha : Nat.Coprime a d) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hreg : (121 ≤ d ∧ d ≤ 175 ∧ x < 340000) ∨ (176 ≤ d ∧ x < 600000)) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  have hx600 : x < 600000 := by
    rcases hreg with ⟨_, _, hx⟩ | ⟨_, hx⟩ <;> linarith only [hx]
  have hd774 : d ≤ 774 := by
    have hd_sq_lt : (d : ℝ) < 775 := by
      have hx_nn : 0 ≤ x := by
        by_contra hneg; push_neg at hneg
        have : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        have : (d : ℝ) < 0 := by linarith only [hd_lt, this]
        exact (Nat.cast_nonneg d).not_gt this
      have h1 := Real.sqrt_lt_sqrt hx_nn (by linarith only [hx600] : x < (775 : ℝ) ^ 2)
      rw [Real.sqrt_sq (by norm_num)] at h1
      exact hd_lt.trans h1
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hd_sq_lt)
  have hx14400 : (14400 : ℝ) ≤ x := by
    have hd121 : 121 ≤ d := by rcases hreg with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
    have hx_nn : 0 ≤ x := by
      by_contra hneg; push_neg at hneg
      have : Real.sqrt x = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      have : (d : ℝ) < 0 := by linarith only [hd_lt, this]
      exact (Nat.cast_nonneg d).not_gt this
    have h1 : (121 : ℝ) < Real.sqrt x := (by exact_mod_cast hd121 : (121 : ℝ) ≤ (d : ℝ)).trans_lt hd_lt
    have h2 : (121 : ℝ) ^ 2 < x := by
      have := pow_lt_pow_left₀ h1 (by norm_num) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt hx_nn] at this; exact this
    linarith only [h2]
  have hlt340 : x < 340000 → 121 ≤ d := fun _ => by
    rcases hreg with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
  have hge340 : 340000 ≤ x → 176 ≤ d := fun hx340 => by
    rcases hreg with ⟨_, _, hx_lt⟩ | ⟨h1, _⟩
    · linarith only [hx340, hx_lt]
    · exact h1
  have hok_eq : part3GridCheck (14400 :: part3Grid.tail) = true := by
    rw [← show part3Grid = 14400 :: part3Grid.tail from rfl]
    exact part3_grid_ok
  have hget : x < ((14400 :: part3Grid.tail).getLast (by simp) : ℝ) := by
    have hlast : (14400 :: part3Grid.tail).getLast (by simp) = 600000 := by norm_num [part3Grid]
    rw [hlast]; exact_mod_cast hx600
  exact part3GridCheck_spec part3Grid.tail 14400 hok_eq hx14400 hget hd774 hd_lt ha hlt340 hge340

end Part3Wheel

section Part4SmallModulus

open Real ArithmeticFunction Finset

def allRangeK : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => true
  | _ + 1, _, 0, _ => true
  | _ + 1, lo, 1, p => p lo
  | f + 1, lo, len + 2, p =>
      let half := (len + 2) / 2
      allRangeK f lo half p && allRangeK f (lo + half) (len + 2 - half) p

def doubleMaskLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, m => m
  | f + 1, shift, lim, mask, m =>
      if lim ≤ shift then m
      else doubleMaskLoop f (shift * 2) lim mask (m ||| ((m <<< shift) &&& mask))

def markOddComposite (S width mask start p : Nat) : Nat :=
  let full := doubleMaskLoop 19 p (width - start) mask (1 <<< start)
  S &&& (mask ^^^ full)

def smallOddPrimes587 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587]

def firstOddMultBit (L p : Nat) : Nat :=
  let m0 := (2 * L + 1 + p - 1) / p
  let q := if Nat.mod m0 2 == 0 then m0 + 1 else m0
  let q := if q < p then p else q
  (q * p - (2 * L + 1)) / 2

def sieveOddBlock (L W : Nat) (ps : List Nat) : Nat :=
  let mask := (1 <<< W) - 1
  let init := if L == 0 then mask ^^^ 1 else mask
  ps.foldl (fun S p =>
    if 2 * L + 2 * W ≤ p * p then S
    else
      let start := firstOddMultBit L p
      if W ≤ start then S
      else markOddComposite S W mask start p
  ) init

def m1_4096 : Nat := (((1 <<< 4096) - 1) / 3)
def m2_4096 : Nat := (((1 <<< 4096) - 1) / 5)
def m4_4096 : Nat := (((1 <<< 4096) - 1) / 17)
def m8_4096 : Nat := (((1 <<< 4096) - 1) / 257)
def mones16_4096 : Nat := (((1 <<< 4096) - 1) / 65535)

def pop4096 (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& m1_4096)
  let x := (x &&& m2_4096) + ((x >>> 2) &&& m2_4096)
  let x := (x + (x >>> 4)) &&& m4_4096
  let x := (x + (x >>> 8)) &&& m8_4096
  ((x * mones16_4096) >>> (16 * 255)) &&& 0xffff

def apOddMask (w step startBit : Nat) : Nat :=
  if w ≤ startBit then 0
  else
    let mask := (1 <<< w) - 1
    doubleMaskLoop 13 step (w - startBit) mask (1 <<< startBit)

def rawPPList : List (Nat × Nat) := [(4, 2), (8, 2), (9, 3), (16, 2), (25, 5), (27, 3), (32, 2), (49, 7), (64, 2), (81, 3), (121, 11), (125, 5), (128, 2), (169, 13), (243, 3), (256, 2), (289, 17), (343, 7), (361, 19), (512, 2), (529, 23), (625, 5), (729, 3), (841, 29), (961, 31), (1024, 2), (1331, 11), (1369, 37), (1681, 41), (1849, 43), (2048, 2), (2187, 3), (2197, 13), (2209, 47), (2401, 7), (2809, 53), (3125, 5), (3481, 59), (3721, 61), (4096, 2), (4489, 67), (4913, 17), (5041, 71), (5329, 73), (6241, 79), (6561, 3), (6859, 19), (6889, 83), (7921, 89), (8192, 2), (9409, 97), (10201, 101), (10609, 103), (11449, 107), (11881, 109), (12167, 23), (12769, 113), (14641, 11), (15625, 5), (16129, 127), (16384, 2), (16807, 7), (17161, 131), (18769, 137), (19321, 139), (19683, 3), (22201, 149), (22801, 151), (24389, 29), (24649, 157), (26569, 163), (27889, 167), (28561, 13), (29791, 31), (29929, 173), (32041, 179), (32761, 181), (32768, 2), (36481, 191), (37249, 193), (38809, 197), (39601, 199), (44521, 211), (49729, 223), (50653, 37), (51529, 227), (52441, 229), (54289, 233), (57121, 239), (58081, 241), (59049, 3), (63001, 251), (65536, 2), (66049, 257), (68921, 41), (69169, 263), (72361, 269), (73441, 271), (76729, 277), (78125, 5), (78961, 281), (79507, 43), (80089, 283), (83521, 17), (85849, 293), (94249, 307), (96721, 311), (97969, 313), (100489, 317), (103823, 47), (109561, 331), (113569, 337), (117649, 7), (120409, 347), (121801, 349), (124609, 353), (128881, 359), (130321, 19), (131072, 2), (134689, 367), (139129, 373), (143641, 379), (146689, 383), (148877, 53), (151321, 389), (157609, 397), (160801, 401), (161051, 11), (167281, 409), (175561, 419), (177147, 3), (177241, 421), (185761, 431), (187489, 433), (192721, 439), (196249, 443), (201601, 449), (205379, 59), (208849, 457), (212521, 461), (214369, 463), (218089, 467), (226981, 61), (229441, 479), (237169, 487), (241081, 491), (249001, 499), (253009, 503), (259081, 509), (262144, 2), (271441, 521), (273529, 523), (279841, 23), (292681, 541), (299209, 547), (300763, 67), (310249, 557), (316969, 563), (323761, 569), (326041, 571), (332929, 577)]

def mkPPList : List (Nat × Nat) := rawPPList.map (fun (pk, p) => (pk, logHi p))

structure SliceInfo where
  loB : Nat
  wB : Nat
  bits : Nat
  xl : Nat
  xh : Nat
  lLo : Nat
  lHi : Nat
  sxl : Nat
  llSq : Nat
  ll : Nat

def buildSliceInfo (S : Nat) : List (Nat × Nat) → List SliceInfo
  | [] => []
  | (loB, wB) :: rest =>
      let xl := 2 * loB
      let xh := 2 * (loB + wB)
      let bits := (S >>> loB) &&& ((1 <<< wB) - 1)
      let lLo := logLo (max 3 xl)
      let lHi := logHi (xh - 1)
      let sxl := Nat.sqrt xl
      let ll := logLo xl
      let llSq := (ll * ll) / 25132744 + (3 * ll) / 4
      ⟨loB, wB, bits, xl, xh, lLo, lHi, sxl, llSq, ll⟩ :: buildSliceInfo S rest

def prefixSpec : List (Nat × Nat) := [(0, 16), (16, 16), (32, 18)]

def checkedSpec : List (Nat × Nat) :=
  [(50, 14)] ++
  ((List.range 12).map (fun i => (64 + 16 * i, 16))) ++
  ((List.range 14).map (fun i => (256 + 128 * i, 128))) ++
  ((List.range 24).map (fun i => (2048 + 256 * i, 256))) ++
  ((List.range 24).map (fun i => (8192 + 1024 * i, 1024))) ++
  ((List.range 68).map (fun i => (32768 + 2048 * i, 2048)))

def startBitFor (d a loB : Nat) : Nat :=
  let n0 := Nat.mod (2 * loB + 1) d
  let tgt := Nat.mod a d
  let diff := Nat.mod (tgt + d - n0) d
  if Nat.mod diff 2 == 0 then diff / 2 else (diff + d) / 2

def sumPrefix (d a step : Nat) : List SliceInfo → Nat → Nat → Nat × Nat
  | [], curLo, curHi => (curLo, curHi)
  | sl :: rest, curLo, curHi =>
      let c := pop4096 (sl.bits &&& apOddMask sl.wB step (startBitFor d a sl.loB))
      sumPrefix d a step rest (curLo + c * sl.lLo) (curHi + c * sl.lHi)

def takePP (xh : Nat) : List (Nat × Nat) → Nat → Nat × List (Nat × Nat)
  | [], acc => (acc, [])
  | (pk, lp) :: rest, acc =>
      if pk < xh then takePP xh rest (acc + lp) else (acc, (pk, lp) :: rest)

def buildBoundsD (d ph Dl : Nat) : List SliceInfo → List (SliceInfo × Nat × Nat × Bool)
  | [] => []
  | sl :: rest =>
      let act := !(sl.xh ≤ d * d || 340000 ≤ sl.xl)
      let (b1, b2) :=
        if act then
          let rhs := ph * (sl.sxl * (sl.llSq + (Dl * sl.ll) / 6283186 + Dl / 2))
          (rhs, rhs + sl.xl * 1000000)
        else (0, 0)
      (sl, b1, b2, act) :: buildBoundsD d ph Dl rest

def checkSlicesD (d ph a step curLo curHi ppHi : Nat) :
    List (SliceInfo × Nat × Nat × Bool) → List (Nat × Nat) → Bool
  | [], _ => true
  | (sl, rhs, rhsXl, act) :: rest, pp =>
      let c := pop4096 (sl.bits &&& apOddMask sl.wB step (startBitFor d a sl.loB))
      let curHi' := curHi + c * sl.lHi
      let (ppHi', pp') := takePP sl.xh pp ppHi
      let ok := !act || ((sl.xh * 1000000 ≤ rhs + ph * curLo) && (ph * (curHi' + ppHi') ≤ rhsXl))
      if !ok then false
      else checkSlicesD d ph a step (curLo + c * sl.lLo) curHi' ppHi' rest pp'

def checkOneD (prefs chks : List SliceInfo) (pps : List (Nat × Nat)) (d : Nat) : Bool :=
  let ph := fastPhi d
  let Dl := logLo d
  let bnds := buildBoundsD d ph Dl chks
  let step := if Nat.mod d 2 == 0 then d / 2 else d
  allRangeK 8 0 d (fun a =>
    if Nat.gcd a d != 1 then true
    else
      let init2Lo := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693147 else 0
      let init2Hi := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693148 else 0
      let (curLo, curHi) := sumPrefix d a step prefs init2Lo init2Hi
      let ppA := pps.filter (fun (pk, _) => Nat.mod pk d == a)
      let (ppHi0, ppRest) := takePP 100 ppA 0
      checkSlicesD d ph a step curLo curHi ppHi0 bnds ppRest)

def part4PassP3Ds : List Nat := [53, 59, 61, 65, 67, 69, 71, 73, 77, 79, 81, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119]
def part4P3Grid : List Nat := [100, 120, 140, 160, 180, 201, 225, 252, 282, 315, 352, 394, 441, 493, 552, 618, 692, 775, 868, 972, 1088, 1218, 1364, 1527, 1710, 1915, 2144, 2401, 2689, 3011, 3372, 3776, 4229, 4736, 5304, 5940, 6652, 7450, 8344, 9345, 10466, 11721, 13127, 14702, 16466, 18441, 20653, 23131, 25906, 29014, 32495, 36394, 40761, 45652, 51130, 57265, 64136, 71832, 80451, 90105, 100917, 113027, 126590, 141780, 158793, 177848, 199189, 223091, 249861, 279844, 313425, 340000]

def part4P3Go (d : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | xl :: xh :: rest =>
      (if xh ≤ d * d then true else part3IntervalOk xl xh d) && part4P3Go d (xh :: rest)

def part4P3CheckD (d : Nat) : Bool :=
  part4P3Go d part4P3Grid

lemma part4_p3_ok : part4PassP3Ds.all part4P3CheckD = true := by decide +kernel

-- Proof lemmas:
lemma mem_smallOddPrimes587_iff :
    ∀ q < 588, q ∈ smallOddPrimes587 ↔ Nat.Prime q ∧ q % 2 = 1 := by decide +kernel

lemma mem_smallOddPrimes587_props {p : Nat} (hp : p ∈ smallOddPrimes587) :
    Nat.Prime p ∧ p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 587 := by
  have h1 : ∀ p ∈ smallOddPrimes587, Nat.Prime p ∧ p % 2 = 1 ∧ 3 ≤ p ∧ p ≤ 587 := by decide +kernel
  exact h1 p hp

lemma doubleMaskLoop_testBit (fuel : Nat) {step start width : Nat}
    (_hstep : 1 ≤ step) (hstart : start < width) :
    ∀ (shift m : Nat),
      step ∣ shift →
      width - start ≤ shift * 2 ^ fuel →
      (∀ j, m.testBit j = decide (start ≤ j ∧ j < start + shift ∧ j < width ∧ (j - start) % step = 0)) →
      ∀ j, (doubleMaskLoop fuel shift (width - start) ((1 <<< width) - 1) m).testBit j =
        decide (start ≤ j ∧ j < width ∧ (j - start) % step = 0) := by
  induction fuel with
  | zero =>
      intro shift m _ hlim hm j
      rw [doubleMaskLoop]
      rw [hm j]
      simp only [pow_zero, mul_one] at hlim
      by_cases hj : j < width
      · have : j < start + shift := by omega
        simp [this, hj]
      · simp [hj]
  | succ f ih =>
      intro shift m hdiv hlim hm j
      rw [doubleMaskLoop]
      split_ifs with hle
      · rw [hm j]
        by_cases hj : j < width
        · have : j < start + shift := by omega
          simp [this, hj]
        · simp [hj]
      · have hgt : shift < width - start := by omega
        have hlim' : width - start ≤ (shift * 2) * 2 ^ f := by
          rw [pow_succ'] at hlim; linarith only [hlim]
        have hdiv' : step ∣ shift * 2 := dvd_mul_of_dvd_left hdiv 2
        refine ih (shift * 2) (m ||| ((m <<< shift) &&& ((1 <<< width) - 1))) hdiv' hlim' (fun i => ?_) j
        rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow_sub_one, hm i]
        by_cases hiw : i < width
        · by_cases his : start ≤ i
          · by_cases hlt1 : i < start + shift
            · have hm1 : decide (start ≤ i ∧ i < start + shift ∧ i < width ∧ (i - start) % step = 0) =
                  decide ((i - start) % step = 0) := by simp [his, hlt1, hiw]
              have hm2 : (decide (i ≥ shift) && m.testBit (i - shift) && decide (i < width)) = false := by
                by_cases hsh : shift ≤ i
                · rw [hm (i - shift)]
                  have : ¬(start ≤ i - shift) := by omega
                  simp [hsh, this]
                · simp [hsh]
              rw [hm1, hm2, Bool.or_false]
              have hlt2 : i < start + shift * 2 := by omega
              simp [his, hiw, hlt2]
            · have hsh : shift ≤ i := by omega
              have hm1 : decide (start ≤ i ∧ i < start + shift ∧ i < width ∧ (i - start) % step = 0) = false := by
                simp [hlt1]
              rw [hm1, Bool.false_or, hm (i - shift)]
              have his' : start ≤ i - shift := by omega
              have hiw' : i - shift < width := by omega
              have hlt1' : i - shift < start + shift ↔ i < start + shift * 2 := by omega
              have hmod : (i - shift - start) % step = (i - start) % step := by
                rcases hdiv with ⟨t, rfl⟩
                have heq : i - start = (i - (step * t) - start) + step * t := by omega
                conv_rhs => rw [heq]
                rw [Nat.add_mul_mod_self_left]
              simp [hsh, hiw, his, his', hiw', hlt1', hmod]
          · have hm1 : decide (start ≤ i ∧ i < start + shift ∧ i < width ∧ (i - start) % step = 0) = false := by
              simp [his]
            have hm2 : (decide (i ≥ shift) && m.testBit (i - shift) && decide (i < width)) = false := by
              by_cases hsh : shift ≤ i
              · rw [hm (i - shift)]
                have : ¬(start ≤ i - shift) := by omega
                simp [hsh, this]
              · simp [hsh]
            rw [hm1, hm2]
            simp [his]
        · simp [hiw]

lemma markOddComposite_testBit {S width start p : Nat}
    (hS : ∀ j, width ≤ j → S.testBit j = false)
    (hstart : start < width) (hp : 1 ≤ p) (hlim : width - start ≤ p * 2 ^ 19) :
    (∀ j, width ≤ j → (markOddComposite S width ((1 <<< width) - 1) start p).testBit j = false) ∧
    (∀ j < width, (markOddComposite S width ((1 <<< width) - 1) start p).testBit j =
      (S.testBit j && !(decide (start ≤ j ∧ (j - start) % p = 0)))) := by
  have hfull := doubleMaskLoop_testBit 19 hp hstart p (1 <<< start) dvd_rfl hlim (fun i => by
    rw [Nat.testBit_shiftLeft]
    by_cases his : start ≤ i
    · by_cases heq : i = start
      · subst heq; simp [hstart, show 0 < p from by omega]
      · have hne : (1 : Nat).testBit (i - start) = false := by
          have : 1 ≤ i - start := by omega
          rcases Nat.exists_eq_add_of_le' this with ⟨t, ht⟩
          rw [ht, Nat.testBit_succ]; simp
        simp only [his, hne, decide_true, Bool.true_and, Bool.and_false]
        symm; rw [decide_eq_false_iff_not]
        rintro ⟨_, hlt, _, hmod⟩
        have := Nat.le_of_dvd (by omega : 0 < i - start) (Nat.dvd_of_mod_eq_zero hmod)
        omega
    · simp [his])
  rw [Nat.shiftLeft_eq 1 width, one_mul] at hfull
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · unfold markOddComposite
    rw [Nat.testBit_and, hS j hj, Bool.false_and]
  · unfold markOddComposite
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, hfull j]
    simp [hj]

lemma sieveOddBlock_testBit :
    ∀ k < 172032, (sieveOddBlock 0 172032 smallOddPrimes587).testBit k = true ↔ Nat.Prime (2 * k + 1) := by
  let W := 172032
  have hfold : ∀ (ps : List Nat), (∀ p ∈ ps, p ∈ smallOddPrimes587) →
      ∀ (S : Nat), (∀ j, W ≤ j → S.testBit j = false) →
        (∀ k < W, S.testBit k = true → 1 ≤ k) →
        (∀ j, W ≤ j → (ps.foldl (fun S p =>
          if 2 * 0 + 2 * W ≤ p * p then S
          else let start := firstOddMultBit 0 p; if W ≤ start then S else markOddComposite S W ((1 <<< W) - 1) start p) S).testBit j = false) ∧
        (∀ k < W, (ps.foldl (fun S p =>
          if 2 * 0 + 2 * W ≤ p * p then S
          else let start := firstOddMultBit 0 p; if W ≤ start then S else markOddComposite S W ((1 <<< W) - 1) start p) S).testBit k = true ↔
          S.testBit k = true ∧ ∀ p ∈ ps, ¬(p * p ≤ 2 * k + 1 ∧ p ∣ (2 * k + 1))) := by
    intro ps hps
    induction ps with
    | nil =>
        intro S hS _
        exact ⟨hS, fun k _ => by simp⟩
    | cons p rest ih =>
        intro S hS h1
        have hp_props := mem_smallOddPrimes587_props (hps p (by simp))
        rcases hp_props with ⟨hp_prime, hp_odd, hp3, hp587⟩
        have hrest : ∀ q ∈ rest, q ∈ smallOddPrimes587 := fun q hq => hps q (by simp [hq])
        have hstart_eq : firstOddMultBit 0 p = (p * p - 1) / 2 := by
          unfold firstOddMultBit
          have hm0 : (2 * 0 + 1 + p - 1) / p = 1 := by
            rw [show 2 * 0 + 1 + p - 1 = p by omega, Nat.div_self (by omega)]
          rw [hm0]
          have hmod1 : Nat.mod 1 2 = 1 := rfl
          simp [hmod1, show 1 < p by omega]
        have hpp_ge : p * p ≥ 9 := by nlinarith only [hp3]
        have hpp_odd : (p * p) % 2 = 1 := by
          have := Nat.mul_mod p p 2; rw [hp_odd] at this; exact this
        have hpp_repr : 2 * ((p * p - 1) / 2) + 1 = p * p := by omega
        by_cases hle : 2 * 0 + 2 * W ≤ p * p
        · rw [List.foldl_cons, if_pos hle]
          have ih1 := ih hrest S hS h1
          refine ⟨ih1.1, fun k hk => ?_⟩
          rw [ih1.2 k hk]
          constructor
          · rintro ⟨hSk, hrestk⟩
            refine ⟨hSk, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqr
            · intro ⟨hsq, _⟩; omega
            · exact hrestk q hqr
          · rintro ⟨hSk, hall⟩
            exact ⟨hSk, fun q hq => hall q (by simp [hq])⟩
        · by_cases hws : W ≤ firstOddMultBit 0 p
          · rw [List.foldl_cons, if_neg hle, if_pos hws]
            have ih1 := ih hrest S hS h1
            refine ⟨ih1.1, fun k hk => ?_⟩
            rw [ih1.2 k hk]
            constructor
            · rintro ⟨hSk, hrestk⟩
              refine ⟨hSk, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hqr
              · intro ⟨hsq, _⟩; rw [hstart_eq] at hws; omega
              · exact hrestk q hqr
            · rintro ⟨hSk, hall⟩
              exact ⟨hSk, fun q hq => hall q (by simp [hq])⟩
          · have hlt : firstOddMultBit 0 p < W := by omega
            have hlim : W - firstOddMultBit 0 p ≤ p * 2 ^ 19 := by omega
            have hm := markOddComposite_testBit (S := S) hS hlt (by omega) hlim
            rw [List.foldl_cons, if_neg hle, if_neg hws]
            have h1' : ∀ k < W, (markOddComposite S W ((1 <<< W) - 1) (firstOddMultBit 0 p) p).testBit k = true → 1 ≤ k := by
              intro k hk htb
              rw [hm.2 k hk, Bool.and_eq_true] at htb
              exact h1 k hk htb.1
            have ih1 := ih hrest (markOddComposite S W ((1 <<< W) - 1) (firstOddMultBit 0 p) p) hm.1 h1'
            refine ⟨ih1.1, fun k hk => ?_⟩
            rw [ih1.2 k hk, hm.2 k hk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            have hdiv_iff : (firstOddMultBit 0 p ≤ k ∧ (k - firstOddMultBit 0 p) % p = 0) ↔
                (p * p ≤ 2 * k + 1 ∧ p ∣ (2 * k + 1)) := by
              rw [hstart_eq]
              constructor
              · rintro ⟨hle', hmod⟩
                have hdvd : p ∣ (k - (p * p - 1) / 2) := Nat.dvd_of_mod_eq_zero hmod
                have hsub : 2 * k + 1 - p * p = 2 * (k - (p * p - 1) / 2) := by omega
                have hdvd2 : p ∣ (2 * k + 1 - p * p) := hsub ▸ dvd_mul_of_dvd_right hdvd 2
                have hdvd3 : p ∣ (2 * k + 1 - p * p) + p * p := dvd_add hdvd2 (dvd_mul_right p p)
                have hle2 : p * p ≤ 2 * k + 1 := by omega
                rw [Nat.sub_add_cancel hle2] at hdvd3
                exact ⟨hle2, hdvd3⟩
              · rintro ⟨hle', hdvd⟩
                refine ⟨by rw [← hpp_repr] at hle'; omega, Nat.mod_eq_zero_of_dvd ?_⟩
                have hdvd2 : p ∣ (2 * k + 1 - p * p) := Nat.dvd_sub hdvd (dvd_mul_right p p)
                have hsub : 2 * k + 1 - p * p = 2 * (k - (p * p - 1) / 2) := by rw [← hpp_repr]; omega
                rw [hsub] at hdvd2
                exact (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).dvd_of_dvd_mul_left hdvd2
            rw [hdiv_iff]
            simp only [List.mem_cons, forall_eq_or_imp]
            tauto
  have hinit_hi : ∀ j, W ≤ j → ((((1 <<< W) - 1) ^^^ 1 : Nat)).testBit j = false := by
    intro j hj
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    have h1j : (1 : Nat).testBit j = false := by
      rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ j) with ⟨t, rfl⟩
      rw [Nat.testBit_succ]; simp
    simp [show ¬(j < W) by omega, h1j]
  have hinit_lo : ∀ k < W, ((((1 <<< W) - 1) ^^^ 1 : Nat)).testBit k = true ↔ 1 ≤ k := by
    intro k hk
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have h1k : (1 : Nat).testBit k = false := by
        rcases Nat.exists_eq_add_of_le' hkpos with ⟨t, rfl⟩
        rw [Nat.testBit_succ]; simp
      simp [hk, h1k, show 1 ≤ k from hkpos]
  have hfold_res := hfold smallOddPrimes587 (fun _ h => h) ((((1 <<< W) - 1) ^^^ 1)) hinit_hi (fun k hk h => (hinit_lo k hk).mp h)
  intro k hk
  unfold sieveOddBlock
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hfold_res.2 k hk, hinit_lo k hk]
  constructor
  · rintro ⟨hk1, hno⟩
    by_contra hnp
    have hn3 : 3 ≤ 2 * k + 1 := by omega
    let q := (2 * k + 1).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ 2 * k + 1 := Nat.minFac_dvd (2 * k + 1)
    have hq_sq : q * q ≤ 2 * k + 1 := by
      simpa [q, sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq_odd : q % 2 = 1 := by
      by_contra he
      have hq2 : q % 2 = 0 := by omega
      obtain ⟨t, ht⟩ := (Nat.dvd_of_mod_eq_zero hq2).trans hq_dvd
      omega
    have hq_lt : q < 588 := by nlinarith only [hq_sq, hk]
    have hq_mem : q ∈ smallOddPrimes587 := (mem_smallOddPrimes587_iff q hq_lt).mpr ⟨hq_prime, hq_odd⟩
    exact hno q hq_mem ⟨hq_sq, hq_dvd⟩
  · intro hp
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero] at hp
      exact absurd hp (by decide)
    · intro p hp_mem ⟨hsq, hdvd⟩
      rcases mem_smallOddPrimes587_props hp_mem with ⟨_, _, hp3, _⟩
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | heq
      · omega
      · nlinarith only [hp3, hsq, heq]

-- Bit-slice population count lemmas
private lemma radixSum_lt (b : Nat) : ∀ M (f : Nat → Nat), (∀ k < M, f k < 2 ^ b) →
    ∑ k ∈ Finset.range M, f k * (2 ^ b) ^ k < (2 ^ b) ^ M
  | 0, _, _ => by simp
  | M + 1, f, hf => by
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := radixSum_lt b M f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
      have h2 : f M ≤ 2 ^ b - 1 := Nat.le_pred_of_lt (hf M (Nat.lt_succ_self M))
      have h3 : f M * (2 ^ b) ^ M ≤ (2 ^ b - 1) * (2 ^ b) ^ M := Nat.mul_le_mul_right _ h2
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
      have h4 : (2 ^ b - 1) * (2 ^ b) ^ M + (2 ^ b) ^ M = (2 ^ b) ^ M * 2 ^ b := by
        calc (2 ^ b - 1) * (2 ^ b) ^ M + (2 ^ b) ^ M
            = ((2 ^ b - 1) + 1) * (2 ^ b) ^ M := by ring
          _ = 2 ^ b * (2 ^ b) ^ M := by rw [Nat.sub_add_cancel hpos]
          _ = (2 ^ b) ^ M * 2 ^ b := mul_comm _ _
      omega

private lemma radixSum_shiftRight (b M : Nat) (f : Nat → Nat) :
    (∀ k < M + 1, f k < 2 ^ b) →
    (∑ k ∈ Finset.range (M + 1), f k * (2 ^ b) ^ k) >>> b =
      ∑ k ∈ Finset.range M, f (k + 1) * (2 ^ b) ^ k := by
  intro hf
  rw [Nat.shiftRight_eq_div_pow, Finset.sum_range_succ', pow_zero, mul_one]
  have heq : ∑ k ∈ Finset.range M, f (k + 1) * (2 ^ b) ^ (k + 1) =
      (∑ k ∈ Finset.range M, f (k + 1) * (2 ^ b) ^ k) * 2 ^ b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  rw [Nat.add_comm _ (f 0), heq, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ M)), zero_add]

private lemma my_testBit_eq_div_mod (n j : Nat) :
    n.testBit j = decide ((n / 2 ^ j) % 2 = 1) := by
  induction j generalizing n with
  | zero =>
      rw [Nat.testBit_zero, pow_zero, Nat.div_one]
  | succ k ih =>
      rw [Nat.testBit_succ, ih (n / 2), pow_succ', Nat.div_div_eq_div_mul]

private lemma radixSum_testBit (b M : Nat) (f : Nat → Nat) (hf : ∀ k < M, f k < 2 ^ b) :
    (∀ k < M, ∀ r < b, (∑ i ∈ Finset.range M, f i * (2 ^ b) ^ i).testBit (b * k + r) = (f k).testBit r) ∧
    (∀ j, b * M ≤ j → (∑ i ∈ Finset.range M, f i * (2 ^ b) ^ i).testBit j = false) := by
  refine ⟨fun k hk r hr => ?_, fun j hj => ?_⟩
  · have hdecomp : ∑ i ∈ Finset.range M, f i * (2 ^ b) ^ i =
        (∑ i ∈ Finset.range k, f i * (2 ^ b) ^ i) +
        (f k + 2 ^ b * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i) * 2 ^ (b * k) := by
      have h1 : M = k + (1 + (M - k - 1)) := by omega
      conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      have ha : (2 ^ b) ^ k = 2 ^ (b * k) := by rw [← pow_mul]
      have hb : ∑ x ∈ Finset.range (M - k - 1), f (k + 1 + x) * (2 ^ b) ^ (k + 1 + x) =
          (2 ^ b * ∑ x ∈ Finset.range (M - k - 1), f (k + 1 + x) * (2 ^ b) ^ x) * 2 ^ (b * k) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_add (2 ^ b) (k + 1) x, pow_add (2 ^ b) k 1, pow_one, ha]; ring
      have hshift_comm : ∑ x ∈ Finset.range (M - k - 1), f (k + (1 + x)) * (2 ^ b) ^ (k + (1 + x)) =
          ∑ x ∈ Finset.range (M - k - 1), f (k + 1 + x) * (2 ^ b) ^ (k + 1 + x) := by
        refine Finset.sum_congr rfl fun x _ => by rw [Nat.add_assoc k 1 x]
      rw [hshift_comm, hb]; simp only [Nat.add_zero, ha]; ring
    have hlo : ∑ i ∈ Finset.range k, f i * (2 ^ b) ^ i < 2 ^ (b * k) := by
      have := radixSum_lt b k f (fun i hi => hf i (hi.trans hk))
      simpa [← pow_mul] using this
    rw [my_testBit_eq_div_mod, my_testBit_eq_div_mod]
    have hdiv : (∑ i ∈ Finset.range M, f i * (2 ^ b) ^ i) / 2 ^ (b * k + r) =
        (f k) / 2 ^ r + 2 ^ (b - r) * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i := by
      rw [hdecomp, pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
      have hb_eq : 2 ^ b = 2 ^ (b - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr.le]
      have hmul_r : 2 ^ b * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i =
          (2 ^ (b - r) * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i) * 2 ^ r := by
        calc 2 ^ b * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i
            = (2 ^ (b - r) * 2 ^ r) * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i := by rw [hb_eq]
          _ = (2 ^ (b - r) * ∑ i ∈ Finset.range (M - k - 1), f (k + 1 + i) * (2 ^ b) ^ i) * 2 ^ r := by ring
      rw [hmul_r, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv]
    have h2dvd : 2 ∣ 2 ^ (b - r) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · have hlt : ∑ i ∈ Finset.range M, f i * (2 ^ b) ^ i < 2 ^ j := by
      have := radixSum_lt b M f hf
      rw [← pow_mul] at this
      exact this.trans_le (Nat.pow_le_pow_right (by norm_num) hj)
    exact Nat.testBit_eq_false_of_lt hlt

private lemma shift_div_lt (N d : Nat) : ((1 <<< N) - 1) / d < 2 ^ N := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact (Nat.div_le_self _ _).trans_lt (Nat.sub_lt (by positivity) (by positivity))

private lemma shift_geom_mask_eq (N b M d c : Nat) (hN : N = b * M) (hd : 1 ≤ d) (hrel : 2 ^ b - 1 = d * c) :
    ((1 <<< N) - 1) / d = ∑ k ∈ Finset.range M, c * (2 ^ b) ^ k := by
  subst hN
  rw [Nat.shiftLeft_eq, one_mul]
  have hgeom : (2 ^ b - 1) * ∑ k ∈ Finset.range M, (2 ^ b) ^ k + 1 = (2 ^ b) ^ M := by
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, add_assoc, Nat.add_comm ((2 ^ b - 1) * (2 ^ b) ^ m) 1, ← add_assoc, ih, pow_succ']
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
        calc (2 ^ b) ^ m + (2 ^ b - 1) * (2 ^ b) ^ m
            = (1 + (2 ^ b - 1)) * (2 ^ b) ^ m := by ring
          _ = 2 ^ b * (2 ^ b) ^ m := by rw [Nat.add_sub_of_le hpos]
  have hsum : d * ∑ k ∈ Finset.range M, c * (2 ^ b) ^ k + 1 = 2 ^ (b * M) := by
    calc d * ∑ k ∈ Finset.range M, c * (2 ^ b) ^ k + 1
        = (d * c) * ∑ k ∈ Finset.range M, (2 ^ b) ^ k + 1 := by rw [← Finset.mul_sum, mul_assoc]
      _ = (2 ^ b - 1) * ∑ k ∈ Finset.range M, (2 ^ b) ^ k + 1 := by rw [← hrel]
      _ = (2 ^ b) ^ M := hgeom
      _ = 2 ^ (b * M) := by rw [← pow_mul]
  have hsub : d * ∑ k ∈ Finset.range M, c * (2 ^ b) ^ k = 2 ^ (b * M) - 1 := Nat.eq_sub_of_add_eq hsum
  rw [← hsub, Nat.mul_div_right _ hd]

private lemma radixSum_pair_two (M : Nat) (g : Nat → Nat) :
    ∑ k ∈ Finset.range (2 * M), g k * (2 ^ 1) ^ k =
      ∑ k ∈ Finset.range M, (g (2 * k) + 2 * g (2 * k + 1)) * (2 ^ 2) ^ k := by
  induction M with
  | zero => simp
  | succ m ihm =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
      have h1 : (2 ^ 1 : Nat) ^ (2 * m) = (2 ^ 2) ^ m := by rw [pow_one, ← pow_mul]
      have h2 : (2 ^ 1 : Nat) ^ (2 * m + 1) = 2 * (2 ^ 2) ^ m := by rw [pow_one, pow_succ', ← pow_mul, mul_comm]
      rw [h1, h2]; ring

private lemma sum_pair_range (n : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * n), f j := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

lemma m1_eq : m1_4096 = ∑ k ∈ Finset.range 2048, 1 * (2 ^ 2) ^ k :=
  shift_geom_mask_eq 4096 2 2048 3 1 (by norm_num) (by omega) (by decide)

lemma m2_eq : m2_4096 = ∑ k ∈ Finset.range 1024, 3 * (2 ^ 4) ^ k :=
  shift_geom_mask_eq 4096 4 1024 5 3 (by norm_num) (by omega) (by decide)

lemma m4_eq : m4_4096 = ∑ k ∈ Finset.range 512, 15 * (2 ^ 8) ^ k :=
  shift_geom_mask_eq 4096 8 512 17 15 (by norm_num) (by omega) (by decide)

lemma m8_eq : m8_4096 = ∑ k ∈ Finset.range 256, 255 * (2 ^ 16) ^ k :=
  shift_geom_mask_eq 4096 16 256 257 255 (by norm_num) (by omega) (by decide)

lemma mones16_eq : mones16_4096 = ∑ j ∈ Finset.range 256, (2 ^ 16) ^ j := by
  unfold mones16_4096
  have h := shift_geom_mask_eq 4096 16 256 65535 1 (by norm_num) (by omega) (by decide)
  simpa only [one_mul] using h

lemma m1_bit : ∀ j < 4096, m1_4096.testBit j = decide (j % 2 = 0) := by
  intro j hj
  rw [m1_eq]
  have h1 := (radixSum_testBit 2 2048 (fun _ => 1) (fun _ _ => by omega)).1 (j / 2) (by omega) (j % 2) (Nat.mod_lt j (by omega))
  rw [Nat.div_add_mod] at h1; rw [h1, show (1 : Nat) = 2 ^ 1 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  simp [show j % 2 < 1 ↔ j % 2 = 0 by omega]

lemma m2_bit : ∀ j < 4096, m2_4096.testBit j = decide (j % 4 < 2) := by
  intro j hj
  rw [m2_eq]
  have h1 := (radixSum_testBit 4 1024 (fun _ => 3) (fun _ _ => by omega)).1 (j / 4) (by omega) (j % 4) (Nat.mod_lt j (by omega))
  rw [Nat.div_add_mod] at h1; rw [h1, show (3 : Nat) = 2 ^ 2 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

lemma m4_bit : ∀ j < 4096, m4_4096.testBit j = decide (j % 8 < 4) := by
  intro j hj
  rw [m4_eq]
  have h1 := (radixSum_testBit 8 512 (fun _ => 15) (fun _ _ => by omega)).1 (j / 8) (by omega) (j % 8) (Nat.mod_lt j (by omega))
  rw [Nat.div_add_mod] at h1; rw [h1, show (15 : Nat) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

lemma m8_bit : ∀ j < 4096, m8_4096.testBit j = decide (j % 16 < 8) := by
  intro j hj
  rw [m8_eq]
  have h1 := (radixSum_testBit 16 256 (fun _ => 255) (fun _ _ => by omega)).1 (j / 16) (by omega) (j % 16) (Nat.mod_lt j (by omega))
  rw [Nat.div_add_mod] at h1; rw [h1, show (255 : Nat) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

lemma masks_lt : m1_4096 < 2 ^ 4096 ∧ m2_4096 < 2 ^ 4096 ∧ m4_4096 < 2 ^ 4096 ∧ m8_4096 < 2 ^ 4096 :=
  ⟨shift_div_lt 4096 3, shift_div_lt 4096 5, shift_div_lt 4096 17, shift_div_lt 4096 257⟩

lemma m1_bit_hi : ∀ j, 4096 ≤ j → m1_4096.testBit j = false := by
  intro j hj
  rw [m1_eq]
  exact (radixSum_testBit 2 2048 (fun _ => 1) (fun _ _ => by omega)).2 j (by omega)

private lemma radixSum_pair_mask (b M : Nat) (_hb : 1 ≤ b) (f : Nat → Nat)
    (hf : ∀ k < 2 * M, f k < 2 ^ b)
    (mask : Nat) (hm_lt : mask < 2 ^ (2 * b * M))
    (hm_bit : ∀ j < 2 * b * M, mask.testBit j = decide (j % (2 * b) < b)) :
    (∑ k ∈ Finset.range (2 * M), f k * (2 ^ b) ^ k) &&& mask =
      ∑ k ∈ Finset.range M, f (2 * k) * (2 ^ (2 * b)) ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  have heq_pairs : ∑ k ∈ Finset.range (2 * M), f k * (2 ^ b) ^ k =
      ∑ k ∈ Finset.range M, (f (2 * k) + 2 ^ b * f (2 * k + 1)) * (2 ^ (2 * b)) ^ k := by
    clear hm_bit hm_lt mask
    induction M with
    | zero => simp
    | succ m ihm =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm (fun k hk => hf k (by omega))]
        have h1 : (2 ^ b) ^ (2 * m) = (2 ^ (2 * b)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm 2 b]; ring_nf
        have h2 : (2 ^ b) ^ (2 * m + 1) = 2 ^ b * (2 ^ (2 * b)) ^ m := by
          rw [pow_succ', ← pow_mul, ← pow_mul, mul_comm 2 b]; ring_nf
        rw [h1, h2]; ring
  have hlt2b : ∀ k < M, f (2 * k) + 2 ^ b * f (2 * k + 1) < 2 ^ (2 * b) := by
    intro k hk
    have ha := hf (2 * k) (by omega)
    have hbb := hf (2 * k + 1) (by omega)
    rw [show 2 ^ (2 * b) = 2 ^ b * 2 ^ b by rw [← pow_add, two_mul]]
    nlinarith only [ha, hbb]
  have hltb : ∀ k < M, f (2 * k) < 2 ^ (2 * b) := fun k hk =>
    (hf (2 * k) (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  by_cases hj : j < 2 * b * M
  · have hk_lt : j / (2 * b) < M := Nat.div_lt_of_lt_mul hj
    have hr_lt : j % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
    have hj_eq : 2 * b * (j / (2 * b)) + j % (2 * b) = j := Nat.div_add_mod j (2 * b)
    have rt1 := (radixSum_testBit (2 * b) M (fun k => f (2 * k) + 2 ^ b * f (2 * k + 1)) hlt2b).1
      (j / (2 * b)) hk_lt (j % (2 * b)) hr_lt
    have rt2 := (radixSum_testBit (2 * b) M (fun k => f (2 * k)) hltb).1
      (j / (2 * b)) hk_lt (j % (2 * b)) hr_lt
    rw [heq_pairs, hm_bit j hj, ← hj_eq, rt1, rt2]
    by_cases hr : j % (2 * b) < b
    · have hlt_f : (f (2 * (j / (2 * b)))).testBit (j % (2 * b)) =
          (f (2 * (j / (2 * b))) + 2 ^ b * f (2 * (j / (2 * b)) + 1)).testBit (j % (2 * b)) := by
        rw [my_testBit_eq_div_mod, my_testBit_eq_div_mod]
        have hb_eq : 2 ^ b = 2 ^ (b - j % (2 * b)) * 2 ^ (j % (2 * b)) := by
          rw [← pow_add, Nat.sub_add_cancel hr.le]
        rw [hb_eq, show 2 ^ (b - j % (2 * b)) * 2 ^ (j % (2 * b)) * f (2 * (j / (2 * b)) + 1) =
            (2 ^ (b - j % (2 * b)) * f (2 * (j / (2 * b)) + 1)) * 2 ^ (j % (2 * b)) by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
        have h2dvd : 2 ∣ 2 ^ (b - j % (2 * b)) := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨t, ht⟩
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
      simp [hr, hlt_f]
    · have hge_b : b ≤ j % (2 * b) := by omega
      have hzero : (f (2 * (j / (2 * b)))).testBit (j % (2 * b)) = false :=
        Nat.testBit_eq_false_of_lt ((hf (2 * (j / (2 * b))) (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) hge_b))
      simp [hr, hzero]
  · have hj_ge : 2 * b * M ≤ j := by omega
    rw [Nat.testBit_eq_false_of_lt (hm_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hj_ge)), Bool.and_false]
    exact ((radixSum_testBit (2 * b) M (fun k => f (2 * k)) hltb).2 j hj_ge).symm

private lemma mones16_mul_shiftRight (c16 : Nat → Nat) (hc : ∀ k < 256, c16 k ≤ 16) :
    (((∑ k ∈ Finset.range 256, c16 k * (2 ^ 16) ^ k) * ∑ j ∈ Finset.range 256, (2 ^ 16) ^ j) >>> (16 * 255)) &&& 0xffff =
      ∑ k ∈ Finset.range 256, c16 k := by
  have hB : (2 ^ 16 : Nat) = 65536 := by norm_num
  have h1 : ∀ k ∈ Finset.range 256, ∑ j ∈ Finset.range (255 - k), (2 ^ 16 : Nat) ^ (k + j) ≤ ∑ m ∈ Finset.range 255, (2 ^ 16 : Nat) ^ m := by
    intro k hk; rw [Finset.mem_range] at hk
    conv_rhs => rw [show (255 : Nat) = k + (255 - k) by omega, Finset.sum_range_add]
    exact Nat.le_add_left _ _
  have hgeom : ∀ t, (65536 - 1) * ∑ m ∈ Finset.range t, (65536 : Nat) ^ m + 1 = 65536 ^ t := by
    intro t; induction t with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, add_assoc, Nat.add_comm _ 1, ← add_assoc, ih, pow_succ']
        have h : (65536 : Nat) ^ m + (65536 - 1) * 65536 ^ m = 65536 * 65536 ^ m := by ring
        omega
  have hlo_lt : (∑ k ∈ Finset.range 256, c16 k * ∑ j ∈ Finset.range (255 - k), (65536 : Nat) ^ (k + j)) < 65536 ^ 255 := by
    calc ∑ k ∈ Finset.range 256, c16 k * ∑ j ∈ Finset.range (255 - k), (65536 : Nat) ^ (k + j)
        ≤ ∑ _k ∈ Finset.range 256, 16 * ∑ m ∈ Finset.range 255, (65536 : Nat) ^ m := by
            refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul (hc k (Finset.mem_range.mp hk)) (by simpa [hB] using h1 k hk)
      _ = 4096 * ∑ m ∈ Finset.range 255, (65536 : Nat) ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      _ < (65536 - 1) * ∑ m ∈ Finset.range 255, (65536 : Nat) ^ m := by
            have hpos : 0 < ∑ m ∈ Finset.range 255, (65536 : Nat) ^ m := by
              rw [Finset.sum_pos_iff]; exact ⟨0, Finset.mem_range.mpr (by omega), by positivity⟩
            exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ < 65536 ^ 255 := by have := hgeom 255; omega
  have hsplit : (∑ k ∈ Finset.range 256, c16 k * (65536 : Nat) ^ k) * (∑ j ∈ Finset.range 256, (65536 : Nat) ^ j) =
      (∑ k ∈ Finset.range 256, c16 k * ∑ j ∈ Finset.range (255 - k), (65536 : Nat) ^ (k + j)) +
      ((∑ k ∈ Finset.range 256, c16 k) + (∑ k ∈ Finset.range 256, c16 k * ∑ t ∈ Finset.range k, (65536 : Nat) ^ t) * 65536) * 65536 ^ 255 := by
    rw [Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range 256, c16 k * (65536 : Nat) ^ k * (∑ j ∈ Finset.range 256, (65536 : Nat) ^ j) =
        c16 k * ∑ j ∈ Finset.range (255 - k), (65536 : Nat) ^ (k + j) +
        c16 k * 65536 ^ 255 + (c16 k * ∑ t ∈ Finset.range k, (65536 : Nat) ^ t) * 65536 * 65536 ^ 255 := by
      intro k hk; rw [Finset.mem_range] at hk
      conv_lhs => rw [show (256 : Nat) = (255 - k) + (1 + k) by omega, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      have hA : (65536 : Nat) ^ k * ∑ x ∈ Finset.range (255 - k), 65536 ^ x = ∑ j ∈ Finset.range (255 - k), 65536 ^ (k + j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => (pow_add 65536 k j).symm
      have hM : (65536 : Nat) ^ k * 65536 ^ (255 - k + 0) = 65536 ^ 255 := by rw [Nat.add_zero, ← pow_add]; congr 1; omega
      have hH : (65536 : Nat) ^ k * ∑ t ∈ Finset.range k, 65536 ^ (255 - k + (1 + t)) =
          (∑ t ∈ Finset.range k, (65536 : Nat) ^ t) * 65536 * 65536 ^ 255 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        calc (65536 : Nat) ^ k * 65536 ^ (255 - k + (1 + t)) = 65536 ^ (k + (255 - k + (1 + t))) := (pow_add _ _ _).symm
          _ = 65536 ^ (t + 1 + 255) := by congr 1; omega
          _ = 65536 ^ t * 65536 * 65536 ^ 255 := by rw [pow_add, pow_add, pow_one]
      rw [mul_add, mul_add, mul_assoc (c16 k), mul_assoc (c16 k), mul_assoc (c16 k), hA, hM, hH]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, add_mul, add_assoc]
  have hmid_lt : ∑ k ∈ Finset.range 256, c16 k < 65536 := by
    calc ∑ k ∈ Finset.range 256, c16 k ≤ ∑ _k ∈ Finset.range 256, 16 :=
          Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.mp hk)
      _ = 4096 := by simp [Finset.sum_const, Finset.card_range]
      _ < 65536 := by omega
  rw [hB, hsplit, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (16 * 255) = 65536 ^ 255 by rw [pow_mul, hB]]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 65536)), Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [show (0xffff : Nat) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, hB,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

lemma pop4096_eq_card {x : Nat} (hx : x < 2 ^ 4096) :
    pop4096 x = ((Finset.range 4096).filter (fun j => x.testBit j)).card := by
  let c1 : Nat → Nat := fun j => if x.testBit j then 1 else 0
  have hc1_lt : ∀ j < 4096, c1 j < 2 ^ 1 := fun j _ => by dsimp [c1]; split_ifs <;> omega
  have hx_eq : x = ∑ j ∈ Finset.range 4096, c1 j * (2 ^ 1) ^ j := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 4096
    · have := (radixSum_testBit 1 4096 c1 hc1_lt).1 j hj 0 (by omega)
      rw [one_mul, add_zero] at this
      rw [this]; dsimp [c1]; split_ifs with h <;> simp [h]
    · have hge : 1 * 4096 ≤ j := by omega
      rw [(radixSum_testBit 1 4096 c1 hc1_lt).2 j hge]
      exact Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  clear hx
  let c2 : Nat → Nat := fun k => c1 (2 * k) + c1 (2 * k + 1)
  have hc2_le : ∀ k < 2048, c2 k ≤ 2 := fun k _ => by
    dsimp [c2, c1]; by_cases h0 : x.testBit (2 * k) <;> by_cases h1 : x.testBit (2 * k + 1) <;> simp [h0, h1]
  have hc2_lt : ∀ k < 2048, c2 k < 2 ^ 2 := fun k hk => by have := hc2_le k hk; omega
  have hx1_shift : (x >>> 1) &&& m1_4096 = ∑ k ∈ Finset.range 2048, c1 (2 * k + 1) * (2 ^ 2) ^ k := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and]
    by_cases hj : j < 4096
    · rw [m1_bit j hj, Nat.testBit_shiftRight]
      have hk := (radixSum_testBit 2 2048 (fun k => c1 (2 * k + 1)) (fun k hk => (hc1_lt (2 * k + 1) (by omega)).trans_le (by decide))).1
        (j / 2) (by omega) (j % 2) (Nat.mod_lt j (by omega))
      rw [Nat.div_add_mod j 2] at hk; rw [hk]
      by_cases he : j % 2 = 0
      · have hj1 : 1 + j = 2 * (j / 2) + 1 := by omega
        simp only [he, hj1, decide_true, Bool.and_true]
        dsimp [c1]; by_cases hxbit : x.testBit (2 * (j / 2) + 1) = true <;> simp [hxbit]
      · have hj1 : j % 2 = 1 := by omega
        have hc_lt2 : c1 (2 * (j / 2) + 1) < 2 ^ (j % 2) := by rw [hj1, pow_one]; exact hc1_lt (2 * (j / 2) + 1) (by omega)
        simp [he, Nat.testBit_eq_false_of_lt hc_lt2]
    · have h1 := m1_bit_hi j (by omega)
      have h2 := (radixSum_testBit 2 2048 (fun k => c1 (2 * k + 1)) (fun k hk => (hc1_lt (2 * k + 1) (by omega)).trans_le (by decide))).2 j (by omega)
      rw [h1, Bool.and_false, h2]
  have hx1_eq : x - ((x >>> 1) &&& m1_4096) = ∑ k ∈ Finset.range 2048, c2 k * (2 ^ 2) ^ k := by
    apply Nat.sub_eq_of_eq_add
    conv_lhs => rw [hx_eq, show (4096 : Nat) = 2 * 2048 by norm_num]
    conv_rhs => rw [hx1_shift]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ k, (c2 k * (2 ^ 2) ^ k + c1 (2 * k + 1) * (2 ^ 2) ^ k) = (c1 (2 * k) + 2 * c1 (2 * k + 1)) * (2 ^ 2) ^ k := by
      intro k; dsimp [c2]; ring
    simp_rw [h1]
    rw [radixSum_pair_two 2048 c1]
  let c4 : Nat → Nat := fun k => c2 (2 * k) + c2 (2 * k + 1)
  have hc4_le : ∀ k < 1024, c4 k ≤ 4 := fun k hk => by
    have := hc2_le (2 * k) (by omega); have := hc2_le (2 * k + 1) (by omega); dsimp [c4]; omega
  have hc4_lt : ∀ k < 1024, c4 k < 2 ^ 4 := fun k hk => by have := hc4_le k hk; omega
  have hx2_eq : ((x - ((x >>> 1) &&& m1_4096)) &&& m2_4096) +
      (((x - ((x >>> 1) &&& m1_4096)) >>> 2) &&& m2_4096) =
      ∑ k ∈ Finset.range 1024, c4 k * (2 ^ 4) ^ k := by
    rw [hx1_eq]
    have ha := radixSum_pair_mask 2 1024 (by omega) c2 hc2_lt m2_4096 masks_lt.2.1 (fun j hj => m2_bit j hj)
    have hs := radixSum_shiftRight 2 2047 c2 (fun k hk => hc2_lt k hk)
    have hb : (∑ k ∈ Finset.range 2047, c2 (k + 1) * (2 ^ 2) ^ k) &&& m2_4096 =
        ∑ k ∈ Finset.range 1024, c2 (2 * k + 1) * (2 ^ 4) ^ k := by
      have hpad : ∑ k ∈ Finset.range 2047, c2 (k + 1) * (2 ^ 2) ^ k =
          ∑ k ∈ Finset.range 2048, (if k < 2047 then c2 (k + 1) else 0) * (2 ^ 2) ^ k := by
        conv_rhs => rw [Finset.sum_range_succ, if_neg (lt_irrefl 2047), zero_mul, add_zero]
        exact (Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]).symm
      rw [hpad]
      have hp := radixSum_pair_mask 2 1024 (by omega) (fun k => if k < 2047 then c2 (k + 1) else 0)
        (fun k hk => by split_ifs with h; exact hc2_lt (k + 1) (by omega); positivity)
        m2_4096 masks_lt.2.1 (fun j hj => m2_bit j hj)
      rw [hp]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk; rw [if_pos (by omega)]
    rw [ha, hs, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [c4]; ring
  let c8 : Nat → Nat := fun k => c4 (2 * k) + c4 (2 * k + 1)
  have hc8_le : ∀ k < 512, c8 k ≤ 8 := fun k hk => by
    have := hc4_le (2 * k) (by omega); have := hc4_le (2 * k + 1) (by omega); dsimp [c8]; omega
  have hc8_lt : ∀ k < 512, c8 k < 2 ^ 8 := fun k hk => by have := hc8_le k hk; omega
  have hx3_eq : (∑ k ∈ Finset.range 1024, c4 k * (2 ^ 4) ^ k +
      (∑ k ∈ Finset.range 1024, c4 k * (2 ^ 4) ^ k) >>> 4) &&& m4_4096 =
      ∑ k ∈ Finset.range 512, c8 k * (2 ^ 8) ^ k := by
    have hs := radixSum_shiftRight 4 1023 c4 (fun k hk => hc4_lt k hk)
    rw [hs]
    have hsum : ∑ k ∈ Finset.range 1024, c4 k * (2 ^ 4) ^ k +
        ∑ k ∈ Finset.range 1023, c4 (k + 1) * (2 ^ 4) ^ k =
        ∑ k ∈ Finset.range 1024, (c4 k + (if k < 1023 then c4 (k + 1) else 0)) * (2 ^ 4) ^ k := by
      have hpad : ∑ k ∈ Finset.range 1023, c4 (k + 1) * (2 ^ 4) ^ k =
          ∑ k ∈ Finset.range 1024, (if k < 1023 then c4 (k + 1) else 0) * (2 ^ 4) ^ k := by
        conv_rhs => rw [Finset.sum_range_succ, if_neg (lt_irrefl 1023), zero_mul, add_zero]
        exact (Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]).symm
      rw [hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hp := radixSum_pair_mask 4 512 (by omega) (fun k => c4 k + (if k < 1023 then c4 (k + 1) else 0))
      (fun k hk => by split_ifs with h; have := hc4_le k hk; have := hc4_le (k + 1) (by omega); omega; have := hc4_le k hk; omega)
      m4_4096 masks_lt.2.2.1 (fun j hj => m4_bit j hj)
    rw [hp]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk; rw [if_pos (by omega)]
  let c16 : Nat → Nat := fun k => c8 (2 * k) + c8 (2 * k + 1)
  have hc16_le : ∀ k < 256, c16 k ≤ 16 := fun k hk => by
    have := hc8_le (2 * k) (by omega); have := hc8_le (2 * k + 1) (by omega); dsimp [c16]; omega
  have hx4_eq : (∑ k ∈ Finset.range 512, c8 k * (2 ^ 8) ^ k +
      (∑ k ∈ Finset.range 512, c8 k * (2 ^ 8) ^ k) >>> 8) &&& m8_4096 =
      ∑ k ∈ Finset.range 256, c16 k * (2 ^ 16) ^ k := by
    have hs := radixSum_shiftRight 8 511 c8 (fun k hk => hc8_lt k hk)
    rw [hs]
    have hsum : ∑ k ∈ Finset.range 512, c8 k * (2 ^ 8) ^ k +
        ∑ k ∈ Finset.range 511, c8 (k + 1) * (2 ^ 8) ^ k =
        ∑ k ∈ Finset.range 512, (c8 k + (if k < 511 then c8 (k + 1) else 0)) * (2 ^ 8) ^ k := by
      have hpad : ∑ k ∈ Finset.range 511, c8 (k + 1) * (2 ^ 8) ^ k =
          ∑ k ∈ Finset.range 512, (if k < 511 then c8 (k + 1) else 0) * (2 ^ 8) ^ k := by
        conv_rhs => rw [Finset.sum_range_succ, if_neg (lt_irrefl 511), zero_mul, add_zero]
        exact (Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]).symm
      rw [hpad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hp := radixSum_pair_mask 8 256 (by omega) (fun k => c8 k + (if k < 511 then c8 (k + 1) else 0))
      (fun k hk => by split_ifs with h; have := hc8_le k hk; have := hc8_le (k + 1) (by omega); omega; have := hc8_le k hk; omega)
      m8_4096 masks_lt.2.2.2 (fun j hj => m8_bit j hj)
    rw [hp]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk; rw [if_pos (by omega)]
  have hsum_c16 : ∑ k ∈ Finset.range 256, c16 k = ((Finset.range 4096).filter (fun j => x.testBit j)).card := by
    rw [show ∑ k ∈ Finset.range 256, c16 k = ∑ k ∈ Finset.range 512, c8 k from sum_pair_range 256 c8]
    rw [show ∑ k ∈ Finset.range 512, c8 k = ∑ k ∈ Finset.range 1024, c4 k from sum_pair_range 512 c4]
    rw [show ∑ k ∈ Finset.range 1024, c4 k = ∑ k ∈ Finset.range 2048, c2 k from sum_pair_range 1024 c2]
    rw [show ∑ k ∈ Finset.range 2048, c2 k = ∑ j ∈ Finset.range 4096, c1 j from sum_pair_range 2048 c1]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hmul : (((∑ k ∈ Finset.range 256, c16 k * (2 ^ 16) ^ k) * mones16_4096) >>> (16 * 255)) &&& 0xffff =
      ∑ k ∈ Finset.range 256, c16 k := by
    rw [mones16_eq]
    exact mones16_mul_shiftRight c16 hc16_le
  unfold pop4096
  dsimp only
  rw [hx2_eq, hx3_eq, hx4_eq, hmul, hsum_c16]


lemma apOddMask_testBit {w step startBit : Nat} (hstep : 1 ≤ step) (hw : w ≤ 4096) :
    ∀ j, (apOddMask w step startBit).testBit j =
      decide (startBit ≤ j ∧ j < w ∧ (j - startBit) % step = 0) := by
  intro j
  unfold apOddMask
  split_ifs with hle
  · rw [Nat.zero_testBit]; symm; rw [decide_eq_false_iff_not]; omega
  · have hlt : startBit < w := by omega
    have hlim : w - startBit ≤ step * 2 ^ 13 := by
      have : w - startBit ≤ 4096 := by omega
      have : 1 * 4096 ≤ step * 2 ^ 13 := by nlinarith only [hstep]
      omega
    exact doubleMaskLoop_testBit 13 hstep hlt step (1 <<< startBit) dvd_rfl hlim (fun i => by
      rw [Nat.testBit_shiftLeft]
      by_cases his : startBit ≤ i
      · by_cases heq : i = startBit
        · subst heq; simp [hlt, show 0 < step from by omega]
        · have hne : (1 : Nat).testBit (i - startBit) = false := by
            rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ i - startBit) with ⟨t, ht⟩
            rw [ht, Nat.testBit_succ]; simp
          simp only [his, hne, decide_true, Bool.and_false]
          symm; rw [decide_eq_false_iff_not]; rintro ⟨_, h1, _, hmod⟩
          have := Nat.le_of_dvd (by omega : 0 < i - startBit) (Nat.dvd_of_mod_eq_zero hmod); omega
      · simp [his]) j

lemma startBitFor_spec {d a loB : Nat} (hd : 3 ≤ d) (ha : Nat.Coprime a d) :
    let step := if Nat.mod d 2 == 0 then d / 2 else d
    let sb := startBitFor d a loB
    1 ≤ step ∧ sb < step ∧
    ∀ j, (2 * (loB + j) + 1) % d = a % d ↔ sb ≤ j ∧ (j - sb) % step = 0 := by
  intro step sb
  have hmod_def : ∀ x y, Nat.mod x y = x % y := fun _ _ => rfl
  have hstep_eq : step = if d % 2 = 0 then d / 2 else d := by
    dsimp [step]; simp only [hmod_def, beq_iff_eq]
  have hstep_pos : 1 ≤ step := by rw [hstep_eq]; split_ifs <;> omega
  set n0 := (2 * loB + 1) % d
  set tgt := a % d
  set diff := (tgt + d - n0) % d
  have hn0_lt : n0 < d := Nat.mod_lt _ (by omega)
  have htgt_lt : tgt < d := Nat.mod_lt _ (by omega)
  have hdiff_lt : diff < d := Nat.mod_lt _ (by omega)
  have hsb_eq : sb = if diff % 2 = 0 then diff / 2 else (diff + d) / 2 := by
    dsimp [sb, startBitFor]; simp only [hmod_def, beq_iff_eq]; rfl
  have hdiff_even_of_even : d % 2 = 0 → diff % 2 = 0 := by
    intro hd2
    have hdvd2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd2
    have ha_odd : a % 2 = 1 := by
      by_contra he
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_gcd h2a hdvd2d
      rw [ha.gcd_eq_one] at this; omega
    have hn0_odd : n0 % 2 = 1 := by
      have h1 := Nat.mod_mod_of_dvd (2 * loB + 1) hdvd2d
      change n0 % 2 = (2 * loB + 1) % 2 at h1
      omega
    have htgt_odd : tgt % 2 = 1 := by
      have h1 := Nat.mod_mod_of_dvd a hdvd2d
      change tgt % 2 = a % 2 at h1
      omega
    have h1 := Nat.mod_mod_of_dvd (tgt + d - n0) hdvd2d
    change diff % 2 = (tgt + d - n0) % 2 at h1
    omega
  have hsb_lt : sb < step := by
    rw [hsb_eq, hstep_eq]
    by_cases hd2 : d % 2 = 0
    · simp only [hd2, hdiff_even_of_even hd2, ↓reduceIte]; omega
    · simp only [hd2, ↓reduceIte]; split_ifs <;> omega
  have hsb_hit : (2 * (loB + sb) + 1) % d = tgt := by
    have hdiff_eq : (n0 + diff) % d = tgt := by
      rw [show diff = (tgt + d - n0) % d from rfl, Nat.add_mod_mod]
      have hsum : n0 + (tgt + d - n0) = tgt + d := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt htgt_lt]
    have h2sb : (2 * sb) % d = diff := by
      rw [hsb_eq]
      by_cases hd2 : d % 2 = 0
      · have hde := hdiff_even_of_even hd2
        rw [if_pos hde, show 2 * (diff / 2) = diff by omega, Nat.mod_eq_of_lt hdiff_lt]
      · split_ifs with hdiff2
        · rw [show 2 * (diff / 2) = diff by omega, Nat.mod_eq_of_lt hdiff_lt]
        · rw [show 2 * ((diff + d) / 2) = diff + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt]
    calc (2 * (loB + sb) + 1) % d = ((2 * loB + 1) + 2 * sb) % d := by ring_nf
      _ = (n0 + (2 * sb) % d) % d := by rw [Nat.add_mod]
      _ = (n0 + diff) % d := by rw [h2sb]
      _ = tgt := hdiff_eq
  refine ⟨hstep_pos, hsb_lt, fun j => ?_⟩
  have hstep_dvd : ∀ m : Nat, d ∣ 2 * m ↔ step ∣ m := by
    intro m; rw [hstep_eq]
    split_ifs with hd2
    · have hd_eq : d = 2 * (d / 2) := by omega
      conv_lhs => rw [hd_eq]
      exact mul_dvd_mul_iff_left (by omega : 2 ≠ 0)
    · have hcop : Nat.Coprime d 2 :=
        Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega))
      exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
  have hdvd_of_add_mod : ∀ A B, (A + B) % d = A % d → d ∣ B := by
    intro A B h
    refine Nat.dvd_of_mod_eq_zero ?_
    have hA := Nat.mod_lt A (by omega : 0 < d)
    have hB := Nat.mod_lt B (by omega : 0 < d)
    have h1 : (A % d + B % d) % d = A % d := by rw [← Nat.add_mod, h]
    rcases lt_or_ge (A % d + B % d) d with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hlt2 : A % d + B % d - d < d := by omega
      have heq : (A % d + B % d) % d = A % d + B % d - d := by
        calc (A % d + B % d) % d = ((A % d + B % d - d) + d) % d := by congr 1; omega
          _ = (A % d + B % d - d) % d := Nat.add_mod_right _ _
          _ = A % d + B % d - d := Nat.mod_eq_of_lt hlt2
      rw [heq] at h1; omega
  constructor
  · intro hj_hit
    by_cases hle : sb ≤ j
    · refine ⟨hle, Nat.mod_eq_zero_of_dvd ((hstep_dvd (j - sb)).mp ?_)⟩
      have heq_sub : 2 * (loB + j) + 1 = (2 * (loB + sb) + 1) + 2 * (j - sb) := by omega
      rw [heq_sub] at hj_hit
      exact hdvd_of_add_mod _ _ (hj_hit.trans hsb_hit.symm)
    · exfalso
      have hlt : j < sb := by omega
      have heq_sub : 2 * (loB + sb) + 1 = (2 * (loB + j) + 1) + 2 * (sb - j) := by omega
      have hdvd2 : d ∣ 2 * (sb - j) := by
        apply hdvd_of_add_mod (2 * (loB + j) + 1)
        rw [← heq_sub, hsb_hit]; exact hj_hit.symm
      have := Nat.le_of_dvd (by omega : 0 < sb - j) ((hstep_dvd (sb - j)).mp hdvd2)
      omega
  · rintro ⟨hle, hmod⟩
    have hdvd2 : d ∣ 2 * (j - sb) := (hstep_dvd (j - sb)).mpr (Nat.dvd_of_mod_eq_zero hmod)
    have heq_sub : 2 * (loB + j) + 1 = (2 * (loB + sb) + 1) + 2 * (j - sb) := by omega
    rw [heq_sub, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd2, add_zero, Nat.mod_mod, hsb_hit]

lemma sliceCount_eq {d a loB wB : Nat} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    (hw : wB ≤ 4096) (hlim : loB + wB ≤ 172032) :
    let S_all := sieveOddBlock 0 172032 smallOddPrimes587
    let step := if Nat.mod d 2 == 0 then d / 2 else d
    let bits := (S_all >>> loB) &&& ((1 <<< wB) - 1)
    pop4096 (bits &&& apOddMask wB step (startBitFor d a loB)) =
      ((Finset.Ico (2 * loB) (2 * (loB + wB))).filter (fun n => n % 2 = 1 ∧ Nat.Prime n ∧ Nat.ModEq d n a)).card := by
  intro S_all step bits
  obtain ⟨hstep_pos, _, hsb⟩ := startBitFor_spec (loB := loB) hd ha
  have hlt_w : bits &&& apOddMask wB step (startBitFor d a loB) < 2 ^ wB := by
    have h1 : bits < 2 ^ wB := by
      dsimp [bits]; rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ h1
  have hlt_4096 : bits &&& apOddMask wB step (startBitFor d a loB) < 2 ^ 4096 :=
    hlt_w.trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  rw [pop4096_eq_card hlt_4096]
  refine Finset.card_bij (fun j _ => 2 * (loB + j) + 1) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Nat.testBit_and, apOddMask_testBit hstep_pos hw, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with ⟨hj4096, ⟨hbits, hsbj, hjw, hmod⟩⟩
    have hsall : S_all.testBit (loB + j) = true := by
      dsimp [bits] at hbits
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hbits
      exact hbits.1
    have hprime := (sieveOddBlock_testBit (loB + j) (by omega)).mp hsall
    have hmodeq : Nat.ModEq d (2 * (loB + j) + 1) a := (hsb j).mpr ⟨hsbj, hmod⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, hprime, hmodeq⟩⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hlo, hhi⟩, ⟨hn_odd, hn_prime, hn_mod⟩⟩
    let j := (n - 2 * loB - 1) / 2
    have hn_eq : n = 2 * (loB + j) + 1 := by omega
    have hj_lt : j < wB := by omega
    have hj4096 : j < 4096 := hj_lt.trans_le hw
    refine ⟨j, ?_, hn_eq.symm⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hj4096, ?_⟩
    rw [Nat.testBit_and, apOddMask_testBit hstep_pos hw, Bool.and_eq_true, decide_eq_true_eq]
    have hsall : S_all.testBit (loB + j) = true :=
      (sieveOddBlock_testBit (loB + j) (by omega)).mpr (hn_eq ▸ hn_prime)
    have hbits : bits.testBit j = true := by
      dsimp [bits]
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true]
      exact ⟨hsall, decide_eq_true hj_lt⟩
    obtain ⟨hsbj, hmod⟩ := (hsb j).mp (hn_eq ▸ hn_mod)
    exact ⟨hbits, hsbj, hj_lt, hmod⟩


lemma allRangeK_spec : ∀ f lo len p,
    len ≤ 2 ^ f →
    allRangeK (f + 1) lo len p = true →
    ∀ a, lo ≤ a → a < lo + len → p a = true := by
  intro f
  induction f with
  | zero =>
      intro lo len p hle hall a h1 h2
      simp only [pow_zero] at hle
      have : len = 0 ∨ len = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · have : a = lo := by omega
        subst this; simpa [allRangeK] using hall
  | succ f ih =>
      intro lo len p hle hall a h1 h2
      rcases len with _ | _ | len
      · omega
      · have : a = lo := by omega
        subst this; simpa [allRangeK] using hall
      · dsimp [allRangeK] at hall
        rw [Bool.and_eq_true] at hall
        set half := (len + 2) / 2
        have hhalf_le : half ≤ 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        have hrem_le : len + 2 - half ≤ 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        rcases lt_or_ge a (lo + half) with ha1 | ha2
        · exact ih lo half p hhalf_le hall.1 a h1 ha1
        · exact ih (lo + half) (len + 2 - half) p hrem_le hall.2 a ha2 (by omega)

noncomputable def thetaAP4 (N d a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a), Real.log (n : ℝ)

lemma thetaAP4_mono {M N d a : ℕ} (hMN : M ≤ N) : thetaAP4 M d a ≤ thetaAP4 N d a := by
  unfold thetaAP4
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hMN⟩, hn.2⟩
  · intro n hn _
    rw [Finset.mem_filter] at hn
    exact Real.log_nonneg (by exact_mod_cast hn.2.1.one_lt.le)

lemma thetaAP4_le_psiAP {N : ℕ} {x : ℝ} (hNx : (N : ℝ) ≤ x) (d a : ℕ) :
    thetaAP4 N d a ≤ psiAP x d a := by
  unfold thetaAP4 psiAP
  have hfl : N ≤ ⌊x⌋₊ := Nat.le_floor hNx
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a), Real.log (n : ℝ)
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_filter] at hn
          exact (ArithmeticFunction.vonMangoldt_apply_prime hn.2.1).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro n hn
            rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨⟨hn.1.1, hn.1.2.trans hfl⟩, hn.2.2⟩
          · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg

lemma rawPPList_check :
    ((2 :: smallOddPrimes587).all (fun p =>
      (List.range 17).all (fun j =>
        let pk := p ^ (j + 2)
        !(pk < 344064) || (pk, p) ∈ rawPPList))) = true := by decide +kernel

lemma rawPPList_valid :
    (rawPPList.all (fun (pk, p) =>
      decide (Nat.Prime p) && (List.range 17).any (fun j => pk == p ^ (j + 2)))) = true := by decide +kernel

lemma rawPPList_sorted : rawPPList.Pairwise (fun x y => x.1 < y.1) := by decide +kernel

lemma mkPPList_sorted : mkPPList.Pairwise (fun x y => x.1 < y.1) := by
  unfold mkPPList
  rw [List.pairwise_map]
  exact rawPPList_sorted

lemma rawPPList_complete {n p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k) (hpk : p ^ k = n) (hn : n < 344064) :
    (n, p) ∈ rawPPList := by
  have hp_lt : p < 588 := by
    have hsq : p * p ≤ p ^ k := by
      rw [← sq]; exact Nat.pow_le_pow_right hp.pos hk
    nlinarith only [hsq, hpk, hn]
  have hp_mem : p ∈ 2 :: smallOddPrimes587 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · simp
    · exact List.mem_cons_of_mem _ ((mem_smallOddPrimes587_iff p hp_lt).mpr ⟨hp, hodd⟩)
  have hk_lt : k < 19 := by
    have hpow2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    by_contra hge
    have : 2 ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hj_mem : k - 2 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp rawPPList_check p hp_mem
  have h2 := List.all_eq_true.mp h1 (k - 2) hj_mem
  have h3 : p ^ (k - 2 + 2) = n := by rw [Nat.sub_add_cancel hk, hpk]
  simp only [h3, hn, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

lemma takePP_spec (xh : Nat) : ∀ (l : List (Nat × Nat)) (acc : Nat),
    l.Pairwise (fun x y => x.1 < y.1) →
    (takePP xh l acc).1 = acc + ((l.filter (fun x => decide (x.1 < xh))).map Prod.snd).sum ∧
    (takePP xh l acc).2 = l.filter (fun x => !decide (x.1 < xh)) ∧
    (takePP xh l acc).2.Pairwise (fun x y => x.1 < y.1) := by
  intro l
  induction l with
  | nil => intro acc _; simp [takePP]
  | cons hd tl ih =>
      intro acc hpw
      rcases hd with ⟨pk, lp⟩
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hrel, hpw_tl⟩
      dsimp [takePP]
      by_cases hlt : pk < xh
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih (acc + lp) hpw_tl
        refine ⟨?_, ?_, h3⟩
        · rw [h1, List.filter_cons_of_pos (by simpa using hlt)]
          simp [Nat.add_assoc]
        · rw [h2, List.filter_cons_of_neg (by simpa using hlt)]
      · simp only [hlt, ↓reduceIte]
        have hf1 : ((pk, lp) :: tl).filter (fun x => decide (x.1 < xh)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · simpa using hlt
          · have := hrel x hxtl; simp only [decide_eq_true_eq]; omega
        have hf2 : ((pk, lp) :: tl).filter (fun x => !decide (x.1 < xh)) = (pk, lp) :: tl := by
          rw [List.filter_eq_self]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · simpa using hlt
          · have := hrel x hxtl; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
        refine ⟨by rw [hf1]; simp, hf2.symm, List.pairwise_cons.mpr ⟨hrel, hpw_tl⟩⟩

lemma filter_split_sum {α : Type*} (f : α → Nat) (P Q : α → Bool) (hPQ : ∀ z, P z = true → Q z = true) :
    ∀ l : List α,
      ((l.filter Q).map f).sum =
        ((l.filter P).map f).sum + (((l.filter (fun z => !P z)).filter Q).map f).sum ∧
      (l.filter (fun z => !P z)).filter (fun z => !Q z) = l.filter (fun z => !Q z) := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
      rcases ih with ⟨hs, hf⟩
      by_cases hpa : P a = true
      · have hqa := hPQ a hpa
        simp [hpa, hqa, hs, hf, Nat.add_assoc]
      · have hpa' : P a = false := by revert hpa; cases P a <;> simp
        by_cases hqa : Q a = true
        · simp [hpa', hqa, hs, hf]; ring
        · have hqa' : Q a = false := by revert hqa; cases Q a <;> simp
          simp [hpa', hqa', hs, hf]

lemma pairwise_fst_ne {α β : Type*} [LinearOrder α] {l : List (α × β)}
    (hpw : l.Pairwise (fun x y => x.1 < y.1)) :
    ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
      rw [List.pairwise_cons] at hpw
      intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
      · rfl
      · exact absurd hxy (ne_of_lt (hpw.1 y hyt))
      · exact absurd hxy.symm (ne_of_lt (hpw.1 x hxt))
      · exact ih hpw.2 x hxt y hyt hxy

lemma pairwise_nodup_of_fst_lt {α β : Type*} [LinearOrder α] {l : List (α × β)}
    (hpw : l.Pairwise (fun x y => x.1 < y.1)) : l.Nodup :=
  hpw.imp (fun h hne => by rw [hne] at h; exact lt_irrefl _ h)

lemma psiAP_le_thetaAP4_add_ppHi {x : ℝ} {xh d a : ℕ}
    (hx_nn : 0 ≤ x) (hfl : ⌊x⌋₊ < xh) (hxh : xh ≤ 344064) (hd : 3 ≤ d) (ha : a < d) :
    let ppA := mkPPList.filter (fun (pk, _) => Nat.mod pk d == a)
    let ppHi := ((ppA.filter (fun z => decide (z.1 < xh))).map Prod.snd).sum
    psiAP x d a ≤ thetaAP4 ⌊x⌋₊ d a + (ppHi : ℝ) / 1000000 := by
  intro ppA ppHi
  have hpart : (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a) =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a)) ∪
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ Nat.ModEq d n a)) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a))
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ Nat.ModEq d n a)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.1 h1.2.1
  have hsplit : psiAP x d a = thetaAP4 ⌊x⌋₊ d a +
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ Nat.ModEq d n a),
        ArithmeticFunction.vonMangoldt n := by
    unfold psiAP thetaAP4
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter] at hn
    exact ArithmeticFunction.vonMangoldt_apply_prime hn.2.1
  rw [hsplit]
  refine add_le_add (le_refl _) ?_
  let S_np := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n => ¬ Nat.Prime n ∧ Nat.ModEq d n a ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hnp_eq : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ Nat.ModEq d n a),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => by simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩) ?_
    intro n hn hnot
    simp only [S_np, Finset.mem_filter] at hn hnot
    by_contra hne
    exact hnot ⟨hn.1, hn.2.1, hn.2.2, hne⟩
  rw [hnp_eq]
  let L := ppA.filter (fun z => decide (z.1 < xh))
  have hL_pw : L.Pairwise (fun x y => x.1 < y.1) := (mkPPList_sorted.filter _).filter _
  have hL_nodup : L.Nodup := pairwise_nodup_of_fst_lt hL_pw
  have hpp_eq : (ppHi : ℝ) / 1000000 = ∑ z ∈ L.toFinset, ((z.2 : ℝ) / 1000000) := by
    dsimp [ppHi]
    rw [← List.sum_toFinset _ hL_nodup, Nat.cast_sum, Finset.sum_div]
  rw [hpp_eq]
  let S' := L.toFinset.filter (fun z => z.1 ∈ S_np)
  have hsub_le : ∑ z ∈ S', ((z.2 : ℝ) / 1000000) ≤ ∑ z ∈ L.toFinset, ((z.2 : ℝ) / 1000000) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  refine le_trans ?_ hsub_le
  have hbij : ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n = ∑ z ∈ S', ArithmeticFunction.vonMangoldt z.1 := by
    symm
    refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz; rw [Finset.mem_filter] at hz; exact hz.2
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_filter, List.mem_toFinset] at hz₁ hz₂
      exact pairwise_fst_ne hL_pw z₁ hz₁.1 z₂ hz₂.1 heq
    · intro n hn
      have hn' := hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn'
      rcases hn' with ⟨⟨hn1, hnfl⟩, hn_np, hn_mod, hn_ne⟩
      have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn_ne
      rcases hpp with ⟨p, k, hp_pr, hkpos, hpk⟩
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp only [pow_one] at hpk; subst hpk; exact hn_np hp
      have hn_lt : n < 344064 := hnfl.trans_lt (hfl.trans_le hxh)
      have hraw := rawPPList_complete hp hk2 hpk hn_lt
      have hmk : (n, logHi p) ∈ mkPPList := List.mem_map.mpr ⟨(n, p), hraw, rfl⟩
      have hmod_n : Nat.mod n d = a := by
        change n % d = a
        rw [show n % d = a % d from hn_mod, Nat.mod_eq_of_lt ha]
      have hmemL : (n, logHi p) ∈ L := by
        dsimp [L, ppA]
        rw [List.mem_filter, List.mem_filter]
        refine ⟨⟨hmk, by simp [hmod_n]⟩, decide_eq_true (hnfl.trans_lt hfl)⟩
      exact ⟨(n, logHi p), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmemL, hn⟩, rfl⟩
  rw [hbij]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [Finset.mem_filter, List.mem_toFinset] at hz
  have hz_mk : z ∈ mkPPList := ((List.mem_filter.mp hz.1).1 |> List.mem_filter.mp).1
  rcases List.mem_map.mp hz_mk with ⟨⟨pk, p⟩, hraw, rfl⟩
  have hval := List.all_eq_true.mp rawPPList_valid (pk, p) hraw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq] at hval
  rcases hval with ⟨hp, j, _, hpk⟩
  rw [hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega : j + 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact (logLo_le_log_le_logHi hp.one_lt.le).2

private lemma floor_div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (le_div_iff₀ hbR).mpr h2

lemma sliceTarget_le_rhsBound {xl d : ℕ} (hxl : 1 ≤ xl) (hd : 1 ≤ d) {x : ℝ} (hx : (xl : ℝ) ≤ x) :
    let ll := logLo xl
    let llSq := (ll * ll) / 25132744 + (3 * ll) / 4
    let Dl := logLo d
    (((Nat.sqrt xl * (llSq + (Dl * ll) / 6283186 + Dl / 2) : ℕ) : ℝ) / 1000000) ≤ rhsBound x d := by
  intro ll llSq Dl
  have hpi_h : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hx_ge1 : 1 ≤ x := (by exact_mod_cast hxl : (1 : ℝ) ≤ (xl : ℝ)).trans hx
  obtain ⟨hLl_le, _⟩ := logLo_le_log_le_logHi hxl
  obtain ⟨hDl_le, _⟩ := logLo_le_log_le_logHi hd
  have hLl_x : (ll : ℝ) / 1000000 ≤ Real.log x := hLl_le.trans (Real.log_le_log (by exact_mod_cast hxl) hx)
  have hLl_nn : 0 ≤ (ll : ℝ) / 1000000 := by positivity
  have hDl_nn : 0 ≤ (Dl : ℝ) / 1000000 := by positivity
  have ht1 : (((ll * ll) / 25132744 : ℕ) : ℝ) / 1000000 ≤ (Real.log x) ^ 2 / (8 * Real.pi) := by
    have hfd := floor_div_le_real (ll * ll) 25132744 (by norm_num)
    push_cast at hfd
    have h1 : (((ll * ll) / 25132744 : ℕ) : ℝ) / 1000000 ≤ ((ll : ℝ) / 1000000) ^ 2 / 25.132744 := by
      have := div_le_div_of_nonneg_right hfd (by norm_num : (0 : ℝ) ≤ 1000000)
      exact this.trans_eq (by ring)
    have hsq := sq_le_sq' (by linarith only [hLl_nn, hLl_x]) hLl_x
    have h2 : ((ll : ℝ) / 1000000) ^ 2 / 25.132744 ≤ (Real.log x) ^ 2 / (8 * Real.pi) :=
      div_le_div₀ (by positivity) hsq (by positivity) (by linarith only [hpi_h])
    exact h1.trans h2
  have ht2 : (((Dl * ll) / 6283186 : ℕ) : ℝ) / 1000000 ≤ Real.log (d : ℝ) * Real.log x / (2 * Real.pi) := by
    have hfd := floor_div_le_real (Dl * ll) 6283186 (by norm_num)
    push_cast at hfd
    have h1 : (((Dl * ll) / 6283186 : ℕ) : ℝ) / 1000000 ≤ ((Dl : ℝ) / 1000000) * ((ll : ℝ) / 1000000) / 6.283186 := by
      have := div_le_div_of_nonneg_right hfd (by norm_num : (0 : ℝ) ≤ 1000000)
      exact this.trans_eq (by ring)
    have hmul : ((Dl : ℝ) / 1000000) * ((ll : ℝ) / 1000000) ≤ Real.log (d : ℝ) * Real.log x :=
      mul_le_mul hDl_le hLl_x hLl_nn (hDl_nn.trans hDl_le)
    have h2 : ((Dl : ℝ) / 1000000) * ((ll : ℝ) / 1000000) / 6.283186 ≤ Real.log (d : ℝ) * Real.log x / (2 * Real.pi) :=
      div_le_div₀ (mul_nonneg (hDl_nn.trans hDl_le) (hLl_nn.trans hLl_x)) hmul (by linarith only [Real.pi_pos]) (by linarith only [hpi_h])
    exact h1.trans h2
  have ht3 : (((3 * ll) / 4 : ℕ) : ℝ) / 1000000 ≤ (3 / 4 : ℝ) * Real.log x := by
    have hfd := floor_div_le_real (3 * ll) 4 (by norm_num)
    push_cast at hfd
    linarith only [hfd, hLl_x]
  have ht4 : ((Dl / 2 : ℕ) : ℝ) / 1000000 ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) := by
    have hfd := floor_div_le_real Dl 2 (by norm_num)
    push_cast at hfd
    linarith only [hfd, hDl_le]
  have hsqrt_le : (Nat.sqrt xl : ℝ) ≤ Real.sqrt x := by
    have h1 : Nat.sqrt xl * Nat.sqrt xl ≤ xl := Nat.sqrt_le xl
    have h2 : ((Nat.sqrt xl : ℝ)) ^ 2 ≤ x := by
      have : ((Nat.sqrt xl : ℝ)) ^ 2 ≤ (xl : ℝ) := by exact_mod_cast (by simpa [sq] using h1)
      exact this.trans hx
    exact Real.le_sqrt_of_sq_le h2
  unfold rhsBound
  have hsum : (((llSq + (Dl * ll) / 6283186 + Dl / 2 : ℕ) : ℝ) / 1000000) ≤
      (Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ) := by
    dsimp [llSq]
    push_cast
    linarith only [ht1, ht2, ht3, ht4]
  calc (((Nat.sqrt xl * (llSq + (Dl * ll) / 6283186 + Dl / 2) : ℕ) : ℝ) / 1000000)
      = (Nat.sqrt xl : ℝ) * (((llSq + (Dl * ll) / 6283186 + Dl / 2 : ℕ) : ℝ) / 1000000) := by
          push_cast; ring
    _ ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) :=
        mul_le_mul hsqrt_le hsum (by positivity) (Real.sqrt_nonneg x)

lemma log2_bounds : (693147 : ℝ) / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 : ℝ) / 1000000 := by
  have h := logLo_le_log_le_logHi (n := 2) (by norm_num)
  have hlo : logLo 2 = 693147 := by decide +kernel
  have hhi : logHi 2 = 693148 := by decide +kernel
  rw [hlo, hhi] at h
  simpa using h

lemma thetaAP4_slice_bounds {d a loB wB : ℕ} (hd : 3 ≤ d) (ha_lt : a < d) (ha : Nat.Coprime a d)
    (hlo_ok : loB = 0 ∨ 2 ≤ loB) (hw2 : loB = 0 → 2 ≤ wB)
    (hw0 : 0 < wB) (hw : wB ≤ 4096) (hlim : loB + wB ≤ 172032) :
    let S_all := sieveOddBlock 0 172032 smallOddPrimes587
    let step := if Nat.mod d 2 == 0 then d / 2 else d
    let bits := (S_all >>> loB) &&& ((1 <<< wB) - 1)
    let c := pop4096 (bits &&& apOddMask wB step (startBitFor d a loB))
    let xl := 2 * loB
    let xh := 2 * (loB + wB)
    let init2Lo := if loB = 0 then (if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693147 else 0) else 0
    let init2Hi := if loB = 0 then (if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693148 else 0) else 0
    let prev := if loB = 0 then (0 : ℝ) else thetaAP4 (xl - 1) d a
    ((init2Lo + c * logLo (max 3 xl) : ℕ) : ℝ) / 1000000 ≤ thetaAP4 (xh - 1) d a - prev ∧
    thetaAP4 (xh - 1) d a - prev ≤ ((init2Hi + c * logHi (xh - 1) : ℕ) : ℝ) / 1000000 := by
  intro S_all step bits c xl xh init2Lo init2Hi prev
  have hsc : c = ((Finset.Ico xl xh).filter (fun n => n % 2 = 1 ∧ Nat.Prime n ∧ Nat.ModEq d n a)).card :=
    sliceCount_eq hd ha hw hlim
  let O := (Finset.Ico xl xh).filter (fun n => n % 2 = 1 ∧ Nat.Prime n ∧ Nat.ModEq d n a)
  have hO_sum : ((c * logLo (max 3 xl) : ℕ) : ℝ) / 1000000 ≤ ∑ n ∈ O, Real.log (n : ℝ) ∧
      ∑ n ∈ O, Real.log (n : ℝ) ≤ ((c * logHi (xh - 1) : ℕ) : ℝ) / 1000000 := by
    have hlow : ∀ n ∈ O, ((logLo (max 3 xl) : ℝ) / 1000000) ≤ Real.log (n : ℝ) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hn3 : 3 ≤ n := by
        have h2 := hn.2.2.1.two_le
        have hodd := hn.2.1
        omega
      have hmax : max 3 xl ≤ n := max_le hn3 hn.1.1
      have h1 := (logLo_le_log_le_logHi (n := max 3 xl) (by omega)).1
      have hpos_m : (0 : ℝ) < ((max 3 xl : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact h1.trans (Real.log_le_log hpos_m (by exact_mod_cast hmax))
    have hhi : ∀ n ∈ O, Real.log (n : ℝ) ≤ ((logHi (xh - 1) : ℝ) / 1000000) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hle : n ≤ xh - 1 := by omega
      have hxh_pos : 1 ≤ xh - 1 := by dsimp [xh]; omega
      have h2 := (logLo_le_log_le_logHi (n := xh - 1) hxh_pos).2
      exact (Real.log_le_log (by exact_mod_cast hn.2.2.1.pos) (by exact_mod_cast hle)).trans h2
    have hs1 := Finset.card_nsmul_le_sum O _ _ hlow
    have hs2 := Finset.sum_le_card_nsmul O _ _ hhi
    rw [nsmul_eq_mul, ← hsc] at hs1 hs2
    constructor
    · exact (by push_cast; ring : ((c * logLo (max 3 xl) : ℕ) : ℝ) / 1000000 = (c : ℝ) * ((logLo (max 3 xl) : ℝ) / 1000000)).symm ▸ hs1
    · exact (by push_cast; ring : ((c * logHi (xh - 1) : ℕ) : ℝ) / 1000000 = (c : ℝ) * ((logHi (xh - 1) : ℝ) / 1000000)).symm ▸ hs2
  by_cases hlo0 : loB = 0
  · have hwB2 : 2 ≤ wB := hw2 hlo0
    subst hlo0
    have hxl0 : xl = 0 := rfl
    have hprev0 : prev = 0 := by simp [prev]
    rw [hprev0, sub_zero]
    have hpart : (Finset.Icc 1 (xh - 1)).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a) =
        O ∪ ((Finset.Icc 1 (xh - 1)).filter (fun n => n = 2 ∧ Nat.Prime n ∧ Nat.ModEq d n a)) := by
      ext n
      simp only [O, hxl0, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, hnh⟩, hnp, hmod⟩
        rcases hnp.eq_two_or_odd with rfl | hodd
        · right; exact ⟨⟨hn1, hnh⟩, rfl, hnp, hmod⟩
        · left; exact ⟨⟨by omega, by omega⟩, hodd, hnp, hmod⟩
      · rintro (⟨⟨hn1, hnh⟩, hodd, hnp, hmod⟩ | ⟨⟨hn1, hnh⟩, rfl, hnp, hmod⟩)
        · exact ⟨⟨hnp.pos, by omega⟩, hnp, hmod⟩
        · exact ⟨⟨hn1, hnh⟩, hnp, hmod⟩
    have hdisj : Disjoint O ((Finset.Icc 1 (xh - 1)).filter (fun n => n = 2 ∧ Nat.Prime n ∧ Nat.ModEq d n a)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [O, Finset.mem_filter] at h1 h2
      omega
    have htwo_sum : ∑ n ∈ (Finset.Icc 1 (xh - 1)).filter (fun n => n = 2 ∧ Nat.Prime n ∧ Nat.ModEq d n a),
        Real.log (n : ℝ) = if Nat.ModEq d 2 a then Real.log 2 else 0 := by
      have hxh2 : 2 ≤ xh - 1 := by dsimp [xh]; omega
      by_cases h2 : Nat.ModEq d 2 a
      · rw [if_pos h2]
        have hsing : (Finset.Icc 1 (xh - 1)).filter (fun n => n = 2 ∧ Nat.Prime n ∧ Nat.ModEq d n a) = {2} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl, _⟩; rfl
          · rintro rfl; exact ⟨⟨by omega, hxh2⟩, rfl, Nat.prime_two, h2⟩
        rw [hsing, Finset.sum_singleton]; norm_num
      · rw [if_neg h2]
        have hemp : (Finset.Icc 1 (xh - 1)).filter (fun n => n = 2 ∧ Nat.Prime n ∧ Nat.ModEq d n a) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, rfl, _, hm⟩; exact h2 hm
        rw [hemp, Finset.sum_empty]
    have hcond_iff : (Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d) = true ↔ Nat.ModEq d 2 a := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      change (d % 2 = 1 ∧ a % d = 2 % d) ↔ 2 % d = a % d
      constructor
      · rintro ⟨_, h⟩; exact h.symm
      · intro h
        have ha2 : a = 2 := by
          have := Nat.mod_eq_of_lt ha_lt
          have := Nat.mod_eq_of_lt (by omega : 2 < d)
          omega
        subst ha2
        have hd_odd : d % 2 = 1 := by
          by_contra he
          have : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
          have := Nat.dvd_gcd (dvd_refl 2) this
          rw [ha.gcd_eq_one] at this; omega
        exact ⟨hd_odd, h.symm⟩
    have hinit_bounds : ((init2Lo : ℝ) / 1000000) ≤ (if Nat.ModEq d 2 a then Real.log 2 else 0) ∧
        (if Nat.ModEq d 2 a then Real.log 2 else 0) ≤ ((init2Hi : ℝ) / 1000000) := by
      dsimp [init2Lo, init2Hi]
      by_cases h2 : Nat.ModEq d 2 a
      · have hb := hcond_iff.mpr h2
        simp only [hb, ↓reduceIte, h2]
        exact log2_bounds
      · have hb : (Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d) = false := by
          cases h : (Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d)
          · rfl
          · exact absurd (hcond_iff.mp h) h2
        simp [hb, h2]
    have htheta_eq : thetaAP4 (xh - 1) d a = (∑ n ∈ O, Real.log (n : ℝ)) + (if Nat.ModEq d 2 a then Real.log 2 else 0) := by
      unfold thetaAP4; rw [hpart, Finset.sum_union hdisj, htwo_sum]
    rw [htheta_eq]
    constructor
    · push_cast at hO_sum hinit_bounds ⊢; linarith only [hO_sum.1, hinit_bounds.1]
    · push_cast at hO_sum hinit_bounds ⊢; linarith only [hO_sum.2, hinit_bounds.2]
  · have hlo2 : 2 ≤ loB := hlo_ok.resolve_left hlo0
    have hinit0 : init2Lo = 0 ∧ init2Hi = 0 := by simp [init2Lo, init2Hi, hlo0]
    have hprev_eq : prev = thetaAP4 (xl - 1) d a := if_neg hlo0
    rw [hinit0.1, hinit0.2, hprev_eq, zero_add, zero_add]
    have hxl4 : 4 ≤ xl := by dsimp [xl]; omega
    have hpart : (Finset.Icc 1 (xh - 1)).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a) =
        ((Finset.Icc 1 (xl - 1)).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a)) ∪ O := by
      ext n
      simp only [O, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hn1, hnh⟩, hnp, hmod⟩
        rcases le_or_gt n (xl - 1) with hle | hgt
        · left; exact ⟨⟨hn1, hle⟩, hnp, hmod⟩
        · right
          have hne2 : n ≠ 2 := by intro rfl; omega
          have hodd := hnp.eq_two_or_odd.resolve_left hne2
          exact ⟨⟨by omega, by omega⟩, hodd, hnp, hmod⟩
      · rintro (⟨⟨hn1, hle⟩, hnp, hmod⟩ | ⟨⟨hlo, hhi⟩, _, hnp, hmod⟩)
        · exact ⟨⟨hn1, by omega⟩, hnp, hmod⟩
        · exact ⟨⟨by omega, by omega⟩, hnp, hmod⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 (xl - 1)).filter (fun n => Nat.Prime n ∧ Nat.ModEq d n a)) O := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [O, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      omega
    have htheta_eq : thetaAP4 (xh - 1) d a - thetaAP4 (xl - 1) d a = ∑ n ∈ O, Real.log (n : ℝ) := by
      unfold thetaAP4
      rw [hpart, Finset.sum_union hdisj]
      ring
    rw [htheta_eq]
    exact hO_sum

def slicesSpecValid (cur endB : Nat) : List (Nat × Nat) → Bool
  | [] => cur == endB
  | (loB, wB) :: rest => (loB == cur) && (0 < wB) && (wB ≤ 4096) && slicesSpecValid (loB + wB) endB rest

lemma prefixSpec_valid : slicesSpecValid 0 50 prefixSpec = true := by decide +kernel
lemma checkedSpec_valid : slicesSpecValid 50 172032 checkedSpec = true := by decide +kernel

lemma slicesSpecValid_le : ∀ (specs : List (Nat × Nat)) (cur endB : Nat),
    slicesSpecValid cur endB specs = true → cur ≤ endB := by
  intro specs
  induction specs with
  | nil => intro cur endB h; simp only [slicesSpecValid, beq_iff_eq] at h; omega
  | cons hd tl ih =>
      intro cur endB h
      rcases hd with ⟨loB, wB⟩
      dsimp [slicesSpecValid] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact le_trans (by omega) (ih (loB + wB) endB h.2)

lemma buildSliceInfo_spec (S_all : Nat) :
    ∀ (specs : List (Nat × Nat)) (cur endB : Nat),
      slicesSpecValid cur endB specs = true →
      endB ≤ 172032 →
      let sls := buildSliceInfo S_all specs
      sls.length = specs.length ∧
      (∀ sl ∈ sls, cur ≤ sl.loB ∧ sl.xl = 2 * sl.loB ∧ sl.xh = 2 * (sl.loB + sl.wB) ∧
        0 < sl.wB ∧ sl.wB ≤ 4096 ∧ sl.loB + sl.wB ≤ 172032 ∧
        sl.bits = (S_all >>> sl.loB) &&& ((1 <<< sl.wB) - 1) ∧
        sl.lLo = logLo (max 3 sl.xl) ∧ sl.lHi = logHi (sl.xh - 1) ∧
        sl.sxl = Nat.sqrt sl.xl ∧ sl.ll = logLo sl.xl ∧
        sl.llSq = (sl.ll * sl.ll) / 25132744 + (3 * sl.ll) / 4) ∧
      (sls.foldl (fun c sl => if sl.loB = c then sl.loB + sl.wB else 999999) cur = endB) := by
  intro specs
  induction specs with
  | nil =>
      intro cur endB hv hend
      simp only [slicesSpecValid, beq_iff_eq] at hv
      subst hv
      simp [buildSliceInfo]
  | cons hd tl ih =>
      intro cur endB hv hend
      rcases hd with ⟨loB, wB⟩
      dsimp [slicesSpecValid] at hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨rfl, hw0⟩, hw4096⟩, htl⟩
      obtain ⟨hlen, hprops, hfold⟩ := ih (loB + wB) endB htl hend
      have hle_end : loB + wB ≤ endB := slicesSpecValid_le tl (loB + wB) endB htl
      refine ⟨by simp [buildSliceInfo, hlen], ?_, ?_⟩
      · intro sl hsl
        dsimp [buildSliceInfo] at hsl
        rcases List.mem_cons.mp hsl with rfl | hsl_tl
        · exact ⟨le_rfl, rfl, rfl, hw0, hw4096, hle_end.trans hend, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have htp := hprops sl hsl_tl
          exact ⟨le_trans (by omega) htp.1, htp.2⟩
      · dsimp [buildSliceInfo, List.foldl]; rw [if_pos rfl]; exact hfold

lemma sumPrefix_spec {d a : ℕ} (hd : 3 ≤ d) (ha_lt : a < d) (ha : Nat.Coprime a d) :
    let step := if Nat.mod d 2 == 0 then d / 2 else d
    let init2Lo := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693147 else 0
    let init2Hi := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693148 else 0
    let prefs := buildSliceInfo (sieveOddBlock 0 172032 smallOddPrimes587) prefixSpec
    let res := sumPrefix d a step prefs init2Lo init2Hi
    (res.1 : ℝ) / 1000000 ≤ thetaAP4 99 d a ∧ thetaAP4 99 d a ≤ (res.2 : ℝ) / 1000000 := by
  intro step init2Lo init2Hi prefs res
  dsimp [res, prefs, prefixSpec, buildSliceInfo, sumPrefix]
  have b0 := thetaAP4_slice_bounds (d := d) (a := a) (loB := 0) (wB := 16) hd ha_lt ha (Or.inl rfl) (fun _ => by omega) (by omega) (by omega) (by omega)
  have b1 := thetaAP4_slice_bounds (d := d) (a := a) (loB := 16) (wB := 16) hd ha_lt ha (Or.inr (by omega)) (fun h => by omega) (by omega) (by omega) (by omega)
  have b2 := thetaAP4_slice_bounds (d := d) (a := a) (loB := 32) (wB := 18) hd ha_lt ha (Or.inr (by omega)) (fun h => by omega) (by omega) (by omega) (by omega)
  dsimp at b0 b1 b2
  rcases b0 with ⟨b0l, b0h⟩
  rcases b1 with ⟨b1l, b1h⟩
  rcases b2 with ⟨b2l, b2h⟩
  dsimp [init2Lo, init2Hi, step]
  norm_num at b0l b0h b1l b1h b2l b2h ⊢
  constructor <;> linarith only [b0l, b0h, b1l, b1h, b2l, b2h]

lemma checkSlicesD_spec {d ph Dl a : ℕ} (hd : 3 ≤ d) (ha_lt : a < d) (ha : Nat.Coprime a d)
    (hph : ph = d.totient) (hDl : Dl = logLo d) :
    ∀ (bnds : List (SliceInfo × Nat × Nat × Bool))
      (curLo curHi ppHi : ℕ) (pp : List (Nat × Nat)) (curB : ℕ),
      curB ≤ 172032 →
      2 ≤ curB →
      (curLo : ℝ) / 1000000 ≤ thetaAP4 (2 * curB - 1) d a →
      thetaAP4 (2 * curB - 1) d a ≤ (curHi : ℝ) / 1000000 →
      ppHi = (((mkPPList.filter (fun (pk, _) => Nat.mod pk d == a)).filter (fun z => decide (z.1 < 2 * curB))).map Prod.snd).sum →
      pp = (mkPPList.filter (fun (pk, _) => Nat.mod pk d == a)).filter (fun z => !decide (z.1 < 2 * curB)) →
      (∀ t ∈ bnds,
        2 ≤ t.1.loB ∧ t.1.xl = 2 * t.1.loB ∧ t.1.xh = 2 * (t.1.loB + t.1.wB) ∧
        0 < t.1.wB ∧ t.1.wB ≤ 4096 ∧ t.1.loB + t.1.wB ≤ 172032 ∧
        t.1.bits = (sieveOddBlock 0 172032 smallOddPrimes587 >>> t.1.loB) &&& ((1 <<< t.1.wB) - 1) ∧
        t.1.lLo = logLo (max 3 t.1.xl) ∧ t.1.lHi = logHi (t.1.xh - 1) ∧
        t.1.sxl = Nat.sqrt t.1.xl ∧ t.1.ll = logLo t.1.xl ∧
        t.1.llSq = (t.1.ll * t.1.ll) / 25132744 + (3 * t.1.ll) / 4 ∧
        t.2.2.2 = !(t.1.xh ≤ d * d || 340000 ≤ t.1.xl) ∧
        (t.2.2.2 = true →
          t.2.1 = ph * (t.1.sxl * (t.1.llSq + (Dl * t.1.ll) / 6283186 + Dl / 2)) ∧
          t.2.2.1 = t.2.1 + t.1.xl * 1000000)) →
      (bnds.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) curB ≠ 999999) →
      checkSlicesD d ph a (if Nat.mod d 2 == 0 then d / 2 else d) curLo curHi ppHi bnds pp = true →
      ∀ {x : ℝ}, ((2 * curB : ℕ) : ℝ) ≤ x → x < 340000 → (d : ℝ) < Real.sqrt x →
        x < ((2 * bnds.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) curB : ℕ) : ℝ) →
        |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  intro bnds
  induction bnds with
  | nil =>
      intro curLo curHi ppHi pp curB _ _ _ _ _ _ _ _ _ x hx _ _ hlt
      exfalso; dsimp at hlt; push_cast at hx hlt; linarith only [hx, hlt]
  | cons hd_b tl ih =>
      intro curLo curHi ppHi pp curB hcur_le hcur2 hlo hhi hppHi hpp hbnds hchain hchk x hx_ge hx340 hd_sqrt hx_lt_end
      let ppA := mkPPList.filter (fun (pk, _) => Nat.mod pk d == a)
      rcases hd_b with ⟨sl, rhs, rhsXl, act⟩
      have hpb := hbnds (sl, rhs, rhsXl, act) List.mem_cons_self
      dsimp only at hpb
      rcases hpb with ⟨hloB2, hxl, hxh, hw0, hw4096, hlim, hbits, hlLo, hlHi, hsxl, hll, hllSq, hact_eq, hrhs_eq⟩
      have hloB_eq : sl.loB = curB := by
        by_contra hne
        dsimp at hchain
        rw [if_neg hne] at hchain
        have h99 : ∀ (l : List (SliceInfo × Nat × Nat × Bool)),
            (∀ t ∈ l, t.1.loB + t.1.wB ≤ 172032) →
            l.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) 999999 = 999999 := by
          intro l hl; induction l with
          | nil => rfl
          | cons y ys ihy =>
              have hy := hl y List.mem_cons_self
              have hne2 : y.1.loB ≠ 999999 := by omega
              simp [hne2, ihy (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
        exact hchain (h99 tl (fun z hz => (hbnds z (List.mem_cons_of_mem _ hz)).2.2.2.2.2.1))
      dsimp [checkSlicesD] at hchk
      set c := pop4096 (sl.bits &&& apOddMask sl.wB (if Nat.mod d 2 == 0 then d / 2 else d) (startBitFor d a sl.loB))
      set curHi' := curHi + c * sl.lHi
      set tk := takePP sl.xh pp ppHi
      set ppHi' := tk.1
      set pp' := tk.2
      set ok := !act || ((sl.xh * 1000000 ≤ rhs + ph * curLo) && (ph * (curHi' + ppHi') ≤ rhsXl))
      have hok : ok = true := by
        by_contra hne
        have hnok : (!ok) = true := by revert hne; cases ok <;> simp
        simp [hnok] at hchk
      have hrec : checkSlicesD d ph a (if Nat.mod d 2 == 0 then d / 2 else d) (curLo + c * sl.lLo) curHi' ppHi' tl pp' = true := by
        have hnok : (!ok) = false := by simp [hok]
        simpa [hnok] using hchk
      have hsl_bounds := thetaAP4_slice_bounds (d := d) (a := a) (loB := sl.loB) (wB := sl.wB)
        hd ha_lt ha (Or.inr hloB2) (fun h => by omega) hw0 hw4096 hlim
      dsimp at hsl_bounds
      simp only [show sl.loB ≠ 0 by omega, ↓reduceIte, zero_add] at hsl_bounds
      rw [← hxl, ← hxh, ← hlLo, ← hlHi, ← hbits] at hsl_bounds
      have hcur_eq_xl : 2 * curB = sl.xl := by rw [← hloB_eq, hxl]
      have hlo' : ((curLo + c * sl.lLo : ℕ) : ℝ) / 1000000 ≤ thetaAP4 (sl.xh - 1) d a := by
        rw [hcur_eq_xl] at hlo
        push_cast at hsl_bounds ⊢; linarith only [hlo, hsl_bounds.1]
      have hhi' : thetaAP4 (sl.xh - 1) d a ≤ (curHi' : ℝ) / 1000000 := by
        rw [hcur_eq_xl] at hhi
        dsimp [curHi']
        push_cast at hsl_bounds ⊢; linarith only [hhi, hsl_bounds.2]
      have hppA_pw : ppA.Pairwise (fun x y => x.1 < y.1) := mkPPList_sorted.filter _
      have hpp_pw : pp.Pairwise (fun x y => x.1 < y.1) := by rw [hpp]; exact hppA_pw.filter _
      have htk := takePP_spec sl.xh pp ppHi hpp_pw
      have hxl_le_xh : sl.xl ≤ sl.xh := by rw [hxl, hxh]; omega
      have hsplit_pp := filter_split_sum Prod.snd (fun z => decide (z.1 < sl.xl)) (fun z => decide (z.1 < sl.xh))
        (fun z hz => decide_eq_true ((decide_eq_true_eq.mp hz).trans_le hxl_le_xh)) ppA
      have hppHi_sl : ppHi = ((ppA.filter (fun z => decide (z.1 < sl.xl))).map Prod.snd).sum := by
        rw [hppHi, hcur_eq_xl]
      have hpp_sl : pp = ppA.filter (fun z => !decide (z.1 < sl.xl)) := by
        rw [hpp, hcur_eq_xl]
      have hppHi'_eq : ppHi' = ((ppA.filter (fun z => decide (z.1 < sl.xh))).map Prod.snd).sum := by
        dsimp [ppHi', tk]
        rw [htk.1, hppHi_sl, hpp_sl, hsplit_pp.1]
      have hpp'_eq : pp' = ppA.filter (fun z => !decide (z.1 < sl.xh)) := by
        dsimp [pp', tk]
        rw [htk.2.1, hpp_sl, hsplit_pp.2]
      rcases lt_or_ge x (sl.xh : ℝ) with hx_here | hx_next
      · have hact_true : act = true := by
          rw [hact_eq]
          have hd2_lt_x : ((d * d : ℕ) : ℝ) < x := by
            have hsq : (d : ℝ) * (d : ℝ) < Real.sqrt x * Real.sqrt x :=
              mul_self_lt_mul_self (by positivity) hd_sqrt
            rw [Real.mul_self_sqrt (by linarith only [hx_ge])] at hsq
            push_cast; linarith only [hsq]
          have hdd_lt_xh : d * d < sl.xh := by
            have : ((d * d : ℕ) : ℝ) < (sl.xh : ℝ) := hd2_lt_x.trans hx_here
            exact_mod_cast this
          have hxl_lt_340 : sl.xl < 340000 := by
            have : (sl.xl : ℝ) < 340000 := by rw [← hcur_eq_xl]; exact hx_ge.trans_lt hx340
            exact_mod_cast this
          have h1 : ¬(sl.xh ≤ d * d) := by omega
          have h2 : ¬(340000 ≤ sl.xl) := by omega
          simp [h1, h2]
        rcases hrhs_eq hact_true with ⟨hrhs, hrhsXl⟩
        have hok_parts : sl.xh * 1000000 ≤ rhs + ph * curLo ∧ ph * (curHi' + ppHi') ≤ rhsXl := by
          dsimp [ok] at hok; simp only [hact_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact hok
        have hx_nn : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx_ge
        have hfl_lt_xh : ⌊x⌋₊ < sl.xh := (Nat.floor_lt hx_nn).mpr hx_here
        have hfl_le_xh1 : ⌊x⌋₊ ≤ sl.xh - 1 := by omega
        have hx_ge_xl : (sl.xl : ℝ) ≤ x := hcur_eq_xl ▸ hx_ge
        have hxl1 : 1 ≤ sl.xl := by omega
        have htarget_le : ((sl.sxl * (sl.llSq + (Dl * sl.ll) / 6283186 + Dl / 2) : ℕ) : ℝ) / 1000000 ≤ rhsBound x d := by
          rw [hsxl, hllSq, hll, hDl]
          exact sliceTarget_le_rhsBound hxl1 (by omega) hx_ge_xl
        have hph_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hrhsR : (rhs : ℝ) = (d.totient : ℝ) * ((sl.sxl * (sl.llSq + (Dl * sl.ll) / 6283186 + Dl / 2) : ℕ) : ℝ) := by
          rw [hrhs, ← hph]; push_cast; ring
        have hrhs_div : (rhs : ℝ) / ((d.totient : ℝ) * 1000000) =
            ((sl.sxl * (sl.llSq + (Dl * sl.ll) / 6283186 + Dl / 2) : ℕ) : ℝ) / 1000000 := by
          rw [hrhsR]; field_simp [hph_pos.ne']
        have hlower : x / (d.totient : ℝ) - psiAP x d a ≤ rhsBound x d := by
          have htheta_le : (curLo : ℝ) / 1000000 ≤ psiAP x d a := by
            have hx_ge_xl1 : ((sl.xl - 1 : ℕ) : ℝ) ≤ x := by
              have : sl.xl - 1 ≤ sl.xl := Nat.sub_le _ _
              exact le_trans (by exact_mod_cast this) hx_ge_xl
            have h1 : (curLo : ℝ) / 1000000 ≤ thetaAP4 (sl.xl - 1) d a := by
              rw [hcur_eq_xl] at hlo; exact hlo
            exact h1.trans (thetaAP4_le_psiAP hx_ge_xl1 d a)
          have hchk1R : (sl.xh : ℝ) * 1000000 ≤ (rhs : ℝ) + (d.totient : ℝ) * (curLo : ℝ) := by
            rw [← hph]; exact_mod_cast hok_parts.1
          have hdiv : (sl.xh : ℝ) / (d.totient : ℝ) - (curLo : ℝ) / 1000000 ≤
              ((rhs : ℝ) / ((d.totient : ℝ) * 1000000)) := by
            rw [div_sub_div _ _ hph_pos.ne' (by norm_num),
              div_le_div_iff_of_pos_right (mul_pos hph_pos (by norm_num))]
            linarith only [hchk1R]
          have hx_div : x / (d.totient : ℝ) ≤ (sl.xh : ℝ) / (d.totient : ℝ) :=
            div_le_div_of_nonneg_right hx_here.le hph_pos.le
          linarith only [hx_div, htheta_le, hdiv, hrhs_div, htarget_le]
        have hupper : psiAP x d a - x / (d.totient : ℝ) ≤ rhsBound x d := by
          have hpsi_le : psiAP x d a ≤ (curHi' : ℝ) / 1000000 + (ppHi' : ℝ) / 1000000 := by
            have h1 := psiAP_le_thetaAP4_add_ppHi hx_nn hfl_lt_xh (by omega : sl.xh ≤ 344064) hd ha_lt
            dsimp at h1
            change psiAP x d a ≤ thetaAP4 ⌊x⌋₊ d a + (((ppA.filter (fun z => decide (z.1 < sl.xh))).map Prod.snd).sum : ℝ) / 1000000 at h1
            rw [← hppHi'_eq] at h1
            have h2 := (thetaAP4_mono hfl_le_xh1 (d := d) (a := a)).trans hhi'
            linarith only [h1, h2]
          have h2R_nat : d.totient * (curHi' + ppHi') ≤ rhs + sl.xl * 1000000 := by
            rw [← hph, ← hrhsXl]; exact hok_parts.2
          have hchk2R : (d.totient : ℝ) * ((curHi' : ℝ) + (ppHi' : ℝ)) ≤ (rhs : ℝ) + (sl.xl : ℝ) * 1000000 := by
            exact_mod_cast h2R_nat
          have hdiv : ((curHi' : ℝ) + (ppHi' : ℝ)) / 1000000 - (sl.xl : ℝ) / (d.totient : ℝ) ≤
              (rhs : ℝ) / ((d.totient : ℝ) * 1000000) := by
            rw [div_sub_div _ _ (by norm_num) hph_pos.ne', mul_comm (1000000 : ℝ) (d.totient : ℝ),
              div_le_div_iff_of_pos_right (mul_pos hph_pos (by norm_num))]
            linarith only [hchk2R]
          have hx_div : (sl.xl : ℝ) / (d.totient : ℝ) ≤ x / (d.totient : ℝ) :=
            div_le_div_of_nonneg_right hx_ge_xl hph_pos.le
          linarith only [hpsi_le, hdiv, hrhs_div, htarget_le, hx_div, show ((curHi' : ℝ) + (ppHi' : ℝ)) / 1000000 = (curHi' : ℝ) / 1000000 + (ppHi' : ℝ) / 1000000 by ring]
        exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩
      · have hnext_ge : ((2 * (sl.loB + sl.wB) : ℕ) : ℝ) ≤ x := by
          rw [← hxh]; exact hx_next
        have hlo'_2 : ((curLo + c * sl.lLo : ℕ) : ℝ) / 1000000 ≤ thetaAP4 (2 * (sl.loB + sl.wB) - 1) d a := by
          rw [← hxh]; exact hlo'
        have hhi'_2 : thetaAP4 (2 * (sl.loB + sl.wB) - 1) d a ≤ (curHi' : ℝ) / 1000000 := by
          rw [← hxh]; exact hhi'
        have hchain' : tl.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) (sl.loB + sl.wB) ≠ 999999 := by
          dsimp at hchain; rw [if_pos hloB_eq] at hchain; exact hchain
        have hx_lt' : x < ((2 * tl.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) (sl.loB + sl.wB) : ℕ) : ℝ) := by
          dsimp at hx_lt_end; rw [if_pos hloB_eq] at hx_lt_end; exact hx_lt_end
        exact ih (curLo + c * sl.lLo) curHi' ppHi' pp' (sl.loB + sl.wB) hlim (by omega)
          hlo'_2 hhi'_2 (by rw [← hxh]; exact hppHi'_eq) (by rw [← hxh]; exact hpp'_eq)
          (fun t ht => hbnds t (List.mem_cons_of_mem _ ht)) hchain' hrec hnext_ge hx340 hd_sqrt hx_lt'

lemma mem_buildBoundsD {d ph Dl : Nat} : ∀ (l : List SliceInfo) t,
    t ∈ buildBoundsD d ph Dl l → ∃ sl ∈ l,
      t.1 = sl ∧
      t.2.2.2 = !(sl.xh ≤ d * d || 340000 ≤ sl.xl) ∧
      (t.2.2.2 = true →
        t.2.1 = ph * (sl.sxl * (sl.llSq + (Dl * sl.ll) / 6283186 + Dl / 2)) ∧
        t.2.2.1 = t.2.1 + sl.xl * 1000000) := by
  intro l
  induction l with
  | nil => intro t ht; simp [buildBoundsD] at ht
  | cons s ss ih =>
      intro t ht
      dsimp [buildBoundsD] at ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · refine ⟨s, List.mem_cons_self, rfl, ?_, ?_⟩
        · split_ifs <;> rfl
        · intro hact; dsimp at hact ⊢; simp [hact]
      · obtain ⟨sl, hsl, ht1, ht2, ht3⟩ := ih t hmem
        exact ⟨sl, List.mem_cons_of_mem _ hsl, ht1, ht2, ht3⟩

lemma checkOneD_spec {prefs chks : List SliceInfo} {pps : List (Nat × Nat)} {d a : ℕ}
    (hd : 3 ≤ d) (hd120 : d ≤ 120) (ha_lt : a < d) (ha : Nat.Coprime a d)
    (hprefs : prefs = buildSliceInfo (sieveOddBlock 0 172032 smallOddPrimes587) prefixSpec)
    (hchks : chks = buildSliceInfo (sieveOddBlock 0 172032 smallOddPrimes587) checkedSpec)
    (hpps : pps = mkPPList)
    (hok : checkOneD prefs chks pps d = true)
    {x : ℝ} (hx100 : 100 ≤ x) (hx340 : x < 340000) (hd_sqrt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  dsimp [checkOneD] at hok
  have h120 : d ≤ 2 ^ 7 := by omega
  have ha_ok := allRangeK_spec 7 0 d _ h120 hok a (by omega) (by omega)
  have hgcd_false : (Nat.gcd a d != 1) = false := by simp [ha.gcd_eq_one]
  simp only [hgcd_false, Bool.false_eq_true, ↓reduceIte] at ha_ok
  set ph := fastPhi d
  set Dl := logLo d
  set bnds := buildBoundsD d ph Dl chks
  set step := if Nat.mod d 2 == 0 then d / 2 else d
  set init2Lo := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693147 else 0
  set init2Hi := if Nat.mod d 2 == 1 && Nat.mod a d == Nat.mod 2 d then 693148 else 0
  set cur := sumPrefix d a step prefs init2Lo init2Hi
  set ppA := pps.filter (fun (pk, _) => Nat.mod pk d == a)
  set tk0 := takePP 100 ppA 0
  have hsum := sumPrefix_spec hd ha_lt ha
  dsimp at hsum
  have hsum1 : (cur.1 : ℝ) / 1000000 ≤ thetaAP4 99 d a := by
    dsimp [cur, step, init2Lo]; rw [hprefs]; exact hsum.1
  have hsum2 : thetaAP4 99 d a ≤ (cur.2 : ℝ) / 1000000 := by
    dsimp [cur, step, init2Hi]; rw [hprefs]; exact hsum.2
  have hppA_pw : ppA.Pairwise (fun x y => x.1 < y.1) := by
    dsimp [ppA]; rw [hpps]; exact mkPPList_sorted.filter _
  have htk0 := takePP_spec 100 ppA 0 hppA_pw
  have hchks_spec := buildSliceInfo_spec (sieveOddBlock 0 172032 smallOddPrimes587) checkedSpec 50 172032 checkedSpec_valid le_rfl
  dsimp at hchks_spec
  rw [← hchks] at hchks_spec
  have hfold_bnds : ∀ (l : List SliceInfo),
      (buildBoundsD d ph Dl l).foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) 50 =
        l.foldl (fun c sl => if sl.loB = c then sl.loB + sl.wB else 999999) 50 := by
    intro l
    have : ∀ cur0, (buildBoundsD d ph Dl l).foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) cur0 =
        l.foldl (fun c sl => if sl.loB = c then sl.loB + sl.wB else 999999) cur0 := by
      intro cur0
      induction l generalizing cur0 with
      | nil => rfl
      | cons s ss ihs => simp [buildBoundsD, ihs]
    exact this 50
  have hfold_val : (bnds.foldl (fun c t => if t.1.loB = c then t.1.loB + t.1.wB else 999999) 50) = 172032 := by
    rw [hfold_bnds, hchks_spec.2.2]
  have hbnds_props : ∀ t ∈ bnds,
      2 ≤ t.1.loB ∧ t.1.xl = 2 * t.1.loB ∧ t.1.xh = 2 * (t.1.loB + t.1.wB) ∧
      0 < t.1.wB ∧ t.1.wB ≤ 4096 ∧ t.1.loB + t.1.wB ≤ 172032 ∧
      t.1.bits = (sieveOddBlock 0 172032 smallOddPrimes587 >>> t.1.loB) &&& ((1 <<< t.1.wB) - 1) ∧
      t.1.lLo = logLo (max 3 t.1.xl) ∧ t.1.lHi = logHi (t.1.xh - 1) ∧
      t.1.sxl = Nat.sqrt t.1.xl ∧ t.1.ll = logLo t.1.xl ∧
      t.1.llSq = (t.1.ll * t.1.ll) / 25132744 + (3 * t.1.ll) / 4 ∧
      t.2.2.2 = !(t.1.xh ≤ d * d || 340000 ≤ t.1.xl) ∧
      (t.2.2.2 = true →
        t.2.1 = ph * (t.1.sxl * (t.1.llSq + (Dl * t.1.ll) / 6283186 + Dl / 2)) ∧
        t.2.2.1 = t.2.1 + t.1.xl * 1000000) := by
    intro t ht
    obtain ⟨sl, hsl, ht1, ht2, ht3⟩ := mem_buildBoundsD chks t ht
    rw [ht1]
    have hslp := hchks_spec.2.1 sl hsl
    rcases hslp with ⟨h50, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨le_trans (by omega) h50, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ht2, ht3⟩
  have hph_eq : ph = d.totient := fastPhi_eq_totient (by omega) (by omega)
  exact checkSlicesD_spec hd ha_lt ha hph_eq rfl bnds cur.1 cur.2 tk0.1 tk0.2 50
    (by omega) (by omega)
    (by simpa [show 2 * 50 - 1 = 99 from rfl] using hsum1)
    (by simpa [show 2 * 50 - 1 = 99 from rfl] using hsum2)
    (by dsimp [tk0, ppA] at htk0 ⊢; rw [← hpps, htk0.1, zero_add])
    (by dsimp [tk0, ppA] at htk0 ⊢; rw [← hpps]; exact htk0.2.1)
    hbnds_props
    (by rw [hfold_val]; omega)
    ha_ok
    (by norm_num; exact hx100)
    hx340
    hd_sqrt
    (by rw [hfold_val]; norm_num; linarith only [hx340])

lemma part4P3Grid_spec : ∀ d, 3 ≤ d → d < 2400 → part4P3CheckD d = true →
    ∀ {x : ℝ} {a : ℕ}, Nat.Coprime a d → 100 ≤ x → x < 340000 → (d : ℝ) < Real.sqrt x →
      |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  intro d hd3 hd2400 hchk x a ha hx100 hx340 hd_sqrt
  dsimp [part4P3CheckD] at hchk
  have hd2_lt_x : ((d * d : ℕ) : ℝ) < x := by
    have hsq : (d : ℝ) * (d : ℝ) < Real.sqrt x * Real.sqrt x :=
      mul_self_lt_mul_self (by positivity) hd_sqrt
    rw [Real.mul_self_sqrt (by linarith only [hx100])] at hsq
    push_cast; linarith only [hsq]
  have hgrid_pos : ∀ u ∈ part4P3Grid, 1 ≤ u := by decide +kernel
  have hgo : ∀ (xl : ℕ) (rest : List ℕ),
      (∀ u ∈ xl :: rest, 1 ≤ u) →
      (xl : ℝ) ≤ x →
      part4P3Go d (xl :: rest) = true →
      (rest ≠ [] → x ≤ ((xl :: rest).getLast (by simp) : ℝ)) →
      rest ≠ [] →
      |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
    intro xl rest
    induction rest generalizing xl with
    | nil => intro _ _ _ _ hne; exact absurd rfl hne
    | cons xh r ih =>
        intro hpos hxl_le hgo_ok hlast _
        have hxl1 : 1 ≤ xl := hpos xl (by simp)
        dsimp [part4P3Go] at hgo_ok
        rw [Bool.and_eq_true] at hgo_ok
        rcases le_or_gt x (xh : ℝ) with hx_le | hx_gt
        · have hne : ¬(xh ≤ d * d) := by
            have : ((d * d : ℕ) : ℝ) < (xh : ℝ) := hd2_lt_x.trans_le hx_le
            exact_mod_cast this.not_ge
          have hok : part3IntervalOk xl xh d = true := by
            have := hgo_ok.1; simp only [hne, ↓reduceIte] at this; exact this
          exact part3IntervalOk_spec hxl1 hd3 hd2400 ha hok hxl_le hx_le
        · rcases r with _ | ⟨x3, rs⟩
          · exfalso
            have hx_le_last := hlast (by simp)
            dsimp at hx_le_last
            linarith only [hx_gt, hx_le_last]
          · exact ih xh (fun u hu => hpos u (List.mem_cons_of_mem _ hu)) hx_gt.le hgo_ok.2
              (fun _ => hlast (by simp)) (by simp)
  exact hgo 100 part4P3Grid.tail
    (fun u hu => hgrid_pos u (by dsimp [part4P3Grid] at hu ⊢; exact hu))
    hx100
    (by dsimp [part4P3Grid] at hchk ⊢; exact hchk)
    (fun _ => by
      have hlast : (100 :: part4P3Grid.tail).getLast (by simp) = 340000 := by decide
      rw [hlast]; norm_num; exact hx340.le)
    (by decide)

def part4Chunk0 : List Nat := [30, 36, 47, 54, 62, 90]
def part4Chunk1 : List Nat := [14, 27, 34, 43, 78, 102]
def part4Chunk2 : List Nat := [18, 38, 40, 49, 84, 120]
def part4Chunk3 : List Nat := [5, 10, 17, 31, 48, 58, 86]
def part4Chunk4 : List Nat := [7, 12, 23, 35, 41, 42, 64]
def part4Chunk5 : List Nat := [11, 22, 39, 46, 55, 68]
def part4Chunk6 : List Nat := [3, 8, 25, 45, 60, 75, 80]
def part4Chunk7 : List Nat := [4, 13, 15, 33, 52, 82, 96]
def part4Chunk8 : List Nat := [6, 16, 21, 37, 44, 56, 76]
def part4Chunk9 : List Nat := [20, 26, 50, 57, 70, 108]
def part4Chunk10 : List Nat := [24, 28, 63, 66, 72, 114]
def part4Chunk11 : List Nat := [9, 19, 29, 32, 51, 74]

def checkChunkD (ds : List Nat) : Bool :=
  let S_all := sieveOddBlock 0 172032 smallOddPrimes587
  let prefs := buildSliceInfo S_all prefixSpec
  let chks := buildSliceInfo S_all checkedSpec
  let pps := mkPPList
  ds.all (checkOneD prefs chks pps)

lemma part4_cover_all :
    (List.range 121).all (fun d =>
      d < 3 || d ∈ part4PassP3Ds ||
      d ∈ part4Chunk0 || d ∈ part4Chunk1 || d ∈ part4Chunk2 || d ∈ part4Chunk3 ||
      d ∈ part4Chunk4 || d ∈ part4Chunk5 || d ∈ part4Chunk6 || d ∈ part4Chunk7 ||
      d ∈ part4Chunk8 || d ∈ part4Chunk9 || d ∈ part4Chunk10 || d ∈ part4Chunk11) = true := by
  decide +kernel

lemma modEq_mod_right_iff {d n a : ℕ} : Nat.ModEq d n a ↔ Nat.ModEq d n (a % d) := by
  change n % d = a % d ↔ n % d = (a % d) % d
  rw [Nat.mod_mod]

lemma psiAP_mod_right (x : ℝ) (d a : ℕ) : psiAP x d a = psiAP x d (a % d) := by
  unfold psiAP
  congr 1
  ext n
  constructor
  · intro h; rw [Finset.mem_filter] at h ⊢; exact ⟨h.1, modEq_mod_right_iff.mp h.2⟩
  · intro h; rw [Finset.mem_filter] at h ⊢; exact ⟨h.1, modEq_mod_right_iff.mpr h.2⟩

lemma coprime_mod_left_iff {a d : ℕ} : Nat.Coprime a d ↔ Nat.Coprime (a % d) d := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a d, Nat.gcd_rec d a, Nat.gcd_comm]

lemma part4_region_of_chunks
    (hc0 : checkChunkD part4Chunk0 = true) (hc1 : checkChunkD part4Chunk1 = true)
    (hc2 : checkChunkD part4Chunk2 = true) (hc3 : checkChunkD part4Chunk3 = true)
    (hc4 : checkChunkD part4Chunk4 = true) (hc5 : checkChunkD part4Chunk5 = true)
    (hc6 : checkChunkD part4Chunk6 = true) (hc7 : checkChunkD part4Chunk7 = true)
    (hc8 : checkChunkD part4Chunk8 = true) (hc9 : checkChunkD part4Chunk9 = true)
    (hc10 : checkChunkD part4Chunk10 = true) (hc11 : checkChunkD part4Chunk11 = true)
    {x : ℝ} {d a : ℕ} (hd3 : 3 ≤ d) (hd120 : d ≤ 120) (ha : Nat.Coprime a d)
    (hx100 : 100 ≤ x) (hx340 : x < 340000) (hd_sqrt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d := by
  let a0 := a % d
  have ha0_lt : a0 < d := Nat.mod_lt a (by omega)
  have ha0 : Nat.Coprime a0 d := coprime_mod_left_iff.mp ha
  rw [psiAP_mod_right x d a]
  change |psiAP x d a0 - x / (d.totient : ℝ)| ≤ rhsBound x d
  have hcov := List.all_eq_true.mp part4_cover_all d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  have hnot3 : ¬(d < 3) := by omega
  simp only [hnot3, false_or] at hcov
  rcases hcov with ((((((((((((hp3 | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc)
  · exact part4P3Grid_spec d hd3 (by omega) (List.all_eq_true.mp part4_p3_ok d hp3) ha0 hx100 hx340 hd_sqrt
  all_goals
    first
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc0 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc1 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc2 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc3 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc4 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc5 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc6 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc7 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc8 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc9 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc10 d hc) hx100 hx340 hd_sqrt
    | exact checkOneD_spec hd3 hd120 ha0_lt ha0 rfl rfl rfl (List.all_eq_true.mp hc11 d hc) hx100 hx340 hd_sqrt

lemma part4_chunk_0 : checkChunkD part4Chunk0 = true := by decide +kernel
lemma part4_chunk_1 : checkChunkD part4Chunk1 = true := by decide +kernel
lemma part4_chunk_2 : checkChunkD part4Chunk2 = true := by decide +kernel
lemma part4_chunk_3 : checkChunkD part4Chunk3 = true := by decide +kernel
lemma part4_chunk_4 : checkChunkD part4Chunk4 = true := by decide +kernel
lemma part4_chunk_5 : checkChunkD part4Chunk5 = true := by decide +kernel
lemma part4_chunk_6 : checkChunkD part4Chunk6 = true := by decide +kernel
lemma part4_chunk_7 : checkChunkD part4Chunk7 = true := by decide +kernel
lemma part4_chunk_8 : checkChunkD part4Chunk8 = true := by decide +kernel
lemma part4_chunk_9 : checkChunkD part4Chunk9 = true := by decide +kernel
lemma part4_chunk_10 : checkChunkD part4Chunk10 = true := by decide +kernel
lemma part4_chunk_11 : checkChunkD part4Chunk11 = true := by decide +kernel

lemma part4_region {x : ℝ} {d a : ℕ} (hd3 : 3 ≤ d) (hd120 : d ≤ 120) (ha : Nat.Coprime a d)
    (hx100 : 100 ≤ x) (hx340 : x < 340000) (hd_sqrt : (d : ℝ) < Real.sqrt x) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ rhsBound x d :=
  part4_region_of_chunks
    part4_chunk_0 part4_chunk_1 part4_chunk_2 part4_chunk_3
    part4_chunk_4 part4_chunk_5 part4_chunk_6 part4_chunk_7
    part4_chunk_8 part4_chunk_9 part4_chunk_10 part4_chunk_11
    hd3 hd120 ha hx100 hx340 hd_sqrt

end Part4SmallModulus

end Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem Conjectures.Goldbach.GmUnsmoothPsiAp :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d → |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
  intro hGRH x d a hx hd3 ha
  change |Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP x d a - x / (d.totient : ℝ)| ≤
    Conjectures.Goldbach.GmUnsmoothPsiApAux.rhsBound x d
  by_cases hdsqrt : Real.sqrt x ≤ (d : ℝ)
  · exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part1_large_modulus hx hdsqrt
  · have hd_lt : (d : ℝ) < Real.sqrt x := lt_of_not_ge hdsqrt
    by_cases hd176 : 176 ≤ d
    · by_cases hx600 : 600000 ≤ x
      · exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part2_region hGRH hd3 ha hd_lt (Or.inr ⟨hd176, hx600⟩)
      · exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part3_region ha hd_lt (Or.inr ⟨hd176, lt_of_not_ge hx600⟩)
    · have hd175 : d ≤ 175 := Nat.le_of_lt_succ (lt_of_not_ge hd176)
      by_cases hx340 : 340000 ≤ x
      · exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part2_region hGRH hd3 ha hd_lt (Or.inl ⟨hd175, hx340⟩)
      · have hx_lt340 : x < 340000 := lt_of_not_ge hx340
        by_cases hd121 : 121 ≤ d
        · exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part3_region ha hd_lt (Or.inl ⟨hd121, hd175, hx_lt340⟩)
        · have hd120 : d ≤ 120 := Nat.le_of_lt_succ (lt_of_not_ge hd121)
          exact Conjectures.Goldbach.GmUnsmoothPsiApAux.part4_region hd3 hd120 ha hx hx_lt340 hd_lt
