import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

open Conjectures.Goldbach.ZetaZeroCountExplicitAux

namespace Stechkin

open Real

theorem trig_square (t : ℝ) :
    2.466 + 4.2028 * cos t + 2.5682 * cos (2*t) + 1.0428 * cos (3*t) +
      0.2178 * cos (4*t) = (1 + 1.58 * cos t + 0.66 * cos (2*t))^2 := by
  rw [show 4*t = 2*(2*t) by ring, cos_two_mul (2*t), cos_three_mul, cos_two_mul]
  ring

noncomputable def shift (σ : ℝ) := (1 + √(1 + 4*σ^2))/2

theorem shift_spec {σ : ℝ} (hσ : 1 ≤ σ) :
    σ < shift σ ∧ shift σ * (shift σ - 1) = σ^2 ∧
      0.4472 * (2 * shift σ - 1) ≤ σ := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4*σ^2 by positivity)
  have hn := Real.sqrt_nonneg (1 + 4*σ^2)
  have hlarge : 2*σ < √(1 + 4*σ^2) := by nlinarith
  have hsmall : 0.4472 * √(1 + 4*σ^2) ≤ σ := by
    nlinarith [sq_nonneg (σ - 1), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hσ]
  unfold shift
  constructor
  · linarith
  constructor <;> nlinarith

noncomputable def kernel (a t : ℝ) := a / (a^2 + t^2)

private theorem pair_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    kernel x t + kernel y t =
      (x+y) * ((x*y+t^2) / ((x*y+t^2)^2+(x-y)^2*t^2)) := by
  have h : 0 < x*y+t^2 := by positivity
  unfold kernel
  field_simp
  ring

private theorem ratio_le {A B d u : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hd' : d ≤ A+B) :
    (B+u)/((B+u)^2+d*u) ≤ (A+u)/((A+u)^2+d*u) := by
  have hB := hA.trans_le hAB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ A*B + (A+B-d)*u + u^2 := by
    have := sub_nonneg.mpr hd'
    positivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr hAB) h]

theorem kernel_pair_nonneg {σ β : ℝ} (hσ : 1 < σ) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (t : ℝ) :
    0.4472 * (kernel (shift σ-β) t + kernel (shift σ-(1-β)) t) ≤
      kernel (σ-β) t + kernel (σ-(1-β)) t := by
  obtain ⟨hshift, he, hk⟩ := shift_spec hσ.le
  let A := (σ-β)*(σ-(1-β))
  let B := (shift σ-β)*(shift σ-(1-β))
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  have hB : B = A+σ := by dsimp [A,B]; nlinarith only [he]
  have hd : (1-2*β)^2 ≤ A+B := by
    rw [hB]
    dsimp [A]
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hβ'), sq_nonneg (σ-1)]
  have h := ratio_le hA (show A ≤ B by rw [hB]; linarith) (sq_nonneg t)
    (sq_nonneg (1-2*β)) hd
  rw [pair_identity (by linarith : 0 < shift σ-β) (by linarith),
      pair_identity (by linarith : 0 < σ-β) (by linarith)]
  simp only [show ∀ s : ℝ, (s-β)-(s-(1-β)) = 1-2*β by intro; ring,
    show ∀ s : ℝ, (s-β)+(s-(1-β)) = 2*s-1 by intro; ring, ← mul_assoc]
  apply mul_le_mul (by linarith : 0.4472*(2*shift σ-1) ≤ 2*σ-1) h
  · have : 0 < B := by rw [hB]; linarith
    change 0 ≤ (B+t^2)/_
    positivity
  · linarith

theorem kernel_pair_at_zero {σ β : ℝ} (hσ : 1 < σ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    1/(σ-β) ≤ kernel (σ-β) 0 + kernel (σ-(1-β)) 0 -
      0.4472 * (kernel (shift σ-β) 0 + kernel (shift σ-(1-β)) 0) := by
  obtain ⟨hs, he, hk⟩ := shift_spec hσ.le
  have h1 : 0 < shift σ-β := by linarith
  have h2 : 0 < shift σ-(1-β) := by linarith
  have h3 : 0 < σ-(1-β) := by linarith
  have f (a : ℝ) (ha : 0 < a) : kernel a 0 = 1/a := by
    unfold kernel
    field_simp
    ring
  rw [f _ (by linarith), f _ h3, f _ h1, f _ h2]
  suffices H : 0.4472*(1/(shift σ-β)+1/(shift σ-(1-β))) ≤ 1/(σ-(1-β)) by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', ← mul_div_assoc, div_le_div_iff₀ (mul_pos h1 h2) h3]
  nlinarith only [mul_le_mul_of_nonneg_right hk h3.le, he,
    mul_nonneg (by linarith : 0 ≤ σ) (sub_nonneg.mpr hβ'), mul_nonneg hβ (sub_nonneg.mpr hβ')]

end Stechkin

namespace Stechkin

open Complex SchoenfeldRH TernaryGoldbach.Explicit
open scoped ComplexConjugate

abbrev XiZero := {ρ : ℂ // riemannXi ρ = 0}

noncomputable def mult (ρ : XiZero) : ℝ := analyticOrderNatAt riemannXi ρ

theorem one_le_mult (ρ : XiZero) : 1 ≤ mult ρ := by
  have ht := Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero
    differentiable_riemannXi riemannXi_nontrivial ρ
  have h0 := (differentiable_riemannXi.analyticAt (ρ : ℂ)).analyticOrderAt_ne_zero.mpr ρ.prop
  have hn : analyticOrderNatAt riemannXi ρ ≠ 0 := by
    simpa [analyticOrderNatAt, ENat.toNat_eq_zero, ht] using h0
  unfold mult
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn

private theorem xi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  change xiF (conj s) / 2 = conj (xiF s / 2)
  rw [xiF_conj, map_div₀, map_ofNat]

private theorem log_xi (s : ℂ) : logDeriv riemannXi s = logDeriv xiF s := by
  have he : riemannXi = fun z => xiF z * (2:ℂ)⁻¹ := by
    funext z
    exact div_eq_mul_inv _ _
  rw [he, logDeriv_mul_const _ _ (by norm_num)]

private theorem inv_re_kernel (s : ℂ) : (1/s).re = kernel s.re s.im := by
  simp only [kernel, Complex.inv_re, Complex.normSq_apply, pow_two, div_eq_mul_inv, one_mul]

noncomputable def pair (s : ℂ) (ρ : XiZero) : ℝ :=
  kernel (s.re - (ρ:ℂ).re) (s.im - (ρ:ℂ).im) +
  kernel (s.re - (1-(ρ:ℂ).re)) (s.im - (ρ:ℂ).im)

theorem hadamard_pair {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun ρ : XiZero => mult ρ * pair s ρ) (2 * (logDeriv riemannXi s).re) := by
  have hs' : riemannXi (1-conj s) ≠ 0 := by simpa [riemannXi_one_sub, xi_conj] using hs
  have h := Complex.hasSum_re ((hasSum_hadamard_riemannXi hs).sub (hasSum_hadamard_riemannXi hs'))
  have hl : logDeriv riemannXi (1-conj s) = -conj (logDeriv riemannXi s) := by
    rw [log_xi, log_xi, logDeriv_xiF_one_sub, logDeriv_xiF_conj]
  simp only [← logDeriv_apply, hl, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.conj_re] at h
  convert h using 1
  · funext ρ
    simp only [mult, pair, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.add_re, inv_re_kernel,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    unfold kernel
    rw [show 1-s.re-(ρ:ℂ).re = -(s.re-(1-(ρ:ℂ).re)) by ring]
    simp only [zero_sub, neg_neg, neg_sq, neg_div]
    ring
  · ring

private theorem xi_ne_zero {s : ℂ} (hs : 1 < s.re) : riemannXi s ≠ 0 :=
  fun hz => (riemannXi_zero_re_mem hz).2.not_gt hs

noncomputable def point (σ t : ℝ) : ℂ := ⟨σ,t⟩

noncomputable def diffXi (σ t : ℝ) : ℝ :=
  (logDeriv riemannXi (point σ t)).re - 0.4472 * (logDeriv riemannXi (point (shift σ) t)).re

private theorem hadamard_diff {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun ρ : XiZero => mult ρ * (pair (point σ t) ρ -
      0.4472 * pair (point (shift σ) t) ρ)) (2 * diffXi σ t) := by
  have h := (hadamard_pair (s := point σ t) (xi_ne_zero hσ)).sub
    ((hadamard_pair (s := point (shift σ) t) (xi_ne_zero (hσ.trans (shift_spec hσ.le).1))).mul_left 0.4472)
  convert h using 1
  · funext; ring
  · unfold diffXi; ring

private theorem pair_diff_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (ρ : XiZero) :
    0 ≤ pair (point σ t) ρ - 0.4472 * pair (point (shift σ) t) ρ := by
  have h := riemannXi_zero_re_mem ρ.prop
  exact sub_nonneg.mpr (kernel_pair_nonneg hσ h.1.le h.2.le _)

theorem diffXi_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) : 0 ≤ diffXi σ t := by
  have h := hadamard_diff hσ t
  have hn : 0 ≤ 2 * diffXi σ t := by
    rw [← h.tsum_eq]
    exact tsum_nonneg fun ρ => mul_nonneg (zero_le_one.trans (one_le_mult ρ)) (pair_diff_nonneg hσ t ρ)
  linarith

theorem diffXi_at_zero {σ : ℝ} (hσ : 1 < σ) (ρ : XiZero) (hr : 1/2 < (ρ:ℂ).re) :
    1 / (σ-(ρ:ℂ).re) ≤ diffXi σ (ρ:ℂ).im := by
  classical
  let z : XiZero := ⟨1-conj (ρ:ℂ), by simp [riemannXi_one_sub, xi_conj, ρ.prop]⟩
  have zr : (z:ℂ).re = 1-(ρ:ℂ).re := by simp [z]
  have zi : (z:ℂ).im = (ρ:ℂ).im := by simp [z]
  have hne : ρ ≠ z := by
    intro he
    have hh := congrArg (fun w : XiZero => (w:ℂ).re) he
    change (ρ:ℂ).re = (z:ℂ).re at hh
    linarith
  let f (w : XiZero) := mult w * (pair (point σ (ρ:ℂ).im) w -
    0.4472 * pair (point (shift σ) (ρ:ℂ).im) w)
  have ht := hadamard_diff hσ (ρ:ℂ).im
  have hh := ht.summable.sum_le_tsum ({ρ,z} : Finset XiZero)
    (fun w _ => mul_nonneg (zero_le_one.trans (one_le_mult w)) (pair_diff_nonneg hσ _ w))
  rw [ht.tsum_eq, Finset.sum_pair hne] at hh
  change f ρ + f z ≤ _ at hh
  have hh1 (w : XiZero) : pair (point σ (ρ:ℂ).im) w -
      0.4472 * pair (point (shift σ) (ρ:ℂ).im) w ≤ f w := by
    exact le_mul_of_one_le_left (pair_diff_nonneg hσ _ w) (one_le_mult w)
  have hb := riemannXi_zero_re_mem ρ.prop
  have hk := kernel_pair_at_zero hσ hb.1.le hb.2.le
  have hl := hh1 ρ
  have hm := hh1 z
  simp only [pair, point, zr, zi, sub_self, sub_sub_cancel] at hl hm
  linarith only [hh, hl, hm, hk]

end Stechkin

namespace Stechkin
open Complex SchoenfeldRH

-- Lower-height extension of BacklundGammaModulus.abs_digamma_re_sub_log_le
-- from the imported ZetaZeroCountExplicit module.
private theorem digamma_low {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 1/2 ≤ t) :
    |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 9 / (2 * t ^ 2) := by
  let w : ℂ := (a : ℂ) + t * I
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hre : w.re = a := by simp [w]
  have him : w.im = t := by simp [w]
  have hw : 0 < w.re := by simpa [hre] using ha0
  have hD : 0 < a ^ 2 + t ^ 2 := by positivity
  have hmain := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw
    (by rw [him, abs_of_pos ht0]; linarith)
  rw [him] at hmain
  have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
      a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
    have h := (Complex.abs_re_le_norm _).trans hmain
    simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
  have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
      Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
    have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      field_simp
      ring
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
    have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
      div_le_div_of_nonneg_right ha2 (sq_nonneg t)
    ring_nf at hq hl0 hl1 ⊢
    constructor <;> linarith
  have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
      a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
  rw [abs_le] at hR ⊢
  change -(9 / (2 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
    (Complex.digamma w).re - Real.log t ≤ 9 / (2 * t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  ring_nf at hR hlog hi ⊢
  constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2,
    sq_nonneg t⁻¹]

end Stechkin

namespace Stechkin

open Complex ArithmeticFunction

private noncomputable def weight (σ : ℝ) (n : ℕ) := vonMangoldt n * (n:ℝ)^(-σ)

noncomputable def Z (σ t : ℝ) := -(logDeriv riemannZeta (point σ t)).re

private theorem zeta_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => weight σ n * Real.cos (Real.log n * t)) (Z σ t) := by
  let s := point σ t
  have hs : 1 < s.re := hσ
  have H := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs).hasSum
  change HasSum _ (LSeries _ s).re at H
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, Complex.neg_re] at H
  apply H.congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight]
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_def₀ (by simp), Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  symm
  change (((vonMangoldt n : ℝ) : ℂ) * Complex.exp (Complex.log (n:ℂ) * -s)).re = _
  rw [Complex.re_ofReal_mul, Complex.exp_re, ← Complex.natCast_log]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.neg_re, Complex.neg_im, point, s,
    mul_neg, Real.cos_neg, weight, Real.rpow_def_of_pos hnR]
  ring

noncomputable def D (σ t : ℝ) := Z σ t - 0.4472 * Z (shift σ) t

theorem dirichlet_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 2.466 * D σ 0 + 4.2028 * D σ t + 2.5682 * D σ (2*t) +
      1.0428 * D σ (3*t) + 0.2178 * D σ (4*t) := by
  let w (n : ℕ) := weight σ n - 0.4472 * weight (shift σ) n
  have hs := (shift_spec hσ.le).1
  have H (u : ℝ) : HasSum (fun n : ℕ => w n * Real.cos (Real.log n * u)) (D σ u) := by
    apply ((zeta_sum hσ u).sub ((zeta_sum (hσ.trans hs) u).mul_left 0.4472)).congr_fun
    intro n; dsimp [w]; ring
  have h := (((((H 0).mul_left 2.466).add ((H t).mul_left 4.2028)).add
    ((H (2*t)).mul_left 2.5682)).add ((H (3*t)).mul_left 1.0428)).add
    ((H (4*t)).mul_left 0.2178)
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro n
  have hn : 0 ≤ w n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [w,weight]
    have hp := Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (neg_le_neg hs.le)
    have hpos := Real.rpow_nonneg (Nat.cast_nonneg n (α := ℝ)) (-(shift σ))
    dsimp [w,weight]
    nlinarith only [mul_nonneg (vonMangoldt_nonneg (n:=n)) hpos,
      mul_nonneg (vonMangoldt_nonneg (n:=n)) (sub_nonneg.mpr hp)]
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [show ∀ k : ℝ, Real.log n * (k*t) = k*(Real.log n*t) by intro; ring]
  simp_rw [show ∀ k : ℝ, Real.log n * (k*t) = k*(Real.log n*t) by intro; ring]
  nlinarith only [mul_nonneg hn (sq_nonneg (1 + 1.58 * Real.cos (Real.log n*t) +
    0.66 * Real.cos (2*(Real.log n*t)))), congrArg (fun x : ℝ => w n * x) (trig_square (Real.log n*t))]

end Stechkin

namespace Stechkin

open Complex SchoenfeldRH

theorem height_gt_four (ρ : XiZero) : 4 < |(ρ:ℂ).im| := by
  have h := hadamard_pair (s := 1) (by rw [riemannXi_one]; norm_num)
  have hb (z : XiZero) := riemannXi_zero_re_mem z.prop
  have hk {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
      a/(1+t^2) ≤ kernel a t := by
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha')]
  have H (z : XiZero) : 1/(1+(z:ℂ).im^2) ≤ pair 1 z := by
    have h1 := hk (t := -(z:ℂ).im) (hb z).1 (hb z).2.le
    have h2 := hk (t := -(z:ℂ).im) (sub_pos.mpr (hb z).2)
      (show 1-(z:ℂ).re ≤ 1 by linarith [(hb z).1])
    simp only [pair, Complex.one_re, Complex.one_im, zero_sub, sub_sub_cancel, neg_sq] at *
    rw [sub_div] at h2
    linarith only [h1,h2]
  have HP (z : XiZero) : 0 ≤ pair 1 z := (by positivity : 0 ≤ 1/(1+(z:ℂ).im^2)).trans (H z)
  have hm := h.summable.le_tsum ρ fun z _ => mul_nonneg (zero_le_one.trans (one_le_mult z)) (HP z)
  rw [h.tsum_eq, logDeriv_apply, deriv_div_riemannXi_one, Complex.ofReal_re] at hm
  have he := (H ρ).trans (le_mul_of_one_le_left (HP ρ) (one_le_mult ρ))
  have hg := (div_lt_iff₀ (by positivity : 0 < 1+(ρ:ℂ).im^2)).mp
    (he.trans_lt (hm.trans_lt two_mul_xiConst_lt))
  rw [← sq_abs] at hg
  nlinarith [abs_nonneg (ρ:ℂ).im]

private theorem shift_le_two {σ : ℝ} (h : 1 < σ) (h' : σ ≤ 1.2) : shift σ ≤ 2 := by
  obtain ⟨h1,h2,-⟩ := shift_spec h.le
  have := mul_self_le_mul_self (by linarith : 0 ≤ σ) h'
  nlinarith

noncomputable def gammaTerm (a t : ℝ) := (Complex.digamma ((a:ℂ) + t*I)).re

noncomputable def arch (σ t : ℝ) := kernel σ t + kernel (σ-1) t -
  Real.log Real.pi/2 + gammaTerm (σ/2) (t/2)/2

theorem decompose {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    D σ t = -diffXi σ t + arch σ t - 0.4472 * arch (shift σ) t := by
  have H {u : ℝ} (hu : 1 < u) :
      Z u t = -(logDeriv riemannXi (point u t)).re + arch u t := by
    have he := congrArg Complex.re (logDeriv_riemannZeta_eq (s := point u t) hu)
    have hs : point u t / 2 = ((u/2 : ℝ):ℂ) + ((t/2:ℝ):ℂ)*I := by
      apply Complex.ext <;> simp [point, Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [hs] at he
    simp only [Complex.add_re, Complex.sub_re, inv_re_kernel, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at he
    unfold Z arch gammaTerm
    rw [logDeriv_apply, logDeriv_apply]
    simp only [point] at he ⊢
    linarith only [he]
  rw [D, H hσ, H (hσ.trans (shift_spec hσ.le).1)]
  unfold diffXi
  ring

private theorem log_pi_ge_one : 1 ≤ Real.log Real.pi :=
  (Real.le_log_iff_exp_le Real.pi_pos).mpr (Real.exp_one_lt_three.trans Real.pi_gt_three).le

private theorem gamma_real (u : ℝ) (hu : 0 < u) :
    Real.log (u/2) / 2 ≤ 1/u + gammaTerm (u/2) 0 / 2 ∧
    1/u + gammaTerm (u/2) 0 / 2 ≤ Real.log (u/2+1) / 2 := by
  have hp : 0 < u/2 := by positivity
  have h := P4.bounds (x := u/2+1) (by linarith)
  have he := Complex.digamma_apply_add_one ((u/2:ℝ):ℂ) (P4.re_ne_neg_nat hp)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, P4.digamma_ofReal_eq (by positivity)] at he
  have herr := congrArg Complex.re he
  simp only [Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re] at herr
  simp only [gammaTerm, Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_right] at *
  rw [show (u/2)⁻¹ = 2/u by field_simp] at herr
  rw [show 2/u = 2*(1/u) by ring] at herr
  constructor <;> linarith [h.1,h.2]

theorem arch_zero_le {σ : ℝ} (hs : 1 < σ) (hs' : σ ≤ 1.2) :
    arch σ 0 - 0.4472 * arch (shift σ) 0 ≤ 1/(σ-1) := by
  have hs1 := (shift_spec hs.le).1
  have hs2 := shift_le_two hs hs'
  have h1 := (gamma_real σ (by linarith)).2
  have h2 := (gamma_real (shift σ) (by linarith)).1
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < σ/2+1)
  have hl' := Real.log_le_log (by norm_num : 0 < (2:ℝ)⁻¹)
    (show (2:ℝ)⁻¹ ≤ shift σ/2 by linarith)
  rw [Real.log_inv] at hl'
  have hd : 1 ≤ 1/(shift σ-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have f (a : ℝ) (ha : 0 < a) : kernel a 0 = 1/a := by unfold kernel; field_simp; ring
  unfold arch
  rw [f _ (by linarith), f _ (by linarith), f _ (by linarith), f _ (by linarith)]
  linarith only [h1,h2,hl,hl',Real.log_two_lt_d9,hs',hd,log_pi_ge_one]

end Stechkin

namespace Stechkin

open Complex SchoenfeldRH

private theorem arch_freq_le {σ t : ℝ} (hs : 1 < σ) (hs' : σ ≤ 1.2) (ht : 4 ≤ t) :
    arch σ t - 0.4472 * arch (shift σ) t ≤
      0.2764 * (Real.log t - Real.log 2 - Real.log Real.pi) + 15/t^2 := by
  have hshift := (shift_spec hs.le).1
  have hs2 := shift_le_two hs hs'
  have hp : 0 < t := by linarith
  have dg {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
      |gammaTerm (u/2) (t/2) - Real.log (t/2)| ≤ 18/t^2 := by
    have ha : 1/2 ≤ u/2 := by linarith
    have ha' : u/2 ≤ 3/2 := by linarith
    have H : |gammaTerm (u/2) (t/2) - Real.log (t/2)| ≤ 9/(2*(t/2)^2) := by
      by_cases hh : 50 ≤ t/2
      · exact TernaryGoldbach.RSBounds.BacklundGammaModulus.abs_digamma_re_sub_log_le ha ha' hh
      · exact digamma_low ha ha' (by linarith)
    convert H using 1
    ring
  have KU {u : ℝ} (hu : 0 ≤ u) : kernel u t ≤ u/t^2 := by
    apply div_le_div_of_nonneg_left hu (by positivity)
    nlinarith [sq_nonneg u]
  have KN {u : ℝ} (hu : 0 ≤ u) : 0 ≤ kernel u t := by unfold kernel; positivity
  have d1 := (abs_le.mp (dg hs.le (by linarith))).2
  have d2 := (abs_le.mp (dg (by linarith : 1 ≤ shift σ) hs2)).1
  rw [Real.log_div hp.ne' (by norm_num)] at d1 d2
  have hk : σ/t^2 + (σ-1)/t^2 ≤ 1.4/t^2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have he : 1.4/t^2 + (18/t^2)/2 + 0.4472*(18/t^2)/2 ≤ 15/t^2 := by
    field_simp
    norm_num
  unfold arch
  linarith only [d1,d2,KU (by linarith : 0 ≤ σ),KU (by linarith : 0 ≤ σ-1),
    KN (by linarith : 0 ≤ shift σ), KN (by linarith : 0 ≤ shift σ-1), hk, he]

private theorem freq_sum {σ : ℝ} (hs : 1 < σ) (hs' : σ ≤ 1.2)
    (ρ : XiZero) (hr : 1/2 < (ρ:ℂ).re) (ht : 4 ≤ (ρ:ℂ).im) :
    0 ≤ 2.466/(σ-1) - 4.2028/(σ-(ρ:ℂ).re) +
      2.21993424 * (Real.log (ρ:ℂ).im - 1.25) + 120.474/(ρ:ℂ).im^2 := by
  let t := (ρ:ℂ).im
  have ht0 : 0 < t := by dsimp [t]; linarith
  have h (k : ℝ) (hk : 1 ≤ k) :
      D σ (k*t) ≤ -diffXi σ (k*t) +
        0.2764 * (Real.log t + Real.log k - Real.log 2 - Real.log Real.pi) + 15/t^2 := by
    have hkt : t ≤ k*t := le_mul_of_one_le_left ht0.le hk
    have hB := arch_freq_le hs hs' (show 4 ≤ k*t from ht.trans hkt)
    rw [Real.log_mul (by linarith) ht0.ne'] at hB
    have he : 15/(k*t)^2 ≤ 15/t^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ht0.le hkt 2)
    rw [decompose hs]
    linarith
  have h1 := h 1 (by norm_num)
  simp only [one_mul,Real.log_one,add_zero] at h1
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  rw [Real.log_four_eq] at h4
  have h0 := arch_zero_le hs hs'
  have hz := dirichlet_nonneg hs t
  have he0 := decompose hs 0
  have hx1 := diffXi_at_zero hs ρ hr
  change 1/(σ-(ρ:ℂ).re) ≤ diffXi σ t at hx1
  change 0 ≤ 2.466/(σ-1) - 4.2028/(σ-(ρ:ℂ).re) +
    2.21993424 * (Real.log t - 1.25) + 120.474/t^2
  simp only [div_eq_mul_inv] at h0 hx1 h1 h2 h3 h4 ⊢
  linarith only [hz,h0,he0,h1,h2,h3,h4,hx1,diffXi_nonneg hs 0,diffXi_nonneg hs (2*t),
    diffXi_nonneg hs (3*t), diffXi_nonneg hs (4*t), Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_three_lt_d9, SchoenfeldRH.Large.log_pi_gt]

end Stechkin

namespace Stechkin

open Complex SchoenfeldRH
open scoped ComplexConjugate

private theorem log_ten_bounds : 2.3 < Real.log 10 ∧ Real.log 10 < 2.31 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9,
    Real.log_five_lt_d9, Real.log_five_gt_d9]

private theorem log_hundred : Real.log 100 = 2 * Real.log 10 := by
  rw [show (100:ℝ) = 10^2 by norm_num, Real.log_pow]
  norm_num

private theorem low_region (ρ : XiZero) (ht : 4 ≤ (ρ:ℂ).im) (h100 : (ρ:ℂ).im ≤ 100) :
    (ρ:ℂ).re ≤ 1 - 1/(9.68 * Real.log 100) := by
  let t := (ρ:ℂ).im
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hg : 1/(9.68 * Real.log 100) ≤ 0.023 := by
    rw [log_hundred]
    have H := log_ten_bounds.1
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [H]
  by_contra! hf
  have hr : 0.977 < (ρ:ℂ).re := by linarith
  have h := freq_sum (σ:=1.075) (by norm_num) (by norm_num) ρ (by linarith) ht
  have hd : 4.2028/0.098 ≤ 4.2028/(1.075-(ρ:ℂ).re) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith [(riemannXi_zero_re_mem ρ.prop).2])
    linarith only [hr]
  change 0 ≤ _ - _ + 2.21993424 * (Real.log t - 1.25) + 120.474/t^2 at h
  by_cases hsmall : t ≤ 10
  · have hl := (Real.log_le_log ht0 hsmall).trans log_ten_bounds.2.le
    have htail : 120.474/t^2 ≤ 120.474/4^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 2)
    linarith only [hd,h,hl,htail]
  · have hl := Real.log_le_log ht0 h100
    change Real.log t ≤ _ at hl
    rw [log_hundred] at hl
    have htail : 120.474/t^2 ≤ 120.474/10^2 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hsmall) 2)
    linarith only [hd,h,hl,log_ten_bounds.2,htail]

private theorem high_region (ρ : XiZero) (ht : 100 ≤ (ρ:ℂ).im) :
    (ρ:ℂ).re ≤ 1 - 1/(9.68 * (Real.log (ρ:ℂ).im - 1.25)) := by
  let t := (ρ:ℂ).im
  let L := Real.log t - 1.25
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 100) ht
  rw [log_hundred] at hlog
  have hL : 3 < L := by dsimp [L,t]; linarith only [hlog,log_ten_bounds.1]
  have hp : 0 < L := by linarith
  let σ := 1 + 0.34/L
  have hs : 1 < σ := lt_add_of_pos_right _ (div_pos (by norm_num) hp)
  have hs' : σ ≤ 1.2 := by
    have : 0.34/L ≤ 0.2 := (div_le_iff₀ hp).mpr (by linarith)
    dsimp [σ]; linarith
  change (ρ:ℂ).re ≤ 1 - 1/(9.68*L)
  by_contra! hf
  have hgap : 1/(9.68*L) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := freq_sum hs hs' ρ (by linarith) (by linarith)
  have hd : (4.2028/(0.34+1/9.68))*L ≤ 4.2028/(σ-(ρ:ℂ).re) := by
    calc
      _ = 4.2028 / ((0.34+1/9.68)/L) := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith [(riemannXi_zero_re_mem ρ.prop).2])
        have he : (0.34+1/9.68)/L = 0.34/L + 1/(9.68*L) := by field_simp
        rw [he]
        dsimp [σ]
        linarith only [hf]
  have he : 2.466/(σ-1) = (2.466/0.34)*L := by dsimp [σ]; rw [add_sub_cancel_left]; field_simp
  have htail : 120.474/t^2 ≤ 120.474/100^2 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 2)
  change 0 ≤ _ - _ + 2.21993424 * L + 120.474/t^2 at h
  rw [he] at h
  linarith only [hL,h,hd,htail]

theorem xi_region (ρ : XiZero) :
    (100 ≤ |(ρ:ℂ).im| → (ρ:ℂ).re ≤ 1 - 1/(9.68*(Real.log |(ρ:ℂ).im|-1.25))) ∧
    (|(ρ:ℂ).im| ≤ 100 → (ρ:ℂ).re ≤ 1 - 1/(9.68*Real.log 100)) := by
  obtain ⟨z, hr, ht⟩ : ∃ z : XiZero, (z:ℂ).re = (ρ:ℂ).re ∧ (z:ℂ).im = |(ρ:ℂ).im| := by
    rcases le_or_gt 0 (ρ:ℂ).im with h | h
    · exact ⟨ρ,rfl,(abs_of_nonneg h).symm⟩
    · exact ⟨⟨conj (ρ:ℂ), by simp [xi_conj,ρ.prop]⟩,rfl,(abs_of_neg h).symm⟩
  constructor
  · intro h
    simpa only [hr,ht] using high_region z (ht.symm ▸ h)
  · intro h
    have H := (height_gt_four ρ).le
    simpa only [hr] using low_region z (ht.symm ▸ H) (ht.symm ▸ h)

end Stechkin

open Complex in
theorem explicit_zero_free_region {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    (100 ≤ |ρ.im| → ρ.re ≤ 1 - 1/(9.68*(Real.log |ρ.im|-1.25))) ∧
    (|ρ.im| ≤ 100 → ρ.re ≤ 1 - 1/(9.68*Real.log 100)) := by
  have H := (TernaryGoldbach.Explicit.xiF_eq_zero_iff h0 h1).mpr hz
  exact Stechkin.xi_region ⟨ρ, by change TernaryGoldbach.Explicit.xiF ρ / 2 = 0; rw [H,zero_div]⟩

namespace ThetaTail

open Finset Conjectures.Goldbach

noncomputable def psiOne (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (x-(n:ℝ))*ArithmeticFunction.vonMangoldt n

noncomputable def zeroTerm (x : ℝ) (ρ : ℂ) : ℂ :=
  (analyticOrderNatAt riemannZeta ρ : ℂ) * (x:ℂ)^(ρ+1) / (ρ*(ρ+1))

theorem common_truncation {T : ℝ} (hT : 3 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ riemannZeta ρ = 0) ∧
      ∀ y : ℝ, 2 ≤ y →
        ‖(psiOne y : ℂ) - (((y^2/2:ℝ):ℂ) - ∑ ρ ∈ Z, zeroTerm y ρ)‖ ≤
          2*y^2*(Real.log T+5)/T+4*y := by
  obtain ⟨Z,hZ,-⟩ := ZetaTruncatedExplicitPsi 2 T le_rfl hT
  refine ⟨Z,hZ,?_⟩
  intro y hy
  obtain ⟨Y,hY,hE⟩ := ZetaTruncatedExplicitPsi y T hy hT
  have he : Y = Z := Finset.ext fun ρ => (hY ρ).trans (hZ ρ).symm
  subst Y
  exact hE

noncomputable def countMain (t : ℝ) :=
  t/(2*Real.pi) * Real.log (t/(2*Real.pi*Real.exp 1)) + 7/8

theorem shell_count {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∃ S : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ S ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ a < ρ.im ∧ ρ.im ≤ b ∧ riemannZeta ρ = 0) ∧
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        countMain b - countMain a + 0.2*(Real.log a + Real.log b) + 10 := by
  classical
  obtain ⟨A,hA,hlo⟩ := ZetaZeroCountExplicit a ha
  obtain ⟨B,hB,hhi⟩ := ZetaZeroCountExplicit b (ha.trans hab)
  have hAB : A ⊆ B := by
    intro ρ h
    obtain ⟨h0,h1,hi,ht,hz⟩ := (hA _).mp h
    exact (hB _).mpr ⟨h0,h1,hi,ht.trans hab,hz⟩
  refine ⟨B \ A,?_,?_⟩
  · intro ρ
    rw [mem_sdiff,hA,hB]
    constructor
    · rintro ⟨⟨h0,h1,hi,ht,hz⟩,hn⟩
      refine ⟨h0,h1,lt_of_not_ge (fun h => hn ⟨h0,h1,hi,h,hz⟩),ht,hz⟩
    · rintro ⟨h0,h1,hi,ht,hz⟩
      exact ⟨⟨h0,h1,by linarith,ht,hz⟩,fun h => hi.not_ge h.2.2.2.1⟩
  · have H := Finset.sum_sdiff hAB (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))
    have hlo' := (abs_le.mp hlo).1
    have hhi' := (abs_le.mp hhi).2
    push_cast at hlo' hhi'
    unfold countMain
    linarith only [hlo',hhi',H]

theorem theta_of_psi {x : ℝ} (hx : 2 < x) (hL : 6000 ≤ Real.log x)
    (hψ : |Chebyshev.psi x - x| ≤ 8.75e-7*x/Real.log x) :
    |Chebyshev.theta x - x| ≤ 9e-7*x/Real.log x := by
  let L := Real.log x
  have hL' : 6000 ≤ L := hL
  have hp : 0 < L := by linarith
  have hx' : 0 < x := by linarith
  have hsq : Real.sqrt x = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx']
    congr 1
    dsimp [L]; ring
  have hroot : x^(1/3:ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6000) hL' 4
  have h6 := Real.pow_div_factorial_le_exp (L/2) (by positivity) 6
  norm_num [Nat.factorial] at h6
  have hcoeff : 3 ≤ 25e-9 * L^4 / 46080 := by linarith only [h4]
  have hnum : 3*L^2 ≤ 25e-9 * Real.sqrt x := by
    rw [hsq]
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg L),h6]
  have hθ := ExplicitPsiSubTheta_aux.bound hx.le
  have hlog : Real.log 4 ≤ L := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  have hsmall : (Chebyshev.psi x - Chebyshev.theta x)*L ≤ 25e-9*x := by
    have hstep : Chebyshev.psi x - Chebyshev.theta x ≤ 3*Real.sqrt x*L := by
      linarith only [hθ.2, mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg x),
        mul_le_mul_of_nonneg_right hroot hp.le,
        show Real.log x = L from rfl]
    have hs := Real.mul_self_sqrt hx'.le
    nlinarith only [mul_le_mul_of_nonneg_right hstep hp.le,
      mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg x), hs]
  have hl := (abs_le.mp hψ).1
  have hu := (abs_le.mp hψ).2
  change -(8.75e-7*x/L) ≤ _ at hl
  change _ ≤ 8.75e-7*x/L at hu
  change |Chebyshev.theta x - x| ≤ 9e-7*x/L
  rw [abs_le, neg_le, neg_sub, le_div_iff₀ hp, le_div_iff₀ hp]
  rw [neg_le, neg_sub, le_div_iff₀ hp] at hl
  rw [le_div_iff₀ hp] at hu
  constructor <;> nlinarith only [hl,hu,hsmall,mul_nonneg hθ.1 hp.le,hx']

end ThetaTail

namespace ThetaTail

open Complex Set

noncomputable def zeroPrimitive (ρ : ℂ) (y : ℝ) : ℂ :=
  (y:ℂ)^((ρ+1)+1) / ((ρ+1)+1) / (ρ+1) / ρ

theorem second_difference_kernel {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {ρ : ℂ}
    (hβ : 0 < ρ.re) (hγ : ρ.im ≠ 0) :
    ‖zeroPrimitive ρ (x+h+h) - zeroPrimitive ρ (x+h) -
      (zeroPrimitive ρ (x+h) - zeroPrimitive ρ x)‖ / h^2 ≤
      min ((x+h+h)^ρ.re / |ρ.im|)
        (4*(x+h+h)^(ρ.re+2) / (h^2*|ρ.im|^3)) := by
  let F := zeroPrimitive ρ
  let G (u : ℝ) := (u:ℂ)^(ρ+1)/(ρ+1)/ρ
  let dG (u : ℝ) := (u:ℂ)^ρ/ρ
  have hnr : ρ ≠ -1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hns : ρ+1 ≠ -1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hF {u : ℝ} (hu : 0 < u) : HasDerivAt F (G u) u :=
    ((hasDerivAt_ofReal_cpow_const' hu.ne' hns).div_const (ρ+1)).div_const ρ
  have hG {u : ℝ} (hu : 0 < u) : HasDerivAt G (dG u) u :=
    (hasDerivAt_ofReal_cpow_const' hu.ne' hnr).div_const ρ
  have him := abs_pos.mpr hγ
  let M := (x+h+h)^ρ.re/|ρ.im|
  have hdG {u : ℝ} (hu : 0 < u) (he : u ≤ x+h+h) : ‖dG u‖ ≤ M := by
    dsimp [dG,M]
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hu]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow hu.le he hβ.le) him (abs_im_le_norm ρ)
  have hsub {u : ℝ} (hu : x ≤ u) (he : u ≤ x+h) : ‖G (u+h) - G u‖ ≤ M*h := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (f' := dG)
      (a:=u) (b:=u+h) (C:=M) (fun y hy => (hG (hx.trans_le (hu.trans hy.1))).hasDerivWithinAt)
      (fun y hy => hdG (hx.trans_le (hu.trans hy.1)) (by linarith [hy.2])) (u+h)
      ⟨by linarith,le_rfl⟩
    simpa only [add_sub_cancel_left] using H
  let diff (u : ℝ) := F (u+h) - F u
  have hdiff {u : ℝ} (hu : x ≤ u) : HasDerivAt diff (G (u+h)-G u) u := by
    have A : HasDerivAt (fun y => F (y+h)) (G (u+h)) u :=
      (hF (u:=u+h) (by linarith)).comp_add_const u h
    exact A.sub (hF (hx.trans_le hu))
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (f:=diff) (f':=fun u => G (u+h)-G u)
    (a:=x) (b:=x+h) (C:=M*h) (fun u hu => (hdiff hu.1).hasDerivWithinAt)
    (fun u hu => hsub hu.1 hu.2.le) (x+h) ⟨by linarith,le_rfl⟩
  rw [add_sub_cancel_left] at H
  apply le_min
  · rw [div_le_iff₀ (by positivity)]
    change ‖diff (x+h) - diff x‖ ≤ M*h^2
    linarith only [H,show M*h^2 = M*h*h by ring]
  · let B := (x+h+h)^(ρ.re+2) / |ρ.im|^3
    have hN {u : ℝ} (hu : 0 < u) (he : u ≤ x+h+h) : ‖F u‖ ≤ B := by
      have hA : |ρ.im| ≤ ‖ρ+1‖ := by simpa using abs_im_le_norm (ρ+1)
      have hB : |ρ.im| ≤ ‖ρ+1+1‖ := by simpa using abs_im_le_norm (ρ+1+1)
      dsimp [F,zeroPrimitive,B]
      rw [norm_div,norm_div,norm_div,norm_cpow_eq_rpow_re_of_pos hu]
      simp only [Complex.add_re, Complex.one_re]
      rw [show ρ.re + 1 + 1 = ρ.re + 2 by ring, div_div, div_div]
      apply div_le_div₀ (by positivity) (Real.rpow_le_rpow hu.le he (by linarith)) (by positivity)
      calc |ρ.im|^3 = |ρ.im| * |ρ.im| * |ρ.im| := by ring
        _ ≤ ‖ρ + 1 + 1‖ * ‖ρ + 1‖ * ‖ρ‖ := by
          gcongr
          exact abs_im_le_norm _
        _ = ‖ρ + 1 + 1‖ * (‖ρ + 1‖ * ‖ρ‖) := by ring
    have h1 := hN (u:=x) hx (by linarith)
    have h2 := hN (u:=x+h) (by linarith) (by linarith)
    have h3 := hN (u:=x+h+h) (by linarith) le_rfl
    have hterm : ‖diff (x+h)-diff x‖ ≤ 4*B := by
      dsimp [diff]
      linarith only [norm_sub_le (F (x+h+h)-F (x+h)) (F (x+h)-F x),
        norm_sub_le (F (x+h+h)) (F (x+h)),norm_sub_le (F (x+h)) (F x),h1,h2,h3]
    calc _ ≤ 4*B/h^2 := div_le_div_of_nonneg_right hterm (sq_nonneg h)
      _ = _ := by dsimp [B]; ring

theorem scaled_exp_le {q l : ℝ} (hq : 3 ≤ q) (hl : 1 ≤ l) :
    l^3 * Real.exp (-q*l) ≤ Real.exp (-q) := by
  have hp : 0 < l := by linarith
  conv_lhs => lhs; rw [← Real.exp_log hp, ← Real.exp_nat_mul]
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith only [Real.log_le_sub_one_of_pos hp, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hl)]

theorem scaled_exp_tail {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    l^3 * Real.exp (-q*l) ≤ 6/q^3 := by
  have H := Real.pow_div_factorial_le_exp (q*l) (mul_nonneg hq.le hl) 3
  norm_num [Nat.factorial] at H
  rw [neg_mul,Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith only [H]

end ThetaTail

namespace ThetaTail

open Finset Conjectures.Goldbach

private theorem psiOne_on {y b : ℝ} (hb : y ≤ b) :
    psiOne y = ∑ n ∈ Icc 1 ⌊b⌋₊, max (y-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n := by
  let A := Icc 1 ⌊y⌋₊
  let B := Icc 1 ⌊b⌋₊
  have hsub : A ⊆ B := Icc_subset_Icc le_rfl (Nat.floor_mono hb)
  unfold psiOne
  calc
    _ = ∑ n ∈ A, max (y-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn1,hny⟩ := mem_Icc.mp hn
      rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff' (by omega)).mp hny))]
    _ = _ := by
      apply sum_subset hsub
      intro n hn hna
      have h1 := (mem_Icc.mp hn).1
      have hn' : ⌊y⌋₊ < n := lt_of_not_ge (fun h => hna (mem_Icc.mpr ⟨h1,h⟩))
      rw [max_eq_right (sub_nonpos.mpr (Nat.lt_of_floor_lt hn').le),zero_mul]

private theorem psiOne_integrable (a b : ℝ) : IntervalIntegrable psiOne MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.congr (f := fun z : ℝ => ∑ n ∈ Icc 1 ⌊max a b⌋₊,
    max (z-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n)
  · classical
    refine Finset.induction_on (Icc 1 ⌊max a b⌋₊) (by simpa using continuousOn_const) ?_
    intro n s hns ih
    have hc : ContinuousOn (fun z : ℝ => max (z - (n : ℝ)) 0 * ArithmeticFunction.vonMangoldt n) (Set.uIcc a b) :=
      (((continuous_id.sub continuous_const).max continuous_const).mul continuous_const).continuousOn
    exact (hc.add ih).congr fun z _ => by simp only [Finset.sum_insert hns, Pi.add_apply]
  · intro z hz
    exact psiOne_on hz.2

theorem psiOne_secant {a b : ℝ} (hab : a ≤ b) :
    (b-a)*Chebyshev.psi a ≤ psiOne b - psiOne a ∧
    psiOne b - psiOne a ≤ (b-a)*Chebyshev.psi b := by
  let A := Icc 1 ⌊a⌋₊
  let B := Icc 1 ⌊b⌋₊
  have hsub : A ⊆ B := Icc_subset_Icc le_rfl (Nat.floor_mono hab)
  let f (n : ℕ) := ((b-(n:ℝ)) - max (a-(n:ℝ)) 0)*ArithmeticFunction.vonMangoldt n
  have hd : psiOne b - psiOne a = ∑ n ∈ B, f n := by
    rw [psiOne_on (y:=a) hab,psiOne, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => (sub_mul _ _ _).symm
  have hA : ∑ n ∈ A, f n = (b-a)*Chebyshev.psi a := by
    rw [← ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev, mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    dsimp [f]
    rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff' (by omega)).mp h2))]
    ring
  rw [hd,← hA]
  constructor
  · apply sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hbn := (Nat.le_floor_iff' (by omega)).mp h2
    exact mul_nonneg (sub_nonneg.mpr (max_le (by linarith) (by linarith)))
      ArithmeticFunction.vonMangoldt_nonneg
  · rw [← ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,mul_sum]
    apply sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
    linarith only [le_max_left (a-(n:ℝ)) 0]

noncomputable def smoothedPsi (x h : ℝ) :=
  ((∫ u in (x+h)..(x+h+h), psiOne u) - ∫ u in x..(x+h), psiOne u) / h^2

theorem smoothed_sandwich (x : ℝ) {h : ℝ} (hh : 0 < h) :
    Chebyshev.psi x ≤ smoothedPsi x h ∧ smoothedPsi x h ≤ Chebyshev.psi (x+h+h) := by
  have hab : x ≤ x+h := by linarith
  have hi := psiOne_integrable x (x+h)
  have hj : IntervalIntegrable (fun y => psiOne (y+h)) MeasureTheory.volume x (x+h) := by
    simpa only [add_sub_cancel_right] using (psiOne_integrable (x+h) (x+h+h)).comp_add_right h
  have hd := hj.sub hi
  have H (u : ℝ) (hu : u ∈ Set.Icc x (x+h)) :
      h*Chebyshev.psi x ≤ psiOne (u+h)-psiOne u ∧
      psiOne (u+h)-psiOne u ≤ h*Chebyshev.psi (x+h+h) := by
    have H := psiOne_secant (a:=u) (b:=u+h) (by linarith)
    rw [add_sub_cancel_left] at H
    exact ⟨(mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hu.1) hh.le).trans H.1,
      H.2.trans (mul_le_mul_of_nonneg_left (Chebyshev.psi_mono (by linarith [hu.2])) hh.le)⟩
  have lo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hd (fun u hu => (H u hu).1)
  have up := intervalIntegral.integral_mono_on hab hd intervalIntegrable_const (fun u hu => (H u hu).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    intervalIntegral.integral_sub hj hi, intervalIntegral.integral_comp_add_right] at lo up
  unfold smoothedPsi
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [lo,up,show Chebyshev.psi x*h^2 = h*(h*Chebyshev.psi x) by ring,
    show Chebyshev.psi (x+h+h)*h^2 = h*(h*Chebyshev.psi (x+h+h)) by ring]

end ThetaTail


namespace ThetaTail

open Complex Finset Conjectures.Goldbach
open scoped ComplexConjugate

private theorem cpow_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℂ) :
    IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ w) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.congr (f := fun y : ℝ => Complex.exp (((Real.log y : ℝ) : ℂ) * w))
  · have hlog : ContinuousOn Real.log (Set.uIcc a b) :=
      Real.continuousOn_log.mono fun y hy => ne_of_gt (ha.trans_le (Set.uIcc_of_le hab ▸ hy).1)
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
  · intro y hy
    have hy0 : 0 < y := ha.trans_le (Set.uIcc_of_le hab ▸ hy).1
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'), Complex.ofReal_log hy0.le]

private theorem integral_zeroTerm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ : ℂ} (hβ : 0 < ρ.re) :
    ∫ y in a..b, zeroTerm y ρ =
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ b - zeroPrimitive ρ a) := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
  have hρ1 : ρ + 1 ≠ 0 := by
    intro he; have := congrArg Complex.re he; simp at this; linarith
  have hns : ρ + 1 ≠ -1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (analyticOrderNatAt riemannZeta ρ : ℂ) * zeroPrimitive ρ t)
        (zeroTerm y ρ) y := by
    intro y hy
    have hy0 : 0 < y := ha.trans_le (Set.uIcc_of_le hab ▸ hy).1
    have h1 : HasDerivAt (zeroPrimitive ρ) ((y : ℂ) ^ (ρ + 1) / (ρ + 1) / ρ) y :=
      ((hasDerivAt_ofReal_cpow_const' hy0.ne' hns).div_const (ρ + 1)).div_const ρ
    have h2 := h1.const_mul (analyticOrderNatAt riemannZeta ρ : ℂ)
    have hval : (analyticOrderNatAt riemannZeta ρ : ℂ) * ((y : ℂ) ^ (ρ + 1) / (ρ + 1) / ρ) =
        zeroTerm y ρ := by
      unfold zeroTerm; field_simp [hρ0, hρ1]
    rwa [hval] at h2
  have hint : IntervalIntegrable (fun y : ℝ => zeroTerm y ρ) MeasureTheory.volume a b := by
    unfold zeroTerm
    simpa only [mul_div_assoc] using
      ((cpow_integrable ha hab (ρ + 1)).div_const (ρ * (ρ + 1))).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_sub]

private theorem integral_quad {a b : ℝ} :
    ∫ y in a..b, ((y ^ 2 / 2 : ℝ) : ℂ) = (((b ^ 3 - a ^ 3) / 6 : ℝ) : ℂ) := by
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => ((t ^ 3 / 6 : ℝ) : ℂ)) ((y ^ 2 / 2 : ℝ) : ℂ) y := by
    intro y _
    have hr : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (y ^ 2 / 2) y := by
      have h1 := (hasDerivAt_pow 3 y).div_const (6 : ℝ)
      convert h1 using 1
      ring
    exact hr.ofReal_comp
  have hint : IntervalIntegrable (fun y : ℝ => ((y ^ 2 / 2 : ℝ) : ℂ)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  ring

theorem smoothed_explicit_bound {x h T : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (hT : 3 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ riemannZeta ρ = 0) ∧
      |smoothedPsi x h - (x + h)| ≤
        2 * (2 * (x + h + h) ^ 2 * (Real.log T + 5) / T + 4 * (x + h + h)) / h +
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          min ((x + h + h) ^ ρ.re / |ρ.im|)
            (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) := by
  obtain ⟨Z, hZ, hE⟩ := common_truncation hT
  refine ⟨Z, hZ, ?_⟩
  let err (y : ℝ) : ℂ := (psiOne y : ℂ) - (((y ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, zeroTerm y ρ)
  let M : ℝ := 2 * (x + h + h) ^ 2 * (Real.log T + 5) / T + 4 * (x + h + h)
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T + 5 := by
    have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    linarith
  have hEM : ∀ y : ℝ, 2 ≤ y → y ≤ x + h + h → ‖err y‖ ≤ M := by
    intro y hy hy'
    refine (hE y hy).trans ?_
    dsimp [M]
    have hsq : y ^ 2 ≤ (x + h + h) ^ 2 := pow_le_pow_left₀ (by linarith) hy' 2
    have h1 : 2 * y ^ 2 * (Real.log T + 5) / T ≤
        2 * (x + h + h) ^ 2 * (Real.log T + 5) / T := by
      gcongr
    linarith
  have hint_main (a b : ℝ) :
      IntervalIntegrable (fun y : ℝ => ((y ^ 2 / 2 : ℝ) : ℂ)) MeasureTheory.volume a b :=
    (Complex.continuous_ofReal.comp ((continuous_pow 2).div_const 2)).intervalIntegrable a b
  have hint_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun y : ℝ => ∑ ρ ∈ Z, zeroTerm y ρ) MeasureTheory.volume a b := by
    classical
    refine Finset.induction_on Z (by simp) ?_
    intro ρ s hρs ih
    have hρ : IntervalIntegrable (fun y : ℝ => zeroTerm y ρ) MeasureTheory.volume a b := by
      unfold zeroTerm
      simpa only [mul_div_assoc] using
        ((cpow_integrable ha hab (ρ + 1)).div_const (ρ * (ρ + 1))).const_mul _
    simpa only [Finset.sum_insert hρs] using hρ.add ih
  have hint_psi (a b : ℝ) :
      IntervalIntegrable (fun y : ℝ => (psiOne y : ℂ)) MeasureTheory.volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp (psiOne_integrable a b).1,
     Complex.ofRealCLM.integrable_comp (psiOne_integrable a b).2⟩
  have hint_err {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable err MeasureTheory.volume a b :=
    (hint_psi a b).sub ((hint_main a b).sub (hint_zero ha hab))
  have hsplit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ((∫ y in a..b, psiOne y : ℝ) : ℂ) =
        (((b ^ 3 - a ^ 3) / 6 : ℝ) : ℂ) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ b - zeroPrimitive ρ a) +
        ∫ y in a..b, err y := by
    have h1 : ∫ y in a..b, (psiOne y : ℂ) = ((∫ y in a..b, psiOne y : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.intervalIntegral_comp_comm (psiOne_integrable a b)
    have h2 : ∫ y in a..b, (psiOne y : ℂ) =
        (∫ y in a..b, ((y ^ 2 / 2 : ℝ) : ℂ)) -
        (∫ y in a..b, ∑ ρ ∈ Z, zeroTerm y ρ) +
        (∫ y in a..b, err y) := by
      have heq : (fun y : ℝ => (psiOne y : ℂ)) =
          fun y => (((y ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, zeroTerm y ρ) + err y := by
        funext y; dsimp [err]; ring
      rw [heq, intervalIntegral.integral_add ((hint_main a b).sub (hint_zero ha hab)) (hint_err ha hab),
        intervalIntegral.integral_sub (hint_main a b) (hint_zero ha hab)]
    rw [← h1, h2, integral_quad]
    have h3 : ∫ y in a..b, ∑ ρ ∈ Z, zeroTerm y ρ =
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ b - zeroPrimitive ρ a) := by
      classical
      have hsum_int : ∀ S : Finset ℂ, S ⊆ Z →
          ∫ y in a..b, ∑ ρ ∈ S, zeroTerm y ρ =
            ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ b - zeroPrimitive ρ a) := by
        intro S
        refine Finset.induction_on S (by intro _; simp) ?_
        intro ρ s hρs ih hsub
        have hρ_int : IntervalIntegrable (fun y : ℝ => zeroTerm y ρ) MeasureTheory.volume a b := by
          unfold zeroTerm
          simpa only [mul_div_assoc] using
            ((cpow_integrable ha hab (ρ + 1)).div_const (ρ * (ρ + 1))).const_mul _
        have hs_int : IntervalIntegrable (fun y : ℝ => ∑ w ∈ s, zeroTerm y w) MeasureTheory.volume a b := by
          refine Finset.induction_on s (by simp) ?_
          intro w t hwt iht
          have hw : IntervalIntegrable (fun y : ℝ => zeroTerm y w) MeasureTheory.volume a b := by
            unfold zeroTerm
            simpa only [mul_div_assoc] using
              ((cpow_integrable ha hab (w + 1)).div_const (w * (w + 1))).const_mul _
          simpa only [Finset.sum_insert hwt] using hw.add iht
        simp only [Finset.sum_insert hρs]
        rw [intervalIntegral.integral_add hρ_int hs_int,
          integral_zeroTerm ha hab ((hZ ρ).mp (hsub (Finset.mem_insert_self ρ s))).1,
          ih (fun w hw => hsub (Finset.mem_insert_of_mem hw))]
      exact hsum_int Z Finset.Subset.rfl
    rw [h3]
  have hI1 := hsplit (a := x) (b := x + h) (by linarith) (by linarith)
  have hI2 := hsplit (a := x + h) (b := x + h + h) (by linarith) (by linarith)
  have hE1 : ‖∫ y in x..(x + h), err y‖ ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h) (C := M)
      (f := err) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        exact hEM y (by linarith [hy.1]) (by linarith [hy.2]))
    simpa only [add_sub_cancel_left, abs_of_pos hh] using this
  have hE2 : ‖∫ y in (x + h)..(x + h + h), err y‖ ≤ M * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x + h) (b := x + h + h) (C := M)
      (f := err) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        exact hEM y (by linarith [hy.1]) (by linarith [hy.2]))
    simpa only [add_sub_cancel_left, abs_of_pos hh] using this
  have hdiff_eq : ((smoothedPsi x h - (x + h) : ℝ) : ℂ) =
      ((∫ y in (x + h)..(x + h + h), err y) - (∫ y in x..(x + h), err y) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x))) / ((h ^ 2 : ℝ) : ℂ) := by
    unfold smoothedPsi
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    push_cast
    rw [hI1, hI2]
    have hsum :
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h))) -
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)) =
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ _; ring
    field_simp [hhC]
    push_cast
    linear_combination -hsum
  have habs : |smoothedPsi x h - (x + h)| = ‖((smoothedPsi x h - (x + h) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdiff_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri : ‖(∫ y in (x + h)..(x + h + h), err y) - (∫ y in x..(x + h), err y) -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x))‖ ≤
      2 * (M * h) +
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        ‖zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
          (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)‖ := by
    have h1 := norm_sub_le ((∫ y in (x + h)..(x + h + h), err y) - (∫ y in x..(x + h), err y))
      (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
          (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)))
    have h2 := norm_sub_le (∫ y in (x + h)..(x + h + h), err y) (∫ y in x..(x + h), err y)
    have h3 : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x))‖ ≤
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          ‖zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro ρ _
      rw [norm_mul, Complex.norm_natCast]
    linarith
  calc _ ≤ (2 * (M * h) +
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          ‖zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
            (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)‖) / h ^ 2 :=
      div_le_div_of_nonneg_right htri (by positivity)
    _ = 2 * M / h + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (‖zeroPrimitive ρ (x + h + h) - zeroPrimitive ρ (x + h) -
          (zeroPrimitive ρ (x + h) - zeroPrimitive ρ x)‖ / h ^ 2) := by
      rw [add_div, Finset.sum_div]
      congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro ρ _; ring
    _ ≤ 2 * M / h + ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) := by
      gcongr with ρ hρ
      obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
      have hxi : riemannXi ρ = 0 := by
        have H := (TernaryGoldbach.Explicit.xiF_eq_zero_iff h0 h1).mpr hz
        change TernaryGoldbach.Explicit.xiF ρ / 2 = 0
        rw [H, zero_div]
      have h4 : 4 < |ρ.im| := Stechkin.height_gt_four ⟨ρ, hxi⟩
      have hγ : ρ.im ≠ 0 := by
        intro he; rw [he, abs_zero] at h4; linarith
      exact second_difference_kernel (by linarith) hh h0 hγ

private theorem zeta_height_gt_four {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : 4 < |ρ.im| := by
  have H := (TernaryGoldbach.Explicit.xiF_eq_zero_iff h0 h1).mpr hz
  exact Stechkin.height_gt_four ⟨ρ, by change TernaryGoldbach.Explicit.xiF ρ / 2 = 0; rw [H, zero_div]⟩

private theorem analyticAt_conj_comp_conj {g : ℂ → ℂ} {ρ : ℂ} (hg : AnalyticAt ℂ g ρ) :
    AnalyticAt ℂ (fun w => conj (g (conj w))) (conj ρ) := by
  obtain ⟨r, hr, hdiff⟩ := hg.eventually_analyticAt.exists_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hr
  have hdon : DifferentiableOn ℂ (fun w => conj (g (conj w))) (Metric.ball (conj ρ) ε) := by
    intro w hw
    have hcw : conj w ∈ Metric.ball ρ ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rw [show conj w - ρ = conj (w - conj ρ) by simp, Complex.norm_conj]
      exact hw
    have hdg : DifferentiableAt ℂ g (conj w) := (hdiff (conj w) (hball hcw)).differentiableAt
    have hd : HasDerivAt (fun z => conj (g (conj z))) (conj (deriv g (conj w))) w := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 := hasDerivAt_iff_tendsto_slope.mp hdg.hasDerivAt
      have hcont : Filter.Tendsto (fun z : ℂ => conj z) (nhdsWithin w {w}ᶜ) (nhdsWithin (conj w) {conj w}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
        exact fun h => hz (by simpa using congrArg conj h)
      have h2 := (Complex.continuous_conj.continuousAt.tendsto.comp (h1.comp hcont))
      simp only [Function.comp_def] at h2
      refine h2.congr (fun z => ?_)
      simp only [slope_def_field, map_sub, map_div₀, Complex.conj_conj]
    exact hd.differentiableAt.differentiableWithinAt
  exact hdon.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))

private theorem analyticOrderNatAt_zeta_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hne : ρ ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hne' : conj ρ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdon : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have ha : AnalyticAt ℂ riemannZeta ρ := hdon.analyticAt (isOpen_ne.mem_nhds hne)
  have ha' : AnalyticAt ℂ riemannZeta (conj ρ) := hdon.analyticAt (isOpen_ne.mem_nhds hne')
  have hnt : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hz : riemannZeta =ᶠ[nhds ρ] 0 := analyticOrderAt_eq_top.mp htop
    have hopen0 : {w : ℂ | 0 < w.re} ∈ nhds ρ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < ρ.re from h0)
    have hopen1 : {w : ℂ | w.re < 1} ∈ nhds ρ :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show ρ.re < (1 : ℝ) from h1)
    have hxi : riemannXi =ᶠ[nhds ρ] 0 := by
      filter_upwards [hz, hopen0, hopen1] with w hw hw0 hw1
      have H := (TernaryGoldbach.Explicit.xiF_eq_zero_iff hw0 hw1).mpr hw
      change TernaryGoldbach.Explicit.xiF w / 2 = 0
      rw [H, zero_div]
    exact Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero
      differentiable_riemannXi riemannXi_nontrivial ρ
      (analyticOrderAt_eq_top.mpr hxi)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnt
  obtain ⟨g, hg, hgz, hfg⟩ := (ha.analyticOrderAt_eq_natCast (n := k)).mp hk.symm
  have hfg' : ∀ᶠ w in nhds (conj ρ), riemannZeta w = (w - conj ρ) ^ k • conj (g (conj w)) := by
    have hcont : Filter.Tendsto (fun w : ℂ => conj w) (nhds (conj ρ)) (nhds ρ) := by
      have h0' := (Complex.continuous_conj.continuousAt (x := conj ρ)).tendsto
      simpa only [Complex.conj_conj] using h0'
    filter_upwards [hcont hfg] with w hw
    have hconj := riemannZeta_conj (conj w)
    rw [Complex.conj_conj] at hconj
    change riemannZeta (conj w) = (conj w - ρ) ^ k • g (conj w) at hw
    rw [hconj, hw, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]
  have hk' : analyticOrderAt riemannZeta (conj ρ) = k :=
    (ha'.analyticOrderAt_eq_natCast (n := k)).mpr
      ⟨fun w => conj (g (conj w)), analyticAt_conj_comp_conj hg, by simpa using hgz, hfg'⟩
  unfold analyticOrderNatAt
  rw [hk', ← hk]

private theorem sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
  have h1 : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ k ∈ Finset.range N, q ^ k = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ h1, mul_comm, hid]
  linarith [pow_nonneg hq0 N]

private theorem sum_mul_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) ^ 2 := by
  have h1 : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * q ^ k =
      (∑ k ∈ Finset.range N, q ^ k) - (N : ℝ) * q ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h2 := sum_geom_le hq0 hq1 N
  have h3 : 0 ≤ (N : ℝ) * q ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hq0 N)
  rw [le_div_iff₀ (sq_pos_of_pos h1)]
  have h4 : (1 - q) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * q ^ k ≤ 1 / (1 - q) := by
    linarith
  have h5 := (le_div_iff₀ h1).mp h4
  nlinarith only [h5]

private theorem countMain_sub_le {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    countMain b - countMain a ≤ (b - a) * (Real.log b - 1.8) / (2 * Real.pi) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have h2pi_gt : (6.283 : ℝ) < 2 * Real.pi := by linarith
  have hlog2pi : 1.8 < Real.log (2 * Real.pi) := by
    have h1 : Real.exp (1.8 : ℝ) < 6.283 := by
      have he : Real.exp 1 < 2.71829 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : (Real.exp (1.8 : ℝ)) ^ 5 = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp 1) ^ 9 < (2.71829 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hnum : (2.71829 : ℝ) ^ 9 < (6.283 : ℝ) ^ 5 := by norm_num
      by_contra! hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.283) hge 5
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (h1.trans h2pi_gt)
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt countMain (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    unfold countMain
    have h1 : HasDerivAt (fun u : ℝ => u / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const (2 * Real.pi)
    have h2 : HasDerivAt (fun u : ℝ => Real.log (u / (2 * Real.pi * Real.exp 1))) (1 / t) t := by
      have ha' := ((hasDerivAt_id' t).div_const (2 * Real.pi * Real.exp 1)).log (div_ne_zero ht0.ne' hc.ne')
      have hval : 1 / (2 * Real.pi * Real.exp 1) / (t / (2 * Real.pi * Real.exp 1)) = 1 / t := by
        field_simp [ht0.ne', hc.ne']
      rwa [hval] at ha'
    have h3 := (h1.mul h2).add_const (7 / 8 : ℝ)
    convert h3 using 1
    rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    field_simp [ht0.ne', Real.pi_ne_zero]
    ring
  have hbound : ∀ t ∈ Set.Icc a b,
      Real.log (t / (2 * Real.pi)) / (2 * Real.pi) ≤ (Real.log b - 1.8) / (2 * Real.pi) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    rw [Real.log_div ht0.ne' (by positivity)]
    have hlb : Real.log t ≤ Real.log b := Real.log_le_log ht0 ht.2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmv' := Convex.image_sub_le_mul_sub_of_deriv_le
    (convex_Icc a b) (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hbound t (interior_subset ht))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  calc countMain b - countMain a ≤ (Real.log b - 1.8) / (2 * Real.pi) * (b - a) := hmv'
    _ = (b - a) * (Real.log b - 1.8) / (2 * Real.pi) := by ring

-- Elementary exponential rational bounds from Real.exp_one_gt_d9 / Real.exp_one_lt_d9
private theorem exp_neg23_le : Real.exp (-23 : ℝ) ≤ (2.71828 : ℝ)⁻¹ ^ 23 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  rw [show (-23 : ℝ) = -((23 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) he.le) 23

private theorem exp_neg125_le : Real.exp (-1.25 : ℝ) ≤ 0.2866 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h1 : (Real.exp (1.25 : ℝ)) ^ 4 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (2.71828 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) ≤ (0.2866 : ℝ) ^ 4 * (2.71828 : ℝ) ^ 5 := by norm_num
  have h4 : (1 : ℝ) ≤ (0.2866 * Real.exp (1.25 : ℝ)) ^ 4 := by
    rw [mul_pow, h1]; nlinarith
  have h5 : (1 : ℝ) ≤ 0.2866 * Real.exp (1.25 : ℝ) := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    norm_num at this
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private theorem exp_01_le : Real.exp (0.1 : ℝ) ≤ 1.1052 := by
  have he : Real.exp 1 < 2.71829 := Real.exp_one_lt_d9.trans (by norm_num)
  have h1 : (Real.exp (0.1 : ℝ)) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.71829 : ℝ) ≤ (1.1052 : ℝ) ^ 10 := by norm_num
  by_contra! hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 10 ≠ 0)
  linarith

private theorem exp_012_le : Real.exp (0.12 : ℝ) ≤ 1.1275 := by
  have he : Real.exp 1 < 2.71829 := Real.exp_one_lt_d9.trans (by norm_num)
  have h1 : (Real.exp (0.12 : ℝ)) ^ 25 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h3 : (2.71829 : ℝ) ^ 3 ≤ (1.1275 : ℝ) ^ 25 := by norm_num
  by_contra! hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 25 ≠ 0)
  linarith

private theorem exp_neg008_le : Real.exp (-0.08 : ℝ) ≤ 0.9232 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h1 : (Real.exp (0.08 : ℝ)) ^ 25 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (2.71828 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) ≤ (0.9232 : ℝ) ^ 25 * (2.71828 : ℝ) ^ 2 := by norm_num
  have h4 : (1 : ℝ) ≤ (0.9232 * Real.exp (0.08 : ℝ)) ^ 25 := by
    rw [mul_pow, h1]; nlinarith
  have h5 : (1 : ℝ) ≤ 0.9232 * Real.exp (0.08 : ℝ) := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 25 ≠ 0)
    norm_num at this
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private theorem exp_neg2694_le : Real.exp (-26.94 : ℝ) ≤ (2.71828 : ℝ)⁻¹ ^ 27 * 1.062 := by
  have he_lo : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.71829 := Real.exp_one_lt_d9.trans (by norm_num)
  have h27 : Real.exp (-27 : ℝ) ≤ (2.71828 : ℝ)⁻¹ ^ 27 := by
    rw [show (-27 : ℝ) = -((27 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) he_lo.le) 27
  have h006 : Real.exp (0.06 : ℝ) ≤ 1.062 := by
    have h1 : (Real.exp (0.06 : ℝ)) ^ 50 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
    have h3 : (2.71829 : ℝ) ^ 3 ≤ (1.062 : ℝ) ^ 50 := by norm_num
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 50 ≠ 0)
    linarith
  rw [show (-26.94 : ℝ) = -27 + 0.06 by norm_num, Real.exp_add]
  exact mul_le_mul h27 h006 (Real.exp_pos _).le (by positivity)

private theorem exp_eleven_gt : (2.71828 : ℝ) ^ 11 ≤ Real.exp 11 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) he.le 11

private theorem log_hundred_bounds : 3 < Real.log 100 ∧ Real.log 100 < 5 := by
  have h : Real.log 100 = 2 * (Real.log 2 + Real.log 5) := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow, Real.log_ten_eq]
    push_cast
    ring
  rw [h]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9]

private theorem exp_24_ge : (1e8 : ℝ) ≤ Real.exp 24 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h2 : (1e8 : ℝ) ≤ (2.71828 : ℝ) ^ 24 := by norm_num
  have h3 : (2.71828 : ℝ) ^ 24 ≤ Real.exp 24 := by
    rw [show (24 : ℝ) = (24 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he.le 24
  exact h2.trans h3

private theorem sum_biUnion_le_aux {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (g : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.biUnion g, f b ≤ ∑ a ∈ S, ∑ b ∈ g a, f b := by
  refine Finset.induction_on S (by simp) ?_
  intro a s has ih
  rw [Finset.biUnion_insert, Finset.sum_insert has]
  have h1 : ∑ b ∈ g a ∪ s.biUnion g, f b ≤ (∑ b ∈ g a, f b) + ∑ b ∈ s.biUnion g, f b := by
    rw [← Finset.sum_union_inter]
    have hnn : 0 ≤ ∑ b ∈ g a ∩ s.biUnion g, f b := Finset.sum_nonneg fun b _ => hf b
    linarith
  linarith

private theorem tail_trunc_bound {x y s L uH δ h logT T : ℝ}
    (hx0 : 0 < x) (hL : 6000 ≤ L) (hL_eq : L = Real.log x)
    (hs1 : 1 ≤ s) (hs2 : 6000 * s ^ 2 = L)
    (huH : uH = 1.25 + 23 * s) (hδ : δ = (9 / 5 : ℝ) * Real.exp (-uH))
    (hδ_le : δ ≤ 1e-8) (hh : h = δ * x)
    (hlogT : logT = 2 * uH + 10) (hT : T = Real.exp logT)
    (hy : 2 ≤ y) (hy_le : y + h + h ≤ x + h + h) :
    2 * (2 * (y + h + h) ^ 2 * (Real.log T + 5) / T + 4 * (y + h + h)) / h * L ≤ 2.0e-9 * x := by
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hh_pos : 0 < h := by rw [hh]; exact mul_pos hδ_pos hx0
  have hT_pos : 0 < T := by rw [hT]; exact Real.exp_pos _
  have hL0 : 0 < L := by linarith
  have hlogT_eq : Real.log T = logT := by rw [hT, Real.log_exp]
  have hy0 : 0 < y + h + h := by linarith
  have hx2_eq : x + h + h = (1 + 2 * δ) * x := by rw [hh]; ring
  have h12δ : 1 + 2 * δ ≤ 1.0001 := by linarith
  have hlin' : y + h + h ≤ 1.0001 * x := by
    calc y + h + h ≤ (1 + 2 * δ) * x := hx2_eq ▸ hy_le
      _ ≤ 1.0001 * x := mul_le_mul_of_nonneg_right h12δ hx0.le
  have hlin_δ : y + δ * x + δ * x ≤ 1.0001 * x := by rwa [hh] at hlin'
  have hlogT_le : Real.log T + 5 ≤ 64 * s := by
    rw [hlogT_eq, hlogT, huH]; linarith
  have hT_eq : δ * T = (9 / 5 : ℝ) * Real.exp (11.25 : ℝ) * Real.exp (23 * s) := by
    rw [hδ, hT, hlogT, huH, mul_assoc, ← Real.exp_add]
    rw [show -(1.25 + 23 * s) + (2 * (1.25 + 23 * s) + 10) = 11.25 + 23 * s by ring, Real.exp_add]
    ring
  have hexp11 : (2.71828 : ℝ) ^ 11 ≤ Real.exp (11.25 : ℝ) :=
    exp_eleven_gt.trans (Real.exp_le_exp.mpr (by norm_num))
  have hterm1 : 4 * (y + h + h) ^ 2 * (Real.log T + 5) / (T * h) * L ≤ 1.9e-9 * x := by
    have hlogpos : 0 < Real.log T + 5 := by rw [hlogT_eq, hlogT, huH]; linarith
    have h1 : 4 * (y + h + h) ^ 2 * (Real.log T + 5) / (T * h) * L ≤
        4 * ((1.0001 : ℝ) * x) ^ 2 * (64 * s) / (T * (δ * x)) * (6000 * s ^ 2) := by
      rw [← hs2, hh]; gcongr
    have h2 : 4 * ((1.0001 : ℝ) * x) ^ 2 * (64 * s) / (T * (δ * x)) * (6000 * s ^ 2) =
        (4 * 1.0001 ^ 2 * 64 * 6000 / ((9 / 5 : ℝ) * Real.exp 11.25)) *
          (s ^ 3 * Real.exp (-(23 * s))) * x := by
      have hTd : T * (δ * x) = (δ * T) * x := by ring
      rw [hTd, hT_eq, Real.exp_neg]
      field_simp [hx0.ne', (Real.exp_pos (11.25 : ℝ)).ne', (Real.exp_pos (23 * s)).ne']
    have hsc := scaled_exp_le (q := 23) (l := s) (by norm_num) hs1
    rw [show (-23 : ℝ) * s = -(23 * s) by ring] at hsc
    have h3 : 4 * 1.0001 ^ 2 * 64 * 6000 / ((9 / 5 : ℝ) * Real.exp 11.25) ≤
        4 * 1.0001 ^ 2 * 64 * 6000 / ((9 / 5 : ℝ) * (2.71828 : ℝ) ^ 11) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hexp11 (by norm_num))
    have h4 : (4 * 1.0001 ^ 2 * 64 * 6000 / ((9 / 5 : ℝ) * (2.71828 : ℝ) ^ 11)) *
        ((2.71828 : ℝ)⁻¹ ^ 23) ≤ 1.9e-9 := by norm_num
    have h5 := mul_le_mul h3 (hsc.trans exp_neg23_le) (by positivity) (by positivity)
    exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right (h5.trans h4) hx0.le)
  have hterm2 : 8 * (y + h + h) / h * L ≤ 0.1e-9 * x := by
    have h1 : 8 * (y + h + h) / h * L ≤ 8 * (1.0001 : ℝ) * L / δ := by
      calc 8 * (y + h + h) / h * L ≤ 8 * (1.0001 * x) / (δ * x) * L := by rw [hh]; gcongr
        _ = 8 * 1.0001 * L / δ := by field_simp [hx0.ne', hδ_pos.ne']
    have hx_exp : x = Real.exp L := by rw [hL_eq, Real.exp_log hx0]
    have h5L : 8 * (1.0001 : ℝ) * (5 / 9 : ℝ) * L ≤ 5 * L := by linarith
    have hLexp : 5 * L ≤ Real.exp (L / 2) := by
      have h2 := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 2
      norm_num [Nat.factorial] at h2
      nlinarith [hL]
    have huH_le : uH ≤ L / 4 := by
      rw [huH, ← hs2]
      nlinarith [hs1, sq_nonneg (s - 1)]
    have hq : (1e10 : ℝ) ≤ Real.exp (L / 4) := by
      have h1' : (1500 : ℝ) ≤ L / 4 := by linarith
      have h2 := Real.pow_div_factorial_le_exp (L / 4) (by positivity) 4
      norm_num [Nat.factorial] at h2
      have h4 : (1500 : ℝ) ^ 4 ≤ (L / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h1' 4
      nlinarith [h2, h4]
    have hprod : 5 * L * Real.exp uH ≤ 0.1e-9 * Real.exp L := by
      have he1 : Real.exp L = Real.exp (L / 2) * Real.exp (L / 4) * Real.exp (L / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1]
      have hu1 : Real.exp uH ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr huH_le
      have hnum : (1 : ℝ) ≤ 0.1e-9 * Real.exp (L / 4) := by linarith
      calc 5 * L * Real.exp uH ≤ Real.exp (L / 2) * Real.exp (L / 4) :=
            mul_le_mul hLexp hu1 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (L / 2) * Real.exp (L / 4) * 1 := by ring
        _ ≤ Real.exp (L / 2) * Real.exp (L / 4) * (0.1e-9 * Real.exp (L / 4)) := by gcongr
        _ = 0.1e-9 * (Real.exp (L / 2) * Real.exp (L / 4) * Real.exp (L / 4)) := by ring
    have hdiv : 8 * (1.0001 : ℝ) * L / δ = 8 * (1.0001 : ℝ) * (5 / 9 : ℝ) * L * Real.exp uH := by
      rw [hδ, Real.exp_neg]; field_simp [(Real.exp_pos uH).ne']
    have hL_ge_exp : 8 * (1.0001 : ℝ) * L / δ ≤ 0.1e-9 * x := by
      rw [hx_exp, hdiv]
      exact (mul_le_mul_of_nonneg_right h5L (Real.exp_pos uH).le).trans hprod
    exact h1.trans hL_ge_exp
  have hsplit_tr : 2 * (2 * (y + h + h) ^ 2 * (Real.log T + 5) / T + 4 * (y + h + h)) / h * L =
      4 * (y + h + h) ^ 2 * (Real.log T + 5) / (T * h) * L + 8 * (y + h + h) / h * L := by
    field_simp [hT_pos.ne', hh_pos.ne']
    ring
  rw [hsplit_tr]
  linarith [hterm1, hterm2]

private theorem tail_pow_le {x L δ h β : ℝ} (hx0 : 0 < x) (hL_eq : L = Real.log x)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1e-8) (hh : h = δ * x) (hβ1 : β < 1) :
    (x + h + h) ^ β ≤ 1.0001 * x * Real.exp (-L * (1 - β)) := by
  have hx2_eq : x + h + h = (1 + 2 * δ) * x := by rw [hh]; ring
  rw [hx2_eq, Real.mul_rpow (by positivity) hx0.le]
  have h1 : (1 + 2 * δ) ^ β ≤ 1.0001 := by
    calc (1 + 2 * δ) ^ β ≤ (1 + 2 * δ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1.le
      _ = 1 + 2 * δ := Real.rpow_one _
      _ ≤ 1.0001 := by linarith
  have h2 : x ^ β = x * Real.exp (-L * (1 - β)) := by
    rw [Real.rpow_def_of_pos hx0]
    conv_rhs => rw [← Real.exp_log hx0]
    rw [← Real.exp_add]
    congr 1; rw [hL_eq]; ring
  rw [h2]
  calc (1 + 2 * δ) ^ β * (x * Real.exp (-L * (1 - β)))
      ≤ 1.0001 * (x * Real.exp (-L * (1 - β))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1.0001 * x * Real.exp (-L * (1 - β)) := by ring

private theorem tail_zlow_bound {x L δ h : ℝ} (hx0 : 0 < x) (hL : 6000 ≤ L)
    (hL_eq : L = Real.log x) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1e-8) (hh : h = δ * x)
    (Zlow : Finset ℂ)
    (hZlow : ∀ ρ ∈ Zlow, 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ 100 ∧ riemannZeta ρ = 0) :
    2 * (∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))) * L ≤ 1e-9 * x := by
  have hL0 : 0 < L := by linarith
  obtain ⟨Z100, hZ100, hN100⟩ := ZetaZeroCountExplicit 100 (by norm_num)
  have hsub : Zlow ⊆ Z100 := fun ρ hρ => (hZ100 ρ).mpr (hZlow ρ hρ)
  have hcnt : (∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 40 := by
    have h1 : (∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (∑ ρ ∈ Z100, (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have h2 := (abs_le.mp hN100).2
    push_cast at h2
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have hlogq : Real.log (100 / (2 * Real.pi * Real.exp 1)) < 2 := by
      have : 100 / (2 * Real.pi * Real.exp 1) < Real.exp 2 := by
        have he : (2.71828 : ℝ) < Real.exp 1 := (by norm_num : (2.71828 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
        rw [div_lt_iff₀ (by positivity)]
        have he2 : (2.71828 : ℝ) ^ 2 < Real.exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have h2pi : (6.283 : ℝ) < 2 * Real.pi := by linarith
        have hprod : (2.71828 : ℝ) ^ 2 * (6.283 * 2.71828) < Real.exp 2 * (2 * Real.pi * Real.exp 1) := by
          gcongr
        have hnum : (100 : ℝ) < (2.71828 : ℝ) ^ 2 * (6.283 * 2.71828) := by norm_num
        linarith
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr this
    have hmain : (100 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi * Real.exp 1)) ≤ 32 := by
      have h100pi : 100 / (2 * Real.pi) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]; linarith [hpi]
      nlinarith [h100pi, hlogq, show (0 : ℝ) < 100 / (2 * Real.pi) by positivity]
    linarith [log_hundred_bounds.2]
  have hterm : ∀ ρ ∈ Zlow,
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (1.0001 * x * Real.exp (-0.02 * L) / 4) := by
    intro ρ hρ
    obtain ⟨h0, h1, him, hle, hz⟩ := hZlow ρ hρ
    have h4 := zeta_height_gt_four h0 h1 hz
    have hre := (explicit_zero_free_region h0 h1 hz).2 (by rw [abs_of_pos him]; exact hle)
    have hgap : 0.02 ≤ 1 - ρ.re := by
      have : 0.02 ≤ 1 / (9.68 * Real.log 100) := by
        rw [le_div_iff₀ (by linarith [log_hundred_bounds.1])]; linarith [log_hundred_bounds.2]
      linarith
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (min_le_left _ _).trans ?_
    have hpb := tail_pow_le hx0 hL_eq hδ_pos hδ_le hh h1
    have hexp : Real.exp (-L * (1 - ρ.re)) ≤ Real.exp (-0.02 * L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div₀ (by positivity) (hpb.trans (by gcongr)) (by norm_num) h4.le
  have hsum : ∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      40 * (1.0001 * x * Real.exp (-0.02 * L) / 4) := by
    calc _ ≤ ∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (1.0001 * x * Real.exp (-0.02 * L) / 4) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Zlow, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (1.0001 * x * Real.exp (-0.02 * L) / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ 40 * (1.0001 * x * Real.exp (-0.02 * L) / 4) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
  have hdecay : 20.002 * L * Real.exp (-0.02 * L) ≤ 1e-9 := by
    have h11 := Real.pow_div_factorial_le_exp (0.02 * L) (by positivity) 11
    norm_num [Nat.factorial] at h11
    have h11' : (1 / 50 * L) ^ 11 / 39916800 = (1 / 50 : ℝ) ^ 11 / 39916800 * L ^ 11 := by ring
    rw [h11'] at h11
    rw [show (-0.02 : ℝ) * L = -(1 / 50 * L) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hL10 : (6000 : ℝ) ^ 10 ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10
    have hL11 : (6000 : ℝ) ^ 10 * L ≤ L ^ 11 := by
      calc (6000 : ℝ) ^ 10 * L ≤ L ^ 10 * L := mul_le_mul_of_nonneg_right hL10 hL0.le
        _ = L ^ 11 := by ring
    have hnum : (20.002 : ℝ) ≤ 1e-9 * ((1 / 50 : ℝ) ^ 11 / 39916800 * (6000 : ℝ) ^ 10) := by norm_num
    nlinarith only [h11, hL11, hnum, hL0]
  calc _ ≤ 2 * (40 * (1.0001 * x * Real.exp (-0.02 * L) / 4)) * L := by gcongr
    _ = (20.002 * L * Real.exp (-0.02 * L)) * x := by ring
    _ ≤ 1e-9 * x := mul_le_mul_of_nonneg_right hdecay hx0.le

private theorem tail_zmid_bound {x s L uH H δ h : ℝ} (hx0 : 0 < x)
    (hL_eq : L = Real.log x) (hs1 : 1 ≤ s) (hs2 : 6000 * s ^ 2 = L)
    (huH : uH = 1.25 + 23 * s) (hH : H = Real.exp uH)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1e-8) (hh : h = δ * x)
    (Zmid : Finset ℂ)
    (hZmid : ∀ ρ ∈ Zmid, 0 < ρ.re ∧ ρ.re < 1 ∧ 100 < ρ.im ∧ ρ.im ≤ H ∧ riemannZeta ρ = 0) :
    2 * (∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))) * L ≤ 9.0e-8 * x := by
  have hL0 : 0 < L := by rw [← hs2]; positivity
  have huH_ge : 24.25 ≤ uH := by rw [huH]; linarith
  have hH_pos : 0 < H := by rw [hH]; exact Real.exp_pos _
  have hH_big : 1e8 ≤ H := by
    rw [hH]; exact exp_24_ge.trans (Real.exp_le_exp.mpr (by linarith))
  have hE_s : s ^ 3 * Real.exp (-(26.94 * s)) ≤ (2.71828 : ℝ)⁻¹ ^ 27 * 1.062 := by
    have hsc := scaled_exp_le (q := 26.94) (l := s) (by norm_num) hs1
    rw [show (-26.94 : ℝ) * s = -(26.94 * s) by ring] at hsc
    exact hsc.trans exp_neg2694_le
  obtain ⟨ZH, hZH, hNH⟩ := ZetaZeroCountExplicit H (by linarith)
  have hsub : Zmid ⊆ ZH := fun ρ hρ => by
    obtain ⟨h0, h1, hgt, hle, hz⟩ := hZmid ρ hρ
    exact (hZH ρ).mpr ⟨h0, h1, by linarith, hle, hz⟩
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have hcnt : (∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ H * (23 * s) / (2 * 3.1415) := by
    have h1 : (∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (∑ ρ ∈ ZH, (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have h2 := (abs_le.mp hNH).2
    push_cast at h2
    have hlogH : Real.log H = uH := by rw [hH, Real.log_exp]
    have hlog_div : Real.log (H / (2 * Real.pi * Real.exp 1)) ≤ uH - 2.8 := by
      rw [Real.log_div hH_pos.ne' (by positivity), hlogH]
      have h2pie : Real.exp (2.8 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
        have he_hi : Real.exp 1 < 2.71829 := Real.exp_one_lt_d9.trans (by norm_num)
        have hpow : (Real.exp (1.8 : ℝ)) ^ 5 = (Real.exp 1) ^ 9 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have h18 : Real.exp (1.8 : ℝ) ≤ 6.283 := by
          by_contra! hgt
          have hp1 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 5 ≠ 0)
          have hp2 := pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num : 9 ≠ 0)
          have hnum : (2.71829 : ℝ) ^ 9 < (6.283 : ℝ) ^ 5 := by norm_num
          linarith
        rw [show (2.8 : ℝ) = 1.8 + 1 by norm_num, Real.exp_add]
        have h2pi : (6.283 : ℝ) < 2 * Real.pi := by linarith
        nlinarith [h18, h2pi, Real.exp_pos 1]
      linarith [(Real.le_log_iff_exp_le (by positivity)).mpr h2pie]
    have hrem : 7 / 8 + 0.2 * uH + 5 ≤ H * 1.55 / (2 * Real.pi) := by
      have hsu : uH ≤ H / 500 := by
        have h4 := Real.pow_div_factorial_le_exp uH (by linarith) 4
        norm_num [Nat.factorial] at h4
        rw [← hH] at h4
        have hu3 : (24 : ℝ) ^ 3 ≤ uH ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        have hu4 : (24 : ℝ) ^ 3 * uH ≤ uH ^ 4 := by
          calc (24 : ℝ) ^ 3 * uH ≤ uH ^ 3 * uH := mul_le_mul_of_nonneg_right hu3 (by linarith)
            _ = uH ^ 4 := by ring
        nlinarith [h4, hu4]
      have hpi_le : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hsu, hH_big, hpi_le, huH_ge]
    have hmain : (H / (2 * Real.pi)) * Real.log (H / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
        0.2 * Real.log H + 5 ≤ H * (23 * s) / (2 * Real.pi) := by
      rw [hlogH]
      have hmul := mul_le_mul_of_nonneg_left hlog_div (show 0 ≤ H / (2 * Real.pi) by positivity)
      have hlin : H / (2 * Real.pi) * (uH - 2.8) + H * 1.55 / (2 * Real.pi) =
          H * (23 * s) / (2 * Real.pi) := by rw [huH]; ring
      linarith [hmul, hrem, hlin]
    have hpi_div : H * (23 * s) / (2 * Real.pi) ≤ H * (23 * s) / (2 * 3.1415) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hterm : ∀ ρ ∈ Zmid,
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (1.0001 * x * Real.exp (-(26.94 * s)) / H) := by
    intro ρ hρ
    obtain ⟨h0, h1, hγ_gt, hγ_le, hz⟩ := hZmid ρ hρ
    have him : 0 < ρ.im := by linarith
    have hre := (explicit_zero_free_region h0 h1 hz).1 (by rw [abs_of_pos him]; exact hγ_gt.le)
    rw [abs_of_pos him] at hre
    set v : ℝ := Real.log ρ.im - 1.25
    have hv_pos : 0 < v := by
      have := Real.log_le_log (by norm_num) hγ_gt.le
      dsimp [v]; linarith [log_hundred_bounds.1]
    have hv_le : v ≤ 23 * s := by
      have := Real.log_le_log him hγ_le
      rw [hH, Real.log_exp, huH] at this
      dsimp [v]; linarith
    have hmono : -v - L / (9.68 * v) ≤ -(23 * s) - L / (9.68 * (23 * s)) := by
      have hdiff : (-(23 * s) - L / (9.68 * (23 * s))) - (-v - L / (9.68 * v)) =
          (23 * s - v) * (L - 9.68 * (23 * s) * v) / (9.68 * (23 * s) * v) := by
        field_simp [hv_pos.ne', (show (0 : ℝ) < 23 * s by positivity).ne']
        ring
      have hLge : 9.68 * (23 * s) * v ≤ L := by
        rw [← hs2]
        have : 9.68 * (23 * s) * v ≤ 9.68 * (23 * s) * (23 * s) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
        nlinarith [sq_nonneg s]
      have hnn : 0 ≤ (23 * s - v) * (L - 9.68 * (23 * s) * v) / (9.68 * (23 * s) * v) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have h2694 : 26.94 * s ≤ L / (9.68 * (23 * s)) := by
      rw [← hs2, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg s]
    have hcomb : Real.exp (-L * (1 - ρ.re)) / ρ.im ≤ Real.exp (-(26.94 * s)) / H := by
      have h1' : Real.exp (-L * (1 - ρ.re)) / ρ.im =
          Real.exp (-Real.log ρ.im - L * (1 - ρ.re)) := by
        rw [show -Real.log ρ.im - L * (1 - ρ.re) = (-L * (1 - ρ.re)) - Real.log ρ.im by ring,
          Real.exp_sub, Real.exp_log him]
      have h2' : Real.exp (-(26.94 * s)) / H = Real.exp (-uH - 26.94 * s) := by
        rw [hH, show -uH - 26.94 * s = -(26.94 * s) - uH by ring, Real.exp_sub]
      rw [h1', h2', Real.exp_le_exp]
      have hre' : 1 / (9.68 * v) ≤ 1 - ρ.re := by linarith
      have hLmul : L / (9.68 * v) ≤ L * (1 - ρ.re) := by
        calc L / (9.68 * v) = L * (1 / (9.68 * v)) := by ring
          _ ≤ L * (1 - ρ.re) := mul_le_mul_of_nonneg_left hre' hL0.le
      have hmono' : -(Real.log ρ.im - 1.25) - L / (9.68 * v) ≤ -(23 * s) - L / (9.68 * (23 * s)) := hmono
      rw [huH]
      linarith [hmono', h2694, hLmul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (min_le_left _ _).trans ?_
    rw [abs_of_pos him]
    calc (x + h + h) ^ ρ.re / ρ.im
        ≤ (1.0001 * x * Real.exp (-L * (1 - ρ.re))) / ρ.im :=
          div_le_div_of_nonneg_right (tail_pow_le hx0 hL_eq hδ_pos hδ_le hh h1) him.le
      _ = 1.0001 * x * (Real.exp (-L * (1 - ρ.re)) / ρ.im) := by ring
      _ ≤ 1.0001 * x * (Real.exp (-(26.94 * s)) / H) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 1.0001 * x * Real.exp (-(26.94 * s)) / H := by ring
  have hsum : ∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      (H * (23 * s) / (2 * 3.1415)) * (1.0001 * x * Real.exp (-(26.94 * s)) / H) := by
    calc _ ≤ ∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (1.0001 * x * Real.exp (-(26.94 * s)) / H) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Zmid, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (1.0001 * x * Real.exp (-(26.94 * s)) / H) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (by positivity)
  have hnum : (1.0001 * 23 * 6000 / 3.1415) * ((2.71828 : ℝ)⁻¹ ^ 27 * 1.062) ≤ 9.0e-8 := by
    norm_num
  calc _ ≤ 2 * ((H * (23 * s) / (2 * 3.1415)) * (1.0001 * x * Real.exp (-(26.94 * s)) / H)) *
          (6000 * s ^ 2) := by rw [← hs2]; gcongr
    _ = (1.0001 * 23 * 6000 / 3.1415) * (s ^ 3 * Real.exp (-(26.94 * s))) * x := by
        field_simp [hH_pos.ne']
    _ ≤ 9.0e-8 * x :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hE_s (by norm_num)).trans hnum) hx0.le

private theorem tail_zhi_shell_bound {x s L uH H δ h : ℝ} (hx0 : 0 < x)
    (hL_eq : L = Real.log x) (hs1 : 1 ≤ s) (hs2 : 6000 * s ^ 2 = L)
    (huH : uH = 1.25 + 23 * s) (hH : H = Real.exp uH)
    (hδ : δ = (9 / 5 : ℝ) * Real.exp (-uH)) (hδ_le : δ ≤ 1e-8) (hh : h = δ * x)
    (k : ℕ) (Sh : Finset ℂ)
    (hSh : ∀ ρ ∈ Sh, 0 < ρ.re ∧ ρ.re < 1 ∧ H < ρ.im ∧
      Real.exp (uH + (k : ℝ) * 0.1) < ρ.im ∧ ρ.im ≤ Real.exp (uH + ((k + 1 : ℕ) : ℝ) * 0.1) ∧
      riemannZeta ρ = 0) :
    ∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      ((4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415 * (9 / 5 : ℝ) ^ 2)) * 1.1275) *
        ((24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * (0.9232 : ℝ) ^ k) *
        Real.exp (-(26.94 * s)) * x := by
  have hL0 : 0 < L := by rw [← hs2]; positivity
  have huH_ge : 24.25 ≤ uH := by rw [huH]; linarith
  have hH_big : 1e8 ≤ H := by
    rw [hH]; exact exp_24_ge.trans (Real.exp_le_exp.mpr (by linarith))
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hh_pos : 0 < h := by rw [hh]; exact mul_pos hδ_pos hx0
  have hx2_eq : x + h + h = (1 + 2 * δ) * x := by rw [hh]; ring
  let ua : ℝ := uH + (k : ℝ) * 0.1
  let ub : ℝ := uH + ((k + 1 : ℕ) : ℝ) * 0.1
  let a : ℝ := Real.exp ua
  let b : ℝ := Real.exp ub
  have ha_ge : H ≤ a := by
    rw [hH]; exact Real.exp_le_exp.mpr (by dsimp [ua]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_big : 1e8 ≤ a := hH_big.trans ha_ge
  have ha_gt3 : 3 ≤ a := by linarith
  have hab : a ≤ b := Real.exp_le_exp.mpr (by dsimp [ua, ub]; push_cast; linarith)
  obtain ⟨Sk, hSk, hNk⟩ := shell_count ha_gt3 hab
  have hsubk : Sh ⊆ Sk := fun ρ hρ => by
    obtain ⟨h0, h1, -, hgt, hle, hz⟩ := hSh ρ hρ
    exact (hSk ρ).mpr ⟨h0, h1, hgt, hle, hz⟩
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have hcntk : (∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      a * 0.1053 * ub / (2 * 3.1415) := by
    have h1 : (∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (∑ ρ ∈ Sk, (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubk fun _ _ _ => Nat.cast_nonneg _
    have h2 := h1.trans hNk
    have hcm := countMain_sub_le ha_gt3 hab
    have hloga : Real.log a = ua := Real.log_exp ua
    have hlogb : Real.log b = ub := Real.log_exp ub
    rw [hloga, hlogb] at h2
    rw [hlogb] at hcm
    have hba : b - a ≤ a * 0.1052 := by
      have he : b = a * Real.exp 0.1 := by
        dsimp [a, b, ua, ub]; rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [he]; nlinarith [exp_01_le, Real.exp_pos ua]
    have hub_ge : 24.25 ≤ ub := by dsimp [ub]; linarith [huH_ge, Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hua_le_ub : ua ≤ ub := by dsimp [ua, ub]; push_cast; linarith
    have hrem : 0.2 * (ua + ub) + 10 ≤ a * 0.0001 * ub / (2 * Real.pi) := by
      have hpi_le : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [ha_big, hub_ge, hua_le_ub, hpi_le]
    have hcm2 : (b - a) * (ub - 1.8) / (2 * Real.pi) ≤ a * 0.1052 * ub / (2 * Real.pi) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hba (by linarith) (by linarith) (by positivity)
    have htot : (∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        a * 0.1053 * ub / (2 * Real.pi) := by
      have hsum' : a * 0.1052 * ub / (2 * Real.pi) + a * 0.0001 * ub / (2 * Real.pi) =
          a * 0.1053 * ub / (2 * Real.pi) := by ring
      linarith [h2, hcm, hcm2, hrem, hsum']
    exact htot.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have htermk : ∀ ρ ∈ Sh,
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (4 * 1.0001 ^ 2 / (δ ^ 2 * a ^ 3) * Real.exp (-L / (9.68 * (ub - 1.25))) * x) := by
    intro ρ hρ
    obtain ⟨h0, h1, hHρ, hgt, hle, hz⟩ := hSh ρ hρ
    have him : 0 < ρ.im := by linarith
    have h100 : 100 ≤ ρ.im := by linarith
    have hre := (explicit_zero_free_region h0 h1 hz).1 (by rw [abs_of_pos him]; exact h100)
    rw [abs_of_pos him] at hre
    have hlog_le : Real.log ρ.im ≤ ub := by
      have := Real.log_le_log him hle
      rwa [Real.log_exp] at this
    have hgap : 1 / (9.68 * (ub - 1.25)) ≤ 1 - ρ.re := by
      have hpos1 : 0 < Real.log ρ.im - 1.25 := by
        have := Real.log_le_log (by norm_num) h100
        linarith [log_hundred_bounds.1]
      have hdiv : 1 / (9.68 * (ub - 1.25)) ≤ 1 / (9.68 * (Real.log ρ.im - 1.25)) :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
          (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) ≤ 9.68))
      linarith
    have hpow3 : (x + h + h) ^ (ρ.re + 2) ≤ 1.0001 ^ 2 * x ^ 3 * Real.exp (-L / (9.68 * (ub - 1.25))) := by
      rw [Real.rpow_add (by linarith), Real.rpow_two]
      have h3 : Real.exp (-L * (1 - ρ.re)) ≤ Real.exp (-L / (9.68 * (ub - 1.25))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_mul, neg_le_neg_iff, div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_left hgap hL0.le
        simpa [one_div] using this
      have h12δ_sq : (1 + 2 * δ) ^ 2 ≤ 1.0001 := by nlinarith [hδ_le, hδ_pos]
      have h12δ_tight : (1 + 2 * δ) ^ 3 ≤ 1.0001 ^ 2 := by
        calc (1 + 2 * δ) ^ 3 = (1 + 2 * δ) ^ 2 * (1 + 2 * δ) := by ring
          _ ≤ 1.0001 * 1.0001 := mul_le_mul h12δ_sq (by linarith) (by positivity) (by norm_num)
          _ = 1.0001 ^ 2 := by ring
      have h1t : (x + h + h) ^ ρ.re ≤ (1 + 2 * δ) * x * Real.exp (-L / (9.68 * (ub - 1.25))) := by
        rw [hx2_eq, Real.mul_rpow (by positivity) hx0.le]
        have hrb : (1 + 2 * δ) ^ ρ.re ≤ 1 + 2 * δ :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) h1.le).trans_eq (Real.rpow_one _)
        have hxb : x ^ ρ.re = x * Real.exp (-L * (1 - ρ.re)) := by
          rw [Real.rpow_def_of_pos hx0]
          conv_rhs => rw [← Real.exp_log hx0]
          rw [← Real.exp_add]; congr 1; rw [hL_eq]; ring
        rw [hxb]
        calc (1 + 2 * δ) ^ ρ.re * (x * Real.exp (-L * (1 - ρ.re)))
            ≤ (1 + 2 * δ) * (x * Real.exp (-L / (9.68 * (ub - 1.25)))) :=
              mul_le_mul hrb (mul_le_mul_of_nonneg_left h3 hx0.le) (by positivity) (by positivity)
          _ = (1 + 2 * δ) * x * Real.exp (-L / (9.68 * (ub - 1.25))) := by ring
      have h2t : (x + h + h) ^ 2 = (1 + 2 * δ) ^ 2 * x ^ 2 := by rw [hx2_eq]; ring
      rw [h2t]
      calc (x + h + h) ^ ρ.re * ((1 + 2 * δ) ^ 2 * x ^ 2)
          ≤ ((1 + 2 * δ) * x * Real.exp (-L / (9.68 * (ub - 1.25)))) * ((1 + 2 * δ) ^ 2 * x ^ 2) :=
            mul_le_mul_of_nonneg_right h1t (by positivity)
        _ = (1 + 2 * δ) ^ 3 * (x ^ 3 * Real.exp (-L / (9.68 * (ub - 1.25)))) := by ring
        _ ≤ 1.0001 ^ 2 * (x ^ 3 * Real.exp (-L / (9.68 * (ub - 1.25)))) :=
            mul_le_mul_of_nonneg_right h12δ_tight (by positivity)
        _ = 1.0001 ^ 2 * x ^ 3 * Real.exp (-L / (9.68 * (ub - 1.25))) := by ring
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (min_le_right _ _).trans ?_
    rw [abs_of_pos him]
    have hden : h ^ 2 * a ^ 3 ≤ h ^ 2 * ρ.im ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hgt.le 3) (sq_nonneg h)
    calc 4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * ρ.im ^ 3)
        ≤ 4 * (1.0001 ^ 2 * x ^ 3 * Real.exp (-L / (9.68 * (ub - 1.25)))) / (h ^ 2 * a ^ 3) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow3 (by norm_num)) (by positivity) hden
      _ = 4 * 1.0001 ^ 2 / (δ ^ 2 * a ^ 3) * Real.exp (-L / (9.68 * (ub - 1.25))) * x := by
          rw [hh]; field_simp [hx0.ne', hδ_pos.ne', (Real.exp_pos ua).ne']
  have hexp_k : Real.exp (-L / (9.68 * (ub - 1.25))) ≤
      Real.exp (-(26.94 * s)) * Real.exp (0.12 * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hub_eq : ub - 1.25 = 23 * s + ((k + 1 : ℕ) : ℝ) * 0.1 := by dsimp [ub]; rw [huH]; ring
    rw [hub_eq]
    let A : ℝ := 23 * s
    let yk : ℝ := ((k + 1 : ℕ) : ℝ) * 0.1
    have hA : 0 < A := by dsimp [A]; positivity
    have hconv : 1 / A - yk / A ^ 2 ≤ 1 / (A + yk) := by
      rw [div_sub_div _ _ hA.ne' (sq_pos_of_pos hA).ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_nonneg yk, hA]
    have hmul := mul_le_mul_of_nonneg_left hconv (show 0 ≤ L / 9.68 by positivity)
    have h1 : 26.94 * s ≤ L / 9.68 * (1 / A) := by
      rw [← hs2]; dsimp [A]
      have : 6000 * s ^ 2 / 9.68 * (1 / (23 * s)) = (6000 / (9.68 * 23)) * s := by
        field_simp [(by positivity : (0 : ℝ) < s).ne']
      rw [this]; linarith only [hs1]
    have h2 : L / 9.68 * (yk / A ^ 2) ≤ 0.12 * ((k + 1 : ℕ) : ℝ) := by
      rw [← hs2]; dsimp [A, yk]
      have : 6000 * s ^ 2 / 9.68 * (((k + 1 : ℕ) : ℝ) * 0.1 / (23 * s) ^ 2) =
          (6000 * 0.1 / (9.68 * 23 ^ 2)) * ((k + 1 : ℕ) : ℝ) := by
        field_simp [(by positivity : (0 : ℝ) < s).ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have h3 : L / (9.68 * (A + yk)) = L / 9.68 * (1 / (A + yk)) := by
      rw [div_mul_div_comm, mul_one]
    have h4 : -L / (9.68 * (A + yk)) = -(L / (9.68 * (A + yk))) := by ring
    dsimp [A, yk] at hmul h1 h2 h3 h4
    linarith only [hmul, h1, h2, h3, h4]
  have ha_cancel : a / (δ ^ 2 * a ^ 3) = (9 / 5 : ℝ)⁻¹ ^ 2 * Real.exp (-0.2 * (k : ℝ)) := by
    dsimp [a, ua]
    rw [hδ, Real.exp_neg, mul_pow, inv_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have heq : -0.2 * (k : ℝ) = (uH + (k : ℝ) * 0.1) + (2 : ℕ) * uH - (3 : ℕ) * (uH + (k : ℝ) * 0.1) := by
      push_cast; ring
    rw [heq, Real.exp_sub, Real.exp_add (uH + (k : ℝ) * 0.1)]
    have hpos1 : Real.exp (uH + (k : ℝ) * 0.1) ≠ 0 := (Real.exp_pos _).ne'
    have hpos2 : Real.exp ((2 : ℕ) * uH) ≠ 0 := (Real.exp_pos _).ne'
    have hpos3 : Real.exp ((3 : ℕ) * (uH + (k : ℝ) * 0.1)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hpos1, hpos2, hpos3]
  have hdecay_k : Real.exp (-0.2 * (k : ℝ)) * Real.exp (0.12 * ((k + 1 : ℕ) : ℝ)) ≤
      1.1275 * (0.9232 : ℝ) ^ k := by
    rw [← Real.exp_add]
    have heq : -0.2 * (k : ℝ) + 0.12 * ((k + 1 : ℕ) : ℝ) = 0.12 + (k : ℕ) * (-0.08 : ℝ) := by
      push_cast; ring
    rw [heq, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul exp_012_le
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg008_le k)
      (by positivity) (by norm_num)
  have hub_s : ub ≤ 24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s) := by
    dsimp [ub]; rw [huH]
    nlinarith only [hs1, Nat.cast_nonneg (α := ℝ) (k + 1)]
  calc ∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))
      ≤ (∑ ρ ∈ Sh, (analyticOrderNatAt riemannZeta ρ : ℝ)) *
          (4 * 1.0001 ^ 2 / (δ ^ 2 * a ^ 3) * Real.exp (-L / (9.68 * (ub - 1.25))) * x) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum htermk
    _ ≤ (a * 0.1053 * ub / (2 * 3.1415)) *
          (4 * 1.0001 ^ 2 / (δ ^ 2 * a ^ 3) *
            (Real.exp (-(26.94 * s)) * Real.exp (0.12 * ((k + 1 : ℕ) : ℝ))) * x) := by gcongr
    _ = (4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415)) * (a / (δ ^ 2 * a ^ 3)) *
          Real.exp (0.12 * ((k + 1 : ℕ) : ℝ)) * ub * Real.exp (-(26.94 * s)) * x := by ring
    _ = (4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415 * (9 / 5 : ℝ) ^ 2)) *
          (Real.exp (-0.2 * (k : ℝ)) * Real.exp (0.12 * ((k + 1 : ℕ) : ℝ))) *
          ub * Real.exp (-(26.94 * s)) * x := by rw [ha_cancel]; ring
    _ ≤ (4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415 * (9 / 5 : ℝ) ^ 2)) *
          (1.1275 * (0.9232 : ℝ) ^ k) *
          (24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * Real.exp (-(26.94 * s)) * x := by gcongr
    _ = ((4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415 * (9 / 5 : ℝ) ^ 2)) * 1.1275) *
          ((24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * (0.9232 : ℝ) ^ k) *
          Real.exp (-(26.94 * s)) * x := by ring

private theorem tail_zhi_bound {x s L uH H δ h logT T : ℝ} (hx0 : 0 < x)
    (hL_eq : L = Real.log x) (hs1 : 1 ≤ s) (hs2 : 6000 * s ^ 2 = L)
    (huH : uH = 1.25 + 23 * s) (hH : H = Real.exp uH)
    (hδ : δ = (9 / 5 : ℝ) * Real.exp (-uH)) (hδ_le : δ ≤ 1e-8) (hh : h = δ * x)
    (_hlogT : logT = 2 * uH + 10) (hT : T = Real.exp logT)
    (Zhi : Finset ℂ)
    (hZhi : ∀ ρ ∈ Zhi, 0 < ρ.re ∧ ρ.re < 1 ∧ H < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0) :
    2 * (∑ ρ ∈ Zhi, (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))) * L ≤ 2.2e-7 * x := by
  classical
  have hlogT_eq : Real.log T = logT := by rw [hT, Real.log_exp]
  have hH_pos : 0 < H := by rw [hH]; exact Real.exp_pos _
  have hE_s : s ^ 3 * Real.exp (-(26.94 * s)) ≤ (2.71828 : ℝ)⁻¹ ^ 27 * 1.062 := by
    have hsc := scaled_exp_le (q := 26.94) (l := s) (by norm_num) hs1
    rw [show (-26.94 : ℝ) * s = -(26.94 * s) by ring] at hsc
    exact hsc.trans exp_neg2694_le
  let fZ (ρ : ℂ) : ℝ :=
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((x + h + h) ^ ρ.re / |ρ.im|)
        (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))
  let K : ℕ := ⌈(logT - uH) * 10⌉₊ + 1
  let ua (k : ℕ) : ℝ := uH + (k : ℝ) * 0.1
  let ub (k : ℕ) : ℝ := uH + ((k + 1 : ℕ) : ℝ) * 0.1
  let shell (k : ℕ) : Finset ℂ := Zhi.filter (fun ρ => Real.exp (ua k) < ρ.im ∧ ρ.im ≤ Real.exp (ub k))
  have hcov : Zhi ⊆ (Finset.range K).biUnion shell := by
    intro ρ hρ
    obtain ⟨-, -, hHρ, hTρ, -⟩ := hZhi ρ hρ
    have him : 0 < ρ.im := by linarith
    have hlog_gt : uH < Real.log ρ.im := (Real.lt_log_iff_exp_lt him).mpr (hH ▸ hHρ)
    have hlog_le : Real.log ρ.im ≤ logT := by
      have := Real.log_le_log him hTρ
      rwa [hlogT_eq] at this
    let m : ℕ := ⌈(Real.log ρ.im - uH) * 10⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
    let k' : ℕ := m - 1
    have hk'_lt : k' < K := by
      have : m ≤ ⌈(logT - uH) * 10⌉₊ := Nat.ceil_mono (by linarith)
      omega
    rw [Finset.mem_biUnion]
    refine ⟨k', Finset.mem_range.mpr hk'_lt, ?_⟩
    simp only [shell, Finset.mem_filter]
    refine ⟨hρ, ?_, ?_⟩
    · have hlt : (k' : ℝ) < (Real.log ρ.im - uH) * 10 := by
        by_contra! hge
        have hce : m ≤ k' := Nat.ceil_le.mpr hge
        omega
      exact (Real.exp_lt_exp.mpr (by dsimp [ua]; linarith)).trans_eq (Real.exp_log him)
    · have hle : (Real.log ρ.im - uH) * 10 ≤ ((k' + 1 : ℕ) : ℝ) := by
        have heq : k' + 1 = m := Nat.sub_add_cancel hm_pos
        rw [heq]; exact Nat.le_ceil _
      exact (Real.log_le_iff_le_exp him).mp (by dsimp [ub]; linarith)
  have hbi : ∑ ρ ∈ Zhi, fZ ρ ≤ ∑ k ∈ Finset.range K, ∑ ρ ∈ shell k, fZ ρ := by
    have hh_pos : 0 < h := by rw [hh, hδ]; positivity
    have hx2_pos : 0 < x + h + h := by linarith
    have hnn : ∀ ρ, 0 ≤ fZ ρ := fun ρ =>
      mul_nonneg (Nat.cast_nonneg _)
        (le_min (div_nonneg (Real.rpow_nonneg hx2_pos.le _) (abs_nonneg _))
          (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx2_pos.le _)) (by positivity)))
    have h1 : ∑ ρ ∈ Zhi, fZ ρ ≤ ∑ ρ ∈ (Finset.range K).biUnion shell, fZ ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun ρ _ _ => hnn ρ
    exact h1.trans (sum_biUnion_le_aux (Finset.range K) shell fZ hnn)
  let Ck : ℝ := (4 * 1.0001 ^ 2 * 0.1053 / (2 * 3.1415 * (9 / 5 : ℝ) ^ 2)) * 1.1275
  have hshell : ∀ k : ℕ, ∑ ρ ∈ shell k, fZ ρ ≤
      Ck * ((24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * (0.9232 : ℝ) ^ k) *
        Real.exp (-(26.94 * s)) * x := fun k =>
    tail_zhi_shell_bound hx0 hL_eq hs1 hs2 huH hH hδ hδ_le hh k (shell k) fun ρ hρ => by
      simp only [shell, Finset.mem_filter] at hρ
      obtain ⟨h0, h1, hHρ, -, hz⟩ := hZhi ρ hρ.1
      exact ⟨h0, h1, hHρ, hρ.2.1, hρ.2.2, hz⟩
  have hgeom1 := sum_geom_le (q := 0.9232) (by norm_num) (by norm_num) K
  have hgeom2 := sum_mul_geom_le (q := 0.9232) (by norm_num) (by norm_num) K
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hsum_hi : ∑ ρ ∈ Zhi, fZ ρ ≤
      Ck * (24.25 * (1 / (1 - 0.9232)) + 0.1 * (1 / (1 - 0.9232) ^ 2)) *
        s * Real.exp (-(26.94 * s)) * x := by
    have h1 := hbi.trans (Finset.sum_le_sum fun k _ => hshell k)
    have h2 : ∑ k ∈ Finset.range K,
        Ck * ((24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * (0.9232 : ℝ) ^ k) *
          Real.exp (-(26.94 * s)) * x =
        Ck * (24.25 * (∑ k ∈ Finset.range K, (0.9232 : ℝ) ^ k) +
          0.1 * (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (0.9232 : ℝ) ^ k)) *
          s * Real.exp (-(26.94 * s)) * x := by
      have hterm_eq : ∀ k : ℕ,
          Ck * ((24.25 * s + ((k + 1 : ℕ) : ℝ) * (0.1 * s)) * (0.9232 : ℝ) ^ k) *
            Real.exp (-(26.94 * s)) * x =
          (Ck * 24.25 * s * Real.exp (-(26.94 * s)) * x) * (0.9232 : ℝ) ^ k +
          (Ck * 0.1 * s * Real.exp (-(26.94 * s)) * x) * (((k + 1 : ℕ) : ℝ) * (0.9232 : ℝ) ^ k) := by
        intro k; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [h2] at h1
    have h3 : 24.25 * (∑ k ∈ Finset.range K, (0.9232 : ℝ) ^ k) +
        0.1 * (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (0.9232 : ℝ) ^ k) ≤
        24.25 * (1 / (1 - 0.9232)) + 0.1 * (1 / (1 - 0.9232) ^ 2) := by gcongr
    exact h1.trans (by gcongr)
  have hnum_hi : 2 * Ck * (24.25 * (1 / (1 - 0.9232)) + 0.1 * (1 / (1 - 0.9232) ^ 2)) * 6000 *
      ((2.71828 : ℝ)⁻¹ ^ 27 * 1.062) ≤ 2.2e-7 := by
    dsimp [Ck]; norm_num
  calc 2 * (∑ ρ ∈ Zhi, fZ ρ) * L
      ≤ 2 * (Ck * (24.25 * (1 / (1 - 0.9232)) + 0.1 * (1 / (1 - 0.9232) ^ 2)) *
          s * Real.exp (-(26.94 * s)) * x) * (6000 * s ^ 2) := by rw [← hs2]; gcongr
    _ = (2 * Ck * (24.25 * (1 / (1 - 0.9232)) + 0.1 * (1 / (1 - 0.9232) ^ 2)) * 6000) *
          (s ^ 3 * Real.exp (-(26.94 * s))) * x := by ring
    _ ≤ 2.2e-7 * x :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hE_s (by positivity)).trans hnum_hi) hx0.le

theorem psi_tail_bound {x : ℝ} (hx : 2 < x) (hL : 6000 ≤ Real.log x) :
    |Chebyshev.psi x - x| ≤ 8.75e-7 * x / Real.log x := by
  classical
  let L : ℝ := Real.log x
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hx0 : 0 < x := by linarith
  let s : ℝ := Real.sqrt (L / 6000)
  have hs1 : 1 ≤ s := by
    dsimp [s]
    have h1 : (1 : ℝ) ≤ L / 6000 := (one_le_div (by norm_num)).mpr hL
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hs2 : 6000 * s ^ 2 = L := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; ring
  let uH : ℝ := 1.25 + 23 * s
  let H : ℝ := Real.exp uH
  let δ : ℝ := (9 / 5 : ℝ) * Real.exp (-uH)
  let h : ℝ := δ * x
  let logT : ℝ := 2 * uH + 10
  let T : ℝ := Real.exp logT
  have huH_ge : 24.25 ≤ uH := by dsimp [uH]; linarith
  have hH_gt : 100 < H := by
    have : (1e8 : ℝ) ≤ H := exp_24_ge.trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1e-8 := by
    dsimp [δ, uH]
    rw [neg_add, Real.exp_add]
    have hs_exp : Real.exp (-(23 * s)) ≤ Real.exp (-23) := Real.exp_le_exp.mpr (by linarith)
    have h1 := mul_le_mul exp_neg125_le (hs_exp.trans exp_neg23_le) (Real.exp_pos _).le (by norm_num)
    have h2 : (9 / 5 : ℝ) * (0.2866 * (2.71828 : ℝ)⁻¹ ^ 23) ≤ 1e-8 := by norm_num
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9 / 5)]
  have hh_pos : 0 < h := mul_pos hδ_pos hx0
  have hx_ge : 100 ≤ x := by
    have : Real.log 100 < L := by linarith [log_hundred_bounds.2]
    exact ((Real.log_lt_log_iff (by norm_num) hx0).mp this).le
  have hx_sub : 2 ≤ x - 2 * h := by
    have : 2 * h ≤ 0.01 * x := by dsimp [h]; nlinarith [hδ_le, hx0]
    linarith
  have hT_ge : 3 ≤ T := by
    have : (1e8 : ℝ) ≤ T := exp_24_ge.trans (Real.exp_le_exp.mpr (by dsimp [logT]; linarith))
    linarith
  have hbias : δ * L ≤ 3.2e-7 := by
    have h1 : s ^ 2 * Real.exp (-(23 * s)) ≤ Real.exp (-23) := by
      have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith [hs1, sq_nonneg s]
      have hsc := scaled_exp_le (q := 23) (l := s) (by norm_num) hs1
      rw [show (-23 : ℝ) * s = -(23 * s) by ring] at hsc
      exact (mul_le_mul_of_nonneg_right hs3 (Real.exp_pos _).le).trans hsc
    have h2 : δ * L = (9 / 5 : ℝ) * 6000 * Real.exp (-1.25) * (s ^ 2 * Real.exp (-(23 * s))) := by
      rw [← hs2]; dsimp [δ, uH]; rw [neg_add, Real.exp_add]; ring
    rw [h2]
    have h3 : Real.exp (-1.25) * (s ^ 2 * Real.exp (-(23 * s))) ≤
        0.2866 * (2.71828 : ℝ)⁻¹ ^ 23 :=
      mul_le_mul exp_neg125_le (h1.trans exp_neg23_le) (by positivity) (by norm_num)
    have h4 : (9 / 5 : ℝ) * 6000 * (0.2866 * (2.71828 : ℝ)⁻¹ ^ 23) ≤ 3.2e-7 := by norm_num
    nlinarith [h3, h4]
  have hstep_bound : ∀ y : ℝ, 2 ≤ y → y + h + h ≤ x + h + h →
      |smoothedPsi y h - (y + h)| * L ≤ 5.0e-7 * x := by
    intro y hy hy_le
    obtain ⟨Z, hZ, hsm⟩ := smoothed_explicit_bound hy hh_pos hT_ge
    have htrunc : 2 * (2 * (y + h + h) ^ 2 * (Real.log T + 5) / T + 4 * (y + h + h)) / h * L ≤ 2.0e-9 * x :=
      tail_trunc_bound hx0 hL rfl hs1 hs2 rfl rfl hδ_le rfl rfl rfl hy hy_le
    let fZ (ρ : ℂ) : ℝ :=
      (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((x + h + h) ^ ρ.re / |ρ.im|)
          (4 * (x + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))
    have hZ_mono : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((y + h + h) ^ ρ.re / |ρ.im|)
          (4 * (y + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3)) ≤ ∑ ρ ∈ Z, fZ ρ := by
      apply Finset.sum_le_sum
      intro ρ hρ
      obtain ⟨h0, -, -, -⟩ := (hZ ρ).mp hρ
      dsimp [fZ]
      have hy0 : 0 < y + h + h := by linarith
      gcongr
    let Zpos : Finset ℂ := Z.filter (fun ρ => 0 < ρ.im)
    let Zneg : Finset ℂ := Z.filter (fun ρ => ρ.im < 0)
    have hZ_split : ∑ ρ ∈ Z, fZ ρ = 2 * ∑ ρ ∈ Zpos, fZ ρ := by
      have hdisj : Disjoint Zpos Zneg := by
        rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
      have hunion : Z = Zpos ∪ Zneg := by
        ext ρ
        simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hρ
          obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
          have h4 := zeta_height_gt_four h0 h1 hz
          rcases lt_or_gt_of_ne (show ρ.im ≠ 0 by intro he; rw [he, abs_zero] at h4; linarith) with hn | hp
          · exact Or.inr ⟨hρ, hn⟩
          · exact Or.inl ⟨hρ, hp⟩
        · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
      have hneg_eq : ∑ ρ ∈ Zneg, fZ ρ = ∑ ρ ∈ Zpos, fZ ρ := by
        refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
        · intro ρ hρ
          simp only [Zneg, Zpos, Finset.mem_filter] at hρ ⊢
          obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1
          refine ⟨(hZ (conj ρ)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
            by simpa using hρ.2⟩
          rw [riemannZeta_conj, hz, map_zero]
        · intro a _ b _ hab; simpa using congrArg conj hab
        · intro b hb
          simp only [Zneg, Zpos, Finset.mem_filter] at hb ⊢
          obtain ⟨h0, h1, hTρ, hz⟩ := (hZ b).mp hb.1
          refine ⟨conj b, ⟨(hZ (conj b)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
            by simpa using hb.2⟩, Complex.conj_conj b⟩
          rw [riemannZeta_conj, hz, map_zero]
        · intro ρ hρ
          simp only [Zneg, Finset.mem_filter] at hρ
          obtain ⟨h0, h1, -, -⟩ := (hZ ρ).mp hρ.1
          dsimp [fZ]
          rw [analyticOrderNatAt_zeta_conj h0 h1]
          simp only [abs_neg]
      rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
    let Zlow := Zpos.filter (fun ρ => ρ.im ≤ 100)
    let Zmid := Zpos.filter (fun ρ => 100 < ρ.im ∧ ρ.im ≤ H)
    let Zhi := Zpos.filter (fun ρ => H < ρ.im)
    have hZpos_split : ∑ ρ ∈ Zpos, fZ ρ =
        (∑ ρ ∈ Zlow, fZ ρ) + (∑ ρ ∈ Zmid, fZ ρ) + (∑ ρ ∈ Zhi, fZ ρ) := by
      have hd1 : Disjoint Zlow Zmid := by
        rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith [h2.1]
      have hd2 : Disjoint (Zlow ∪ Zmid) Zhi := by
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> linarith [hH_gt, h2.2]
      have hu : Zpos = (Zlow ∪ Zmid) ∪ Zhi := by
        ext ρ
        simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hρ
          by_cases h1 : ρ.im ≤ 100
          · exact Or.inl (Or.inl ⟨hρ, h1⟩)
          · by_cases h2 : ρ.im ≤ H
            · exact Or.inl (Or.inr ⟨hρ, lt_of_not_ge h1, h2⟩)
            · exact Or.inr ⟨hρ, lt_of_not_ge h2⟩
        · rintro ((⟨hρ, _⟩ | ⟨hρ, _⟩) | ⟨hρ, _⟩) <;> exact hρ
      rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
    have hlow_bound : 2 * (∑ ρ ∈ Zlow, fZ ρ) * L ≤ 1e-9 * x :=
      tail_zlow_bound hx0 hL rfl hδ_pos hδ_le rfl Zlow fun ρ hρ => by
        simp only [Zlow, Zpos, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ.1.1
        exact ⟨h0, h1, hρ.1.2, hρ.2, hz⟩
    have hmid_bound : 2 * (∑ ρ ∈ Zmid, fZ ρ) * L ≤ 9.0e-8 * x :=
      tail_zmid_bound hx0 rfl hs1 hs2 rfl rfl hδ_pos hδ_le rfl Zmid fun ρ hρ => by
        simp only [Zmid, Zpos, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ.1.1
        exact ⟨h0, h1, hρ.2.1, hρ.2.2, hz⟩
    have hhi_bound : 2 * (∑ ρ ∈ Zhi, fZ ρ) * L ≤ 2.2e-7 * x :=
      tail_zhi_bound hx0 rfl hs1 hs2 rfl rfl rfl hδ_le rfl rfl rfl Zhi fun ρ hρ => by
        simp only [Zhi, Zpos, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1.1
        exact ⟨h0, h1, hρ.2, (abs_of_pos hρ.1.2) ▸ hTρ, hz⟩
    have hsmL := mul_le_mul_of_nonneg_right hsm hL0.le
    rw [add_mul] at hsmL
    have hZall : (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min ((y + h + h) ^ ρ.re / |ρ.im|)
          (4 * (y + h + h) ^ (ρ.re + 2) / (h ^ 2 * |ρ.im| ^ 3))) * L ≤
        (1e-9 + 9.0e-8 + 2.2e-7) * x := by
      have h1 := mul_le_mul_of_nonneg_right (hZ_mono.trans_eq hZ_split) hL0.le
      rw [hZpos_split] at h1
      linarith [h1, hlow_bound, hmid_bound, hhi_bound]
    linarith [hsmL, htrunc, hZall]
  have hup_s := (smoothed_sandwich x hh_pos).1
  have hlo_s := (smoothed_sandwich (x - 2 * h) hh_pos).2
  have hsub_eq : x - 2 * h + h + h = x := by ring
  rw [hsub_eq] at hlo_s
  have hE_up := (abs_le.mp (by
    have h1 := hstep_bound x (by linarith) le_rfl
    rwa [← abs_of_pos hL0, ← abs_mul] at h1)).2
  have hE_lo := (abs_le.mp (by
    have h1 := hstep_bound (x - 2 * h) hx_sub (by linarith)
    rwa [← abs_of_pos hL0, ← abs_mul] at h1)).1
  have hbias_x : h * L ≤ 3.2e-7 * x := by
    dsimp [h]
    calc δ * x * L = (δ * L) * x := by ring
      _ ≤ 3.2e-7 * x := mul_le_mul_of_nonneg_right hbias hx0.le
  change |Chebyshev.psi x - x| ≤ 8.75e-7 * x / L
  rw [abs_le, neg_le, neg_sub, le_div_iff₀ hL0, le_div_iff₀ hL0]
  constructor
  · have h1 : (x - Chebyshev.psi x) * L ≤ (x - smoothedPsi (x - 2 * h) h) * L :=
      mul_le_mul_of_nonneg_right (by linarith [hlo_s]) hL0.le
    have h2 : (x - smoothedPsi (x - 2 * h) h) * L =
        -(smoothedPsi (x - 2 * h) h - (x - 2 * h + h)) * L + h * L := by ring
    linarith [h1, h2, hE_lo, hbias_x, hx0]
  · have h1 : (Chebyshev.psi x - x) * L ≤ (smoothedPsi x h - x) * L :=
      mul_le_mul_of_nonneg_right (by linarith [hup_s]) hL0.le
    have h2 : (smoothedPsi x h - x) * L = (smoothedPsi x h - (x + h)) * L + h * L := by ring
    linarith [h1, h2, hE_up, hbias_x, hx0]

end ThetaTail

theorem Conjectures.Cuts.Task96f00c71bc59437e7862ed4e : (∀ x1 > (2 : ℝ), (6000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 hx1 hL
  exact ThetaTail.theta_of_psi hx1 hL (ThetaTail.psi_tail_bound hx1 hL)
