import GBLinnikMajorAnalyticFourierPole
import GBLinnikMajorAnalyticFourierTransfer
import GBLinnikLaplaceTail
import GBLinnikLaplaceParameter
import GBLinnikFourier
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Finset Real
open scoped FourierTransform Classical
namespace GBLinnikMajorAnalyticCompactTransfer
open GBLinnikMajorAnalyticLaplace GBLinnikMajorAnalyticFourierTaper
  GBLinnikMajorAnalyticFourierPole GBLinnikMajorAnalyticFourierTransfer
  GBLinnikLaplaceParameter GBLinnikFourier

theorem taper_damped (a : ℝ) (N : ℕ) (b : ℕ → ℂ) (δ : ℝ) (n : ℕ)
    (hn : n ≤ N) :
    taper a ((n:ℝ)/N) * damped a N b δ n =
      ((Real.sin (π*(n:ℝ)/N)^2 : ℝ) : ℂ) * wave (n:ℤ) (δ/N) * b n := by
  have hx : (n:ℝ)/N ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · by_cases hN : N = 0
      · simp [hN]
      · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)).mpr
          (by simpa using (show (n:ℝ) ≤ N by exact_mod_cast hn))
  unfold taper
  rw [indicator_of_mem hx]
  unfold damp damped param wave step
  have he : (((a*((n:ℝ)/N):ℝ):ℂ) +
      -((a:ℂ)-2*(π:ℂ)*Complex.I*(δ:ℂ))*((n:ℝ)/N:ℝ)) =
      2*(π:ℂ)*Complex.I*((n:ℤ):ℂ)*((δ/(N:ℝ):ℝ):ℂ) := by
    push_cast
    ring
  have harg : π*((n:ℝ)/N) = π*(n:ℝ)/N := by ring
  rw [harg]
  calc
    _ = (((Real.sin (π*(n:ℝ)/N)^2 : ℝ) : ℂ) *
      (Complex.exp ((a*((n:ℝ)/N):ℝ):ℂ) *
        Complex.exp (-((a:ℂ)-2*(π:ℂ)*Complex.I*(δ:ℂ))*((n:ℝ)/N:ℝ)))) * b n := by ring
    _ = _ := by rw [← Complex.exp_add, he]

theorem transfer_finite (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N)
    (b : ℕ → ℂ) (δ : ℝ)
    (hb : Summable fun n : ℕ => ‖b n‖ * Real.exp (-a*((n:ℝ)/N))) :
    (∫ v, 𝓕 (taper a) v * ∑' n : ℕ, damped a N b (δ+v) n) =
      ∑ n ∈ Finset.Ico 1 (N+1), ((Real.sin (π*(n:ℝ)/N)^2 : ℝ) : ℂ) *
        wave (n:ℤ) (δ/N) * b n := by
  rw [transfer_sum a ha N b δ hb]
  rw [tsum_eq_sum (s := Finset.Ico 1 (N+1))]
  · apply sum_congr rfl
    intro n hn
    exact taper_damped a N b δ n (by have := (Finset.mem_Ico.mp hn).2; omega)
  · intro n hn
    by_cases h0 : n = 0
    · subst n
      simp [taper, damp]
    have h : N < n := by
      simp only [Finset.mem_Ico, not_and_or] at hn
      omega
    have hh : 1 < (n:ℝ)/N := by
      exact (lt_div_iff₀ (by exact_mod_cast hN)).mpr (by simpa using (show (N:ℝ)<n by exact_mod_cast h))
    have ho : (n:ℝ)/N ∉ Set.Icc (0:ℝ) 1 := fun z => (not_le_of_gt hh) z.2
    simp [taper, indicator_of_notMem ho]

theorem coeff_norm_le (q n : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤ (n : ℝ) := by
  have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := by
    by_cases hn : IsUnit (n : ZMod q)
    · rw [← hn.unit_spec]
      exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hn.unit))
    · simp [MulChar.map_nonunit χ hn]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hχ).trans
    (ArithmeticFunction.vonMangoldt_le_log.trans ?_)
  by_cases hn : n = 0
  · simp [hn]
  · have h := Real.log_le_sub_one_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn : (0:ℝ)<n)
    linarith

theorem coeff_summable (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Summable fun n : ℕ =>
      ‖(ArithmeticFunction.vonMangoldt n : ℂ)*χ (n : ZMod q)‖ * Real.exp (-a*((n:ℝ)/N)) := by
  have hR : ‖Real.exp (-a/(N:ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by exact_mod_cast hN)
  have hb : Summable fun n : ℕ => (n:ℝ)*Real.exp (-a*((n:ℝ)/N)) := by
    convert summable_pow_mul_geometric_of_norm_lt_one 1 hR using 1
    ext n
    rw [pow_one,← Real.exp_nat_mul]
    congr 2
    ring
  apply Summable.of_nonneg_of_le (g := fun n : ℕ =>
    ‖(ArithmeticFunction.vonMangoldt n : ℂ)*χ (n : ZMod q)‖ * Real.exp (-a*((n:ℝ)/N)))
    (fun _ => by positivity) (fun n => mul_le_mul_of_nonneg_right (coeff_norm_le q n χ) (by positivity)) hb

theorem fourier_eq_factored_kernel (a v : ℝ) (ha : 0 < a) :
    𝓕 (taper a) v = GBLinnikLaplaceTail.kernel a v := by
  rw [fourierTaper_eq a v ha]
  have hparam : param a v = GBLinnikLaplaceTail.u a v := by
    unfold param step GBLinnikLaplaceTail.u
    push_cast
    ring
  rw [hparam]
  unfold GBLinnikLaplaceTail.kernel numerator
  have hc : GBLinnikLaplaceTail.c^2 = -4*(Real.pi:ℂ)^2 := by
    unfold GBLinnikLaplaceTail.c
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  have hD : GBLinnikLaplaceTail.u a v * (GBLinnikLaplaceTail.u a v + GBLinnikLaplaceTail.c) *
      (GBLinnikLaplaceTail.u a v - GBLinnikLaplaceTail.c) =
      GBLinnikLaplaceTail.u a v * ((GBLinnikLaplaceTail.u a v)^2+4*(Real.pi:ℂ)^2) := by
    calc
      _ = GBLinnikLaplaceTail.u a v *
          ((GBLinnikLaplaceTail.u a v)^2-GBLinnikLaplaceTail.c^2) := by ring
      _ = _ := by rw [hc]; ring
  rw [hD]
  push_cast
  rfl

theorem z_eq_param (N : ℕ) (δ v : ℝ) :
    z N δ v = param (6/5) (δ+v)/(N:ℂ) := by
  unfold z param GBLinnikMajorAnalyticLaplace.step
  push_cast
  ring

noncomputable def coef (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n : ZMod q)

noncomputable def compact (N q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 (N+1), ((Real.sin (π*(n:ℝ)/N)^2 : ℝ) : ℂ) *
    wave (n:ℤ) β * coef q χ n

noncomputable def main (δ : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, ((Real.sin (Real.pi*x)^2 : ℝ) : ℂ) * osc (δ*x)

noncomputable def residual (N q : ℕ) (χ : DirichletCharacter ℂ q) (δ v : ℝ) : ℂ := by
  classical
  exact (∑' n : ℕ, coef q χ n * Complex.exp (-(z N δ v*(n:ℂ)))) -
    if χ=1 then (z N δ v)⁻¹ else 0

theorem damped_eq (N q : ℕ) (χ : DirichletCharacter ℂ q) (δ v : ℝ) (n : ℕ) :
    damped (6/5) N (coef q χ) (δ+v) n =
      coef q χ n * Complex.exp (-(z N δ v*(n:ℂ))) := by
  unfold damped
  rw [z_eq_param]
  push_cast
  ring_nf

set_option maxHeartbeats 900000 in
theorem residual_transfer_integrable (N : ℕ) (hN : 0 < N) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    Integrable (fun v => GBLinnikLaplaceTail.kernel (6/5) v * residual N q χ δ v) ∧
    (∫ v, GBLinnikLaplaceTail.kernel (6/5) v * residual N q χ δ v) =
      compact N q χ (δ/N) -
        (if χ=1 then (N:ℂ)*main δ else 0) := by
  classical
  let D (v : ℝ) := ∑' n : ℕ, damped (6/5) N (coef q χ) (δ+v) n
  let P (v : ℝ) := if χ=1 then (z N δ v)⁻¹ else 0
  let K : ℝ → ℂ := 𝓕 (taper (6/5))
  have hK : Integrable K := GBLinnikMajorAnalyticFourierL1.l1 _ (by norm_num)
  have hS : Summable (fun n : ℕ => ‖coef q χ n‖ *
      Real.exp (-(6/5:ℝ)*((n:ℝ)/N))) := coeff_summable _ (by norm_num) N hN q χ
  have hD : Continuous D := by
    apply continuous_tsum (u := fun n : ℕ => ‖coef q χ n‖ * Real.exp (-(6/5:ℝ)*((n:ℝ)/N)))
    · intro n
      unfold damped param
      fun_prop
    · exact hS
    · intro n v
      exact le_of_eq (damped_norm _ _ _ _ _)
  have hP : Continuous P := by
    by_cases hχ : χ=1
    · simp only [P, hχ, ite_true]
      apply Continuous.inv₀ (by unfold z; fun_prop)
      intro v hz
      have hh := re_z_pos hN δ v
      simp [hz] at hh
    · simp [P,hχ,continuous_const]
  have hDint : Integrable (fun v => K v * D v) := by
    refine hK.mul_bdd hD.aestronglyMeasurable (c := ∑' n : ℕ,
      ‖coef q χ n‖ * Real.exp (-(6/5:ℝ)*((n:ℝ)/N))) ?_
    exact ae_of_all volume fun v => norm_tsum_le_tsum_norm
      (by simpa only [damped_norm] using hS : Summable (fun n => ‖damped (6/5) N (coef q χ) (δ+v) n‖))
      |>.trans_eq (by simp_rw [damped_norm])
  have hPint : Integrable (fun v => K v * P v) := by
    refine hK.mul_bdd hP.aestronglyMeasurable (c := (N:ℝ)/(6/5)) ?_
    refine ae_of_all volume fun v => ?_
    by_cases hχ : χ=1
    · simp only [P, hχ, ite_true]
      rw [norm_inv, inv_eq_one_div]
      have hz := re_z_pos hN δ v
      calc
        _ ≤ 1/(z N δ v).re := one_div_le_one_div_of_le hz (Complex.re_le_norm _)
        _ = _ := by rw [re_z, one_div_div]
    · simp [P,hχ]; positivity
  have hc (v : ℝ) : GBLinnikLaplaceTail.kernel (6/5) v * residual N q χ δ v =
      K v * D v - K v * P v := by
    rw [← fourier_eq_factored_kernel _ _ (by norm_num)]
    unfold K D P residual
    simp_rw [damped_eq]
    ring
  refine ⟨?_,?_⟩
  · simp_rw [hc]
    exact hDint.sub hPint
  simp_rw [hc]
  rw [integral_sub hDint hPint]
  rw [show (∫ v, K v * D v) = compact N q χ (δ/N)
      from transfer_finite _ (by norm_num) N hN _ δ hS]
  by_cases hχ : χ=1
  · simp only [P,hχ,ite_true]
    have hScale (v : ℝ) : K v*(z N δ v)⁻¹ = (N:ℂ)*(K v/param (6/5) (δ+v)) := by
      rw [z_eq_param, inv_div]
      ring
    simp_rw [hScale,integral_const_mul]
    rw [show (∫ v, K v / param (6/5) (δ+v)) = main δ from
      principal_pole _ (by norm_num) δ]
  · simp [P,hχ]

theorem residual_transfer (N : ℕ) (hN : 0<N) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    (∫ v, GBLinnikLaplaceTail.kernel (6/5) v * residual N q χ δ v) =
      compact N q χ (δ/N) - (if χ=1 then (N:ℂ)*main δ else 0) :=
  (residual_transfer_integrable N hN q χ δ).2

end GBLinnikMajorAnalyticCompactTransfer
#print axioms GBLinnikMajorAnalyticCompactTransfer.residual_transfer
