import Goldbach.DoubleSieve5ChambersAuxAffine
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Normalized simplex moments and a quadrature error bound for any checked rule. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers
open scoped Classical

noncomputable section

structure Cubature (k m : ℕ) where
  node : Fin m → Fin k → ℝ
  weight : Fin m → ℝ

def Cubature.eval {k m : ℕ} (R : Cubature k m) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ j, R.weight j * f (R.node j)

def Cubature.variation {k m : ℕ} (R : Cubature k m) : ℝ := ∑ j, |R.weight j|

def barycentricMean {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  n.factorial * ∫ x in positiveSimplex n 1, f (fillSimplex 1 x)

def simplexMoment {n : ℕ} (e : Fin (n + 1) → ℕ) : ℝ :=
  (n.factorial : ℝ) * (∏ i, (e i).factorial : ℝ) / (n + ∑ i, e i).factorial

/-- Every monomial uses all the barycentric coordinates, including the
coordinate eliminated in product Lebesgue measure. -/
theorem barycentricMean_monomial {n : ℕ} (e : Fin (n + 1) → ℕ) :
    barycentricMean (fun x => ∏ i, x i ^ e i) = simplexMoment e := by
  unfold barycentricMean simplexMoment
  rw [show (fun x : Fin n → ℝ => ∏ i, fillSimplex 1 x i ^ e i) = simplexMonomial e 1 from rfl]
  rw [integral_simplexMonomial e (show (0 : ℝ) ≤ 1 by norm_num), one_pow, one_mul, mul_div_assoc]

def Cubature.Exact {n m : ℕ} (R : Cubature (n + 1) m) (order : ℕ) : Prop :=
  ∀ e : Fin (n + 1) → ℕ, (∑ i, e i) ≤ order →
    R.eval (fun x => ∏ i, x i ^ e i) = simplexMoment e

private theorem continuous_fill_coord {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun x : Fin n → ℝ => fillSimplex 1 x i) := by
  refine Fin.lastCases (motive := fun j => Continuous (fun x : Fin n → ℝ => fillSimplex 1 x j)) ?_ (fun j => ?_) i
  · simp only [fillSimplex, Fin.lastCases_last]
    fun_prop
  · simp only [fillSimplex, Fin.lastCases_castSucc]
    fun_prop

private theorem continuous_monomial_chart {n : ℕ} (e : Fin (n + 1) → ℕ) :
    Continuous (fun x : Fin n → ℝ => ∏ i, fillSimplex 1 x i ^ e i) :=
  continuous_finsetProd _ fun i _ => (continuous_fill_coord i).pow _

/-- Exactness on the finite moment list extends by linearity to polynomials. -/
theorem Cubature.exact_polynomial {n m d : ℕ} {R : Cubature (n + 1) m} (hR : R.Exact d)
    (P : MvPolynomial (Fin (n + 1)) ℝ) (hP : P.totalDegree ≤ d) :
    R.eval (fun x => MvPolynomial.eval x P) = barycentricMean (fun x => MvPolynomial.eval x P) := by
  let a (e : Fin (n + 1) →₀ ℕ) := MvPolynomial.coeff e P
  have he (e : Fin (n + 1) →₀ ℕ) (he : e ∈ P.support) :
      R.eval (fun x => ∏ i, x i ^ e i) = barycentricMean (fun x => ∏ i, x i ^ e i) := by
    rw [barycentricMean_monomial]
    apply hR
    apply le_trans _ hP
    have h := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h
  have hp (x : Fin (n + 1) → ℝ) : MvPolynomial.eval x P = ∑ e ∈ P.support, a e * ∏ i, x i ^ e i := by
    conv_lhs => rw [P.as_sum]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, a]
    apply sum_congr rfl
    intro e _
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [barycentricMean] at he ⊢
  simp_rw [hp]
  unfold Cubature.eval
  simp_rw [mul_sum]
    -- The finite sum of monomials is integrable on the compact chart.
  have hInt := integral_finsetSum (μ := volume.restrict (positiveSimplex n 1)) P.support
    (f := fun e x => a e * ∏ i, fillSimplex 1 x i ^ e i)
    (fun e _ => ((continuous_monomial_chart e).const_mul (a e)).continuousOn.integrableOn_compact (isCompact_positiveSimplex n 1))
  rw [sum_comm, hInt, mul_sum]
  apply sum_congr rfl
  intro e hs
  simp only [integral_const_mul]
  have hz := he e hs
  change (∑ j, R.weight j * ∏ i, R.node j i ^ e i) = _ at hz
  rw [show (∑ j, R.weight j * (a e * ∏ i, R.node j i ^ e i)) =
      a e * ∑ j, R.weight j * ∏ i, R.node j i ^ e i by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring, hz]
  ring

/-- The quadrature term and the integral have operator norms bounded by
`variation` and one, respectively, for the uniform approximation error. -/
theorem Cubature.error_of_approximation {n m d : ℕ} {R : Cubature (n + 1) m} (hR : R.Exact d)
    (f : (Fin (n + 1) → ℝ) → ℝ) (P : MvPolynomial (Fin (n + 1)) ℝ) (hP : P.totalDegree ≤ d)
    (hf : IntegrableOn (fun x : Fin n → ℝ => f (fillSimplex 1 x)) (positiveSimplex n 1))
    (hp : IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.eval (fillSimplex 1 x) P) (positiveSimplex n 1))
    {E : ℝ} (ha : ∀ x ∈ positiveSimplex n 1, |f (fillSimplex 1 x) - MvPolynomial.eval (fillSimplex 1 x) P| ≤ E)
    (hn : ∀ j, |f (R.node j) - MvPolynomial.eval (R.node j) P| ≤ E) :
    |barycentricMean f - R.eval f| ≤ (1 + R.variation) * E := by
  let p := fun x : Fin (n + 1) → ℝ => MvPolynomial.eval x P
  have hRex := R.exact_polynomial hR P hP
  change R.eval p = barycentricMean p at hRex
  have hI : |barycentricMean f - barycentricMean p| ≤ E := by
    unfold barycentricMean
    rw [← mul_sub, ← integral_sub hf hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x : Fin n → ℝ => f (fillSimplex 1 x) - p (fillSimplex 1 x))
      (isCompact_positiveSimplex n 1).measure_lt_top (fun x hx => by simpa only [Real.norm_eq_abs] using ha x hx)
    rw [Real.norm_eq_abs, positiveSimplex_volume] at hi
    calc
      _ ≤ (n.factorial : ℝ) * (E * (1 / (n.factorial : ℝ))) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = E := by field_simp
  have hQ : |R.eval f - R.eval p| ≤ R.variation * E := by
    rw [Cubature.eval, Cubature.eval, ← sum_sub_distrib, Cubature.variation, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hn j) (abs_nonneg _)
  calc
    _ = |(barycentricMean f - barycentricMean p) + (R.eval p - R.eval f)| := by rw [hRex]; ring_nf
    _ ≤ |barycentricMean f - barycentricMean p| + |R.eval p - R.eval f| := abs_add_le _ _
    _ ≤ E + R.variation * E := add_le_add hI (by rwa [abs_sub_comm])
    _ = _ := by ring

/-- Rounding each node down to integer units changes the signed evaluation
by at most one unit times the total variation. -/
theorem Cubature.rounding {k m : ℕ} (R : Cubature k m) (f : (Fin k → ℝ) → ℝ) (q : Fin m → ℕ)
    {Q : ℝ}
    (hfloor : ∀ j, (q j : ℝ) ≤ Q * f (R.node j) ∧ Q * f (R.node j) ≤ (q j : ℝ) + 1) :
    |Q * R.eval f - ∑ j, R.weight j * q j| ≤ R.variation := by
  rw [Cubature.eval, Cubature.variation, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show Q * (R.weight j * f (R.node j)) - R.weight j * q j =
      R.weight j * (Q * f (R.node j) - q j) by ring, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [(hfloor j).1], by linarith only [(hfloor j).2]⟩

end
end Goldbach.DS6.Finite
