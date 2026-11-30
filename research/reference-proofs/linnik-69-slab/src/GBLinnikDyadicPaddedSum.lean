import GBLinnikDyadicPaddedScalar
import Mathlib.Analysis.MeanInequalities

open Real Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicPaddedSum
open GBLinnikDyadicVertical (width)
open GBLinnikDyadicParameters (window)
open GBLinnikDyadicPaddedScalar
open GBLinnikDyadicCompact (trueCap reduced true_centered_arc)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticPoissonActual (D)
open GBLinnikMajorAnalyticCompactL2 (vert)
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticCompactUniform (cap)
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikMajorAnalyticCompactCorrections (boundLevel centeredPrime)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompletedZeros (rightNonvanishing)

theorem sqrt_sum_triangle {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i) :
    √(∑ i ∈ s, (a i+b i)^2) ≤ √(∑ i ∈ s, (a i)^2)+√(∑ i ∈ s, (b i)^2) := by
  have h := Real.Lp_add_le s a b (p:=2) (by norm_num)
  simp only [abs_of_nonneg (ha _),abs_of_nonneg (hb _),
    abs_of_nonneg (add_nonneg (ha _) (hb _)),
    Real.rpow_natCast, show (1:ℝ)/2=(1/2:ℝ) by rfl, ← Real.sqrt_eq_rpow] at h
  norm_num at h
  exact h

private theorem bound_level_le_log {N k : ℕ} (hN : 0<N) :
    boundLevel (2^k) N≤Real.log N := by
  unfold boundLevel
  by_cases hk : k=0
  · have h : (1:ℝ)≤N := by exact_mod_cast (Nat.succ_le_of_lt hN)
    simp [hk,Real.log_nonneg h]
  · rw [Nat.primeFactors_prime_pow hk Nat.prime_two]
    simp

def A (X DL : ℝ) (n : ℕ) : ℝ :=
  8.61^2*DL^2*(n*X+((2:ℝ)^n-1)*84)
def V (X DL SY d : ℝ) (n : ℕ) : ℝ :=
  31.84^2*DL^2*SY*2*d*(2*X+n*84)
def C (LN d : ℝ) (n : ℕ) : ℝ :=
  8*d*n*LN^2

/-- Dyadic numerical aggregation with actual padded windows. Here X caps 2πYd,
DL caps the common Dirichlet logarithm, SY caps √Y, LN caps log N. -/
theorem padded_sum_bound (N n : ℕ) (hN : 0<N) (hGRH : rightNonvanishing)
    {d X DL SY LN : ℝ} (hd : 0≤d) (hX : 2*π*(paramN N)⁻¹*d≤X)
    (hD : Real.log (X+(2:ℝ)^(n-1)*84)+2≤DL)
    (hSY : √((paramN N)⁻¹)≤SY) (hLN : Real.log N≤LN) :
    √(∑ k ∈ range n, (arcNorm (reduced k) (width k d) (centeredPrime N))^2)
      ≤ √(A X DL n)+√(V X DL SY d n)+√(C LN d n) := by
  let Y := (paramN N)⁻¹
  let U k := window Y d k
  let aa (k : ℕ) := 8.61*DL*√((2:ℝ)^k*U k)
  let vv (k : ℕ) := 31.84*DL*(paramN N)^(-(1/4:ℝ))*√(2*d)*√(U k)
  let cc (_ : ℕ) := 2*√(2*d)*LN
  have hP : 0<paramN N := by unfold paramN; positivity
  have hY : 0<Y := by unfold Y; positivity
  have hU k : 60≤U k := GBLinnikDyadicParameters.window_ge hY.le hd k
  have hU0 k : 0≤U k := by linarith [hU k]
  have hX₀ : 0≤X := (by positivity : 0≤2*π*Y*d).trans hX
  have hDL : 0≤DL := by
    have h := Real.log_nonneg (show 1≤X+(2:ℝ)^(n-1)*84 by
      have hh := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=n-1); linarith)
    linarith
  have hLN₀ : 0≤LN := (Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast hN)).trans hLN
  have haa k : 0≤aa k := by unfold aa; positivity
  have hvv k : 0≤vv k := by unfold vv; positivity
  have hcc k : 0≤cc k := by unfold cc; positivity
  have hkD (k : ℕ) (hk : k<n) : 0≤D (2^k) (U k) 0 ∧ D (2^k) (U k) 0≤DL := by
    have hq : (1:ℝ)≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
    have h1 : 1≤(2:ℝ)^k*U k := by nlinarith only [hU k,mul_nonneg (sub_nonneg.mpr hq) (hU0 k)]
    have h2 : (2:ℝ)^k*U k ≤ X+(2:ℝ)^(n-1)*84 :=
      (q_window_le (Y:=Y) (d:=d) hk).trans (add_le_add hX le_rfl)
    unfold D
    push_cast
    have h3 := Real.log_nonneg h1
    have h4 := Real.log_le_log (by linarith : 0<(2:ℝ)^k*U k) h2
    constructor <;> linarith
  have hqw k : (2:ℝ)^k*(2*width k d)=2*d := by
    unfold width
    have hm : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [← mul_pow]; norm_num
    linear_combination (2*d)*hm
  have hpoint (k : ℕ) (hk : k<n) : trueCap N k d≤aa k+vv k+cc k := by
    have hd0 := (hkD k hk).1
    have hd1 := (hkD k hk).2
    have hL0 : 0≤width k d := by unfold width; positivity
    have he : √(17*U k*(D (2^k) (U k) 0)^2*2.088^2) =
        (2.088*√17)*(D (2^k) (U k) 0)*√(U k) := by
      have hAU : 0≤17*U k := mul_nonneg (by norm_num) (hU0 k)
      rw [Real.sqrt_mul (mul_nonneg hAU (sq_nonneg _)),Real.sqrt_mul hAU,
        Real.sqrt_mul (by norm_num : (0:ℝ)≤17),Real.sqrt_sq hd0,
        Real.sqrt_sq (by norm_num : (0:ℝ)≤2.088)]
      ring
    unfold trueCap cap energyScale vert aa vv cc
    change √((2^k:ℕ):ℝ)*(√(17*U k*(D (2^k) (U k) 0)^2*2.088^2) +
      ((21/2)*pref*(paramN N)^(-(1/4:ℝ))*√(U k)*D (2^k) (U k) 0*2.088)*√(2*width k d)) +
      2*(√(((2^k:ℕ):ℝ)*(2*width k d))*boundLevel (2^k) N) ≤ _
    rw [he]
    push_cast
    rw [hqw,mul_add,Real.sqrt_mul (by positivity : 0≤(2:ℝ)^k)]
    have hv : √((2:ℝ)^k)*(((21/2)*pref*(paramN N)^(-(1/4:ℝ))*√(U k)*D (2^k) (U k) 0*2.088)*√(2*width k d)) =
      ((21/2)*pref*2.088)*D (2^k) (U k) 0*(paramN N)^(-(1/4:ℝ))*√(2*d)*√(U k) := by
      rw [← show √((2:ℝ)^k)*√(2*width k d)=√(2*d) by rw [← Real.sqrt_mul (by positivity),hqw]]
      ring
    rw [hv]
    apply add_le_add (add_le_add ?_ ?_) ?_
    · have hf := mul_le_mul body_factor hd1 hd0 (show 0≤(8.61:ℝ) by norm_num)
      have h := mul_le_mul_of_nonneg_right hf (show 0≤√((2:ℝ)^k)*√(U k) by positivity)
      exact (by convert h using 1 <;> ring)
    · have hf := mul_le_mul vertical_factor hd1 hd0 (show 0≤(31.84:ℝ) by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)) (by positivity)
    · have hh := mul_le_mul_of_nonneg_left (bound_level_le_log (N:=N) (k:=k) hN |>.trans hLN)
        (show 0≤2*√(2*d) by positivity)
      convert hh using 1 <;> ring
  have hyEq : ((paramN N)^(-(1/4:ℝ)))^2=√Y := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hP.le,Real.sqrt_eq_rpow]
    unfold Y
    rw [Real.inv_rpow hP.le,← Real.rpow_neg hP.le]
    congr 1 <;> norm_num
  have hA : (∑ k ∈ range n, (aa k)^2)≤A X DL n := by
    have hu k : 0≤(2:ℝ)^k*U k := mul_nonneg (by positivity) (hU0 k)
    simp_rw [aa,mul_pow,Real.sq_sqrt (hu _),←mul_sum,A]
    exact mul_le_mul_of_nonneg_left ((sum_q_window_le Y d n).trans
      (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity)) le_rfl)) (by positivity)
  have hV : (∑ k ∈ range n, (vv k)^2)≤V X DL SY d n := by
    simp_rw [vv,mul_pow,hyEq,Real.sq_sqrt (show 0≤2*d by positivity),Real.sq_sqrt (hU0 _),←mul_sum,V]
    have hh := (sum_window_le Y d n hY.le hd).trans
      (add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ)≤2)) le_rfl)
    have hSY0 := (Real.sqrt_nonneg ((paramN N)⁻¹)).trans hSY
    have hi := mul_le_mul hSY hh (sum_nonneg (fun i _ => hU0 i)) hSY0
    have hj := mul_le_mul_of_nonneg_left hi (show 0≤(31.84:ℝ)^2*DL^2*(2*d) by positivity)
    convert hj using 1 <;> ring
  have hC : (∑ k ∈ range n, (cc k)^2)≤C LN d n := by
    simp only [cc,sum_const,card_range,nsmul_eq_mul,mul_pow,Real.sq_sqrt (show 0≤2*d by positivity),C]
    ring_nf
    exact le_rfl
  have hArc := sum_le_sum (s:=range n) fun k hk =>
    pow_le_pow_left₀ (Real.sqrt_nonneg _) ((true_centered_arc N k hN hGRH hd).trans
      (hpoint k (mem_range.mp hk))) 2
  calc
    _ ≤ √(∑ k ∈ range n, (aa k+vv k+cc k)^2) := Real.sqrt_le_sqrt hArc
    _ ≤ √(∑ k ∈ range n, (aa k+vv k)^2)+√(∑ k ∈ range n, (cc k)^2) :=
      sqrt_sum_triangle _ _ _ (fun k => add_nonneg (haa k) (hvv k)) hcc
    _ ≤ _ := add_le_add
      ((sqrt_sum_triangle _ _ _ haa hvv).trans (add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hV)))
      (Real.sqrt_le_sqrt hC)

#print axioms padded_sum_bound
end GBLinnikDyadicPaddedSum
