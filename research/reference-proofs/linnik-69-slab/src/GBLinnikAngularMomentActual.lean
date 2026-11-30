import GBLinnikAngularMomentHistogram
import GBLinnikAngularFiniteInt
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikFourier GBLinnikCircle GBLinnikWeights
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticRamanujan

def rawW (K : ℕ) (i : Fin K) : ℕ := w3 K (i.val+1)
def rawF (K : ℕ) (i : Fin K) : ℕ := 2^(i.val+1)
def W2 (K : ℕ) (i : Fin K × Fin K) : ℕ := rawW K i.1 * rawW K i.2
def F2 (K : ℕ) (i : Fin K × Fin K) : ℕ := rawF K i.1 + rawF K i.2

def Wscale (K : ℕ) : ℕ := 3*(K-2)

def num2 (K q : ℕ) : ℤ := momentNum univ (rawW K) (rawF K) q
def num4 (K q : ℕ) : ℤ := momentNum (univ.product univ) (W2 K) (F2 K) q

theorem shift_eq_lin {K : ℕ} (hK : 4≤K) (t : ℝ) :
    shiftSpectrum K t = lin univ (rawW K) (rawF K) t/(Wscale K:ℂ) := by
  unfold shiftSpectrum GBLinnikCircle.spectrum lin
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [coord_weight]
  simp only [rawW,rawF,Wscale]
  push_cast
  ring

theorem lin_sq_lin {ι : Type*} (s : Finset ι) (w f : ι→ℕ) (t : ℝ) :
    (lin s w f t)^2 =
      lin (s.product s) (fun i => w i.1*w i.2) (fun i => f i.1+f i.2) t := by
  unfold lin
  let F := fun i j : ι => ((w i*w j:ℕ):ℂ)*wave ((f i+f j:ℕ):ℤ) t
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, F i j := by
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold F
      push_cast
      rw [wave_add]
      ring
    _ = _ := (Finset.sum_product s s (fun p : ι × ι => F p.1 p.2)).symm

theorem moment_on_naturals {ι : Type*} (s : Finset ι) (w f : ι→ℕ)
    (q : ℕ) (hq : 0<q) :
    ∑ a ∈ aSet q, ‖lin s w f ((a:ℝ)/q)‖^2 =
      (momentNum s w f q:ℝ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have h := linear_moment_histogram s w f q hq
  rw [complex_sum_zmod_reduced (f:=fun a => ((‖lin s w f ((a:ℝ)/q)‖^2:ℝ):ℂ))] at h
  have hh := congrArg Complex.re h
  have he : (range q).filter (fun a => a.Coprime q) = aSet q := by
    ext a
    simp only [aSet,mem_filter,Nat.coprime_comm]
  simpa only [he,Complex.re_sum,Complex.ofReal_re,Complex.intCast_re] using hh

theorem shift_second {K q : ℕ} (hK : 4≤K) (hq : 0<q) :
    ∑ a ∈ aSet q, ‖shiftSpectrum K ((a:ℝ)/q)‖^2 =
      (num2 K q:ℝ)/(Wscale K:ℝ)^2 := by
  simp_rw [shift_eq_lin hK,norm_div,norm_natCast,div_pow]
  rw [←sum_div,moment_on_naturals _ _ _ _ hq]
  rfl

theorem shift_fourth {K q : ℕ} (hK : 4≤K) (hq : 0<q) :
    ∑ a ∈ aSet q, ‖shiftSpectrum K ((a:ℝ)/q)‖^4 =
      (num4 K q:ℝ)/(Wscale K:ℝ)^4 := by
  have hg (t : ℝ) : (shiftSpectrum K t)^2 =
      lin (univ.product univ) (W2 K) (F2 K) t/(Wscale K:ℂ)^2 := by
    rw [shift_eq_lin hK,div_pow,lin_sq_lin]
    rfl
  calc
    _ = ∑ a ∈ aSet q, ‖(shiftSpectrum K ((a:ℝ)/q))^2‖^2 := by
      apply sum_congr rfl
      intro a ha
      rw [norm_pow,←pow_mul]
    _ = _ := by
      simp_rw [hg,norm_div,norm_pow,norm_natCast,div_pow]
      rw [←sum_div,moment_on_naturals _ _ _ _ hq,←pow_mul]
      rfl

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.shift_second
#print axioms GBLinnikAngularMomentHistogram.shift_fourth
