import GBLinnikMajorAnalyticCompactMersenneEuler
import GBLinnikMajorAnalyticCompactAngularTailZones
import GBLinnikMajorAnalyticCompactMersenneTail

open MeasureTheory Finset Nat
open scoped ComplexConjugate
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikWeights
open GBLinnikMajorAnalyticCompactPrimePower (wave_conj)
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactPhiCumulative

noncomputable section

lemma rhoTransform_norm {N : ℕ} (hN : 2<N) (r : ℤ) :
    ‖rhoTransform N r‖≤1 := by
  have hp : 0<((3:ℝ)*N/8) := by positivity
  unfold rhoTransform
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_one hp]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : -(1/2:ℝ)≤1/2)).trans_eq ?_
  have he (β : ℝ) : ‖(rho N β:ℂ)‖=rho N β := by
    have hn : 0≤rho N β := sq_nonneg _
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg hn)
  simp_rw [norm_mul,GBLinnikMajor.wave_norm,mul_one,he]
  rw [intervalIntegral.integral_of_le (by norm_num),←show baseInterval=Set.Ioc (-(1/2:ℝ)) (1/2) from rfl]
  exact rho_interval_energy hN

lemma ram_neg (q : ℕ) (r : ℤ) : ram q (-r)=conj (ram q r) := by
  unfold ram
  simp only [map_sum,wave_conj]

lemma ram_norm_lag {q K : ℕ} (hq : Squarefree q) (hqo : Odd q)
    (m n : Fin K) (he : m≠n) :
    ‖ram q (shFreq m-shFreq n)‖ = |(ram q ((2^(max m.val n.val-min m.val n.val)-1:ℕ):ℤ)).re| := by
  have hpos : 0<q := Nat.pos_of_ne_zero hq.ne_zero
  have hR (x : ℕ) : ‖ram q (x:ℤ)‖=|(ram q (x:ℤ)).re| := by
    have hh : ram q (x:ℤ)=((ram q (x:ℤ)).re:ℂ) := by
      apply Complex.ext
      · simp
      · rw [ram_nat_real _ _ hpos,Complex.ofReal_im]
    exact congrArg norm hh |>.trans (Complex.norm_real _)
  have ha (a b : Fin K) (hab : a.val≤b.val) :
      shFreq b-shFreq a=((2^((a.val+1)+(b.val-a.val))-2^(a.val+1):ℕ):ℤ) := by
    have hh : (a.val+1)+(b.val-a.val)=b.val+1 := by omega
    unfold shFreq
    rw [hh,Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega : a.val+1≤b.val+1))]
  by_cases h : m.val≤n.val
  · rw [max_eq_right h,min_eq_left h,show shFreq m-shFreq n=-(shFreq n-shFreq m) by ring,ram_neg,Complex.norm_conj,ha m n h,ram_shift_lag hq hqo]
    exact hR _
  · have h' := (le_of_not_ge h : n.val≤m.val)
    rw [max_eq_left h',min_eq_right h',ha n m h',ram_shift_lag hq hqo]
    exact hR _

lemma sqfreeRam_norm_zero {q : ℕ} (hq : Squarefree q) :
    ‖ram q 0‖=(q.totient:ℝ) := by
  have h0 : (0:ℤ)=((0:ℕ):ℤ) := rfl
  rw [h0,squarefree_ram_product hq,totient_squarefree hq,Complex.norm_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  simp only [dvd_zero,ite_true]
  calc
    ‖(p:ℂ)-1‖ = ‖Complex.ofReal ((p:ℝ)-1)‖ := by congr 1; push_cast; rfl
    _ = (p:ℝ)-1 := (Complex.norm_real _).trans (Real.norm_of_nonneg (sub_nonneg.mpr hp1))

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ram_norm_lag
