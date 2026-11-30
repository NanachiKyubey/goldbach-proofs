import GBLinnikMajorAnalyticCompactNonPrincipal

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikMinor GBLinnikWeights
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)

noncomputable section

lemma wave_chord_le (n : ℕ) (β : ℝ) :
    ‖wave (n:ℤ) β-1‖≤2*Real.pi*(n:ℝ)*|β| := by
  have he : wave (n:ℤ) β = Complex.exp (Complex.I * ((2*Real.pi*(n:ℝ)*β:ℝ):ℂ)) := by
    unfold wave
    push_cast
    congr 1
    ring
  rw [he]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(n:ℝ)*β)).trans_eq
    (by simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg Real.pi_pos.le,(abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n))]; norm_num)

lemma shifted_beta_lipschitz {K : ℕ} (hK : 4≤K) (x β : ℝ) :
    ‖shiftSpectrum K (x+β)-shiftSpectrum K x‖ ≤
      ((7:ℝ)*Real.pi*2^K/(3*((K-2:ℕ):ℝ)))*|β| := by
  unfold shiftSpectrum GBLinnikCircle.spectrum
  rw [←Finset.sum_sub_distrib]
  have he (m : Fin K) :
      (weight K m:ℂ)*wave ((2^(m.val+1):ℕ):ℤ) (x+β) -
      (weight K m:ℂ)*wave ((2^(m.val+1):ℕ):ℤ) x =
      ((weight K m:ℂ)*wave ((2^(m.val+1):ℕ):ℤ) x)*
        (wave ((2^(m.val+1):ℕ):ℤ) β-1) := by rw [wave_add_arg]; ring
  simp_rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul,GBLinnikMajor.wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg _ _)]
  calc
    _ ≤ ∑ m : Fin K, weight K m * (2*Real.pi*((2^(m.val+1):ℕ):ℝ)*|β|) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (wave_chord_le _ _) (weight_nonneg _ _)
    _ = (2*Real.pi*|β|)*moment1 K := by
      unfold moment1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      push_cast
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (moment1_le hK) (by positivity : 0≤2*Real.pi*|β|)
      convert h using 1
      ring

def zoneSlope (K : ℕ) (c : ℝ) : ℝ := 7*Real.pi*c/(3*((K-2:ℕ):ℝ))

lemma zone_radius {K N : ℕ} (hK : 4≤K) (hN : 0<N) {c : ℝ}
    (hc : 0≤c) (hC : (2:ℝ)^K≤c*N) (x β : ℝ) :
    ‖shiftSpectrum K (x+β)-shiftSpectrum K x‖ ≤ zoneSlope K c*|(N:ℝ)*β| := by
  have hh := shifted_beta_lipschitz hK x β
  have hden : 0<((K-2:ℕ):ℝ) := by exact_mod_cast (show 0<K-2 by omega)
  refine hh.trans ?_
  unfold zoneSlope
  have hn : (0:ℝ)≤N := Nat.cast_nonneg _
  rw [abs_mul,abs_of_nonneg hn]
  have ht := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity : 0≤7*Real.pi))
      (by positivity : 0≤3*((K-2:ℕ):ℝ))) (abs_nonneg β)
  convert ht using 1 <;> ring

def zonePower (d : ℕ) (z : ℂ) (δ : ℝ) : ℝ :=
  (min 1 (‖z‖+δ))^(12-d) *
    (min 1 ((5/4)*(‖z-1/5‖+δ)))^d

lemma angular_zone {K N d q a : ℕ} (hK : 4≤K) (hN : 0<N)
    {c u β : ℝ} (hc : 0≤c) (hC : (2:ℝ)^K≤c*N) (hu : |(N:ℝ)*β|≤u) :
    angular K d q a β ≤
      zonePower d (shiftSpectrum K ((a:ℝ)/q)) (zoneSlope K c*u) := by
  let x : ℝ := (a:ℝ)/q
  let z := shiftSpectrum K x
  let y := shiftSpectrum K (x+β)
  let δ := zoneSlope K c*u
  have hδ : 0≤δ := by
    have hu0 := (abs_nonneg _).trans hu
    unfold δ zoneSlope
    positivity
  have hDist : ‖y-z‖≤δ := by
    apply (zone_radius hK hN hc hC x β).trans
    exact mul_le_mul_of_nonneg_left hu (by unfold zoneSlope; positivity)
  have he₁ : ‖y‖≤min 1 (‖z‖+δ) := by
    apply le_min (norm_shift K hK _)
    have h := norm_add_le (y-z) z
    rw [sub_add_cancel] at h
    linarith only [h,hDist]
  have he₂ : ‖(y-1/5)/(4/5:ℂ)‖ ≤ min 1 ((5/4)*(‖z-1/5‖+δ)) := by
    apply le_min (shift_disk K hK _)
    have hn := norm_add_le (y-z) (z-1/5)
    rw [show y-z+(z-1/5)=y-1/5 by ring] at hn
    rw [norm_div,show ‖(4/5:ℂ)‖=(4/5:ℝ) by norm_num]
    linarith only [hn,hDist]
  unfold angular zonePower shiftedPolynomial
  rw [norm_mul,norm_pow,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he₁ _) (pow_le_pow_left₀ (norm_nonneg _) he₂ _)
    (pow_nonneg (norm_nonneg _) _) (pow_nonneg ((norm_nonneg _).trans he₁) _)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angular_zone
