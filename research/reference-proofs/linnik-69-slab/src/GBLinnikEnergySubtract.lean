import GBLinnikWeightedEnergyCharges
import GBLinnikWeightedModelRam
import GBLinnikMajorAnalyticCompactMersennePacket

open MeasureTheory Set Finset Real
noncomputable section
namespace GBLinnikEnergySubtract
open GBLinnikWeightedEnergyCharges GBLinnikWeightedCorrelation GBLinnikWeightedModelEnergy GBLinnikWeightedModelRam
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikSlabs
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikOuterActual
open scoped ComplexConjugate

def signedModel (Q h : ℕ) : ℝ :=
  ∑ j : Fin ((Q+1)/2), ‖moebiusRatio (2*j.val+1)‖^2 * (ram (2*j.val+1) (h:ℤ)).re

def osc (N h : ℕ) : ℝ := (rhoTransform N (h:ℤ)).re

private theorem rho_neg_re (N : ℕ) (z : ℤ) :
    (rhoTransform N (-z)).re = (rhoTransform N z).re := by
  unfold rhoTransform
  have he : (∫ β in -(1/2:ℝ)..1/2, (rho N β:ℂ)*GBLinnikFourier.wave (-z) β) =
    conj (∫ β in -(1/2:ℝ)..1/2,(rho N β:ℂ)*GBLinnikFourier.wave z β) := by
    have hh : -(1/2:ℝ) ≤ 1/2 := by norm_num
    simp only [intervalIntegral.integral_of_le hh, ← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro b hb
    change (rho N b:ℂ)*GBLinnikFourier.wave (-z) b =
      conj ((rho N b:ℂ)*GBLinnikFourier.wave z b)
    rw [map_mul, Complex.conj_ofReal, GBLinnikMajorAnalyticCompactPrimePower.wave_conj]
  rw [he,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.conj_re]

private theorem pointPair {K Q N : ℕ} (i j : Fin K) (w : ℝ) :
    let h := max (freq i) (freq j)-min (freq i) (freq j)
    let z := shFreq i-shFreq j
    ((w:ℂ) * ram (2*Q+1) z * rhoTransform N z).re =
      w * (ram (2*Q+1) (h:ℤ)).re * osc N h := by
  intro h z
  have hpos : 0<2*Q+1 := by omega
  have hh : z=(h:ℤ) ∨ z=-(h:ℤ) := by
    unfold z h shFreq freq
    push_cast [Nat.cast_sub (min_le_max ..)]
    omega
  rcases hh with hh|hh
  · rw [hh]
    simp [Complex.mul_re,Complex.mul_im,ram_nat_real _ _ hpos,osc]
  · rw [hh,ram_neg]
    have h0 := ram_nat_real (2*Q+1) h hpos
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
      Complex.conj_im,h0,zero_mul,mul_zero,add_zero,sub_zero,neg_zero]
    rw [rho_neg_re]
    rfl

set_option maxHeartbeats 2000000 in
theorem normalized_model {N Q : ℕ} (hN : 0<N) :
    completedEnergy N Q = ((3/4:ℝ)*N) *
      rowSum N (slab N) (fun h => signedModel Q h * osc N h) := by
  rw [completed_eq hN]
  congr 1
  unfold FPair rowSum signedModel
  simp only [Complex.re_sum]
  simp_rw [pointPair]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  ring

/-- Compare the normalized actual and model energy with pairwise caps.
The weights are exactly the chosen Fejér pair weights, not independent
bounds or replacement densities. -/
theorem actual_minus_model {N Q : ℕ} {L B : ℝ} (hN : 0<N)
    (C : ℕ→ℝ)
    (hC : ∀ i j : Fin (slab N),
       let h := max (freq i) (freq j)-min (freq i) (freq j)
       corr N h/((3/4:ℝ)*N)-signedModel Q h*osc N h ≤ C h)
    (hB : rowSum N (slab N) C ≤ B) :
    (E N (Ioc (-L) (1-L))-completedEnergy N Q)/((3/4:ℝ)*N) ≤ B := by
  let R := (3/4:ℝ)*N
  have hR : R≠0 := by unfold R; positivity
  have hM := normalized_model (Q:=Q) hN
  rw [actual_energy_eq,hM]
  have he : (rowSum N (slab N) (corr N) -
      R*rowSum N (slab N) (fun h=>signedModel Q h*osc N h))/R =
      rowSum N (slab N) (fun h=>corr N h/R-signedModel Q h*osc N h) := by
    have hs (A B : ℕ→ℝ) : rowSum N (slab N) (fun h => A h-B h) =
        rowSum N (slab N) A-rowSum N (slab N) B := by
      unfold rowSum
      simp_rw [mul_sub,Finset.sum_sub_distrib]
    have hd (A : ℕ→ℝ) : rowSum N (slab N) (fun h => A h/R) = rowSum N (slab N) A/R := by
      unfold rowSum
      simp_rw [Finset.sum_div,mul_div_assoc]
    rw [sub_div,show R*rowSum N (slab N) (fun h => signedModel Q h*osc N h)/R =
      rowSum N (slab N) (fun h => signedModel Q h*osc N h) by field_simp,←hd,←hs]
  change _ / R≤B
  rw [show ((3/4:ℝ)*N)=R by rfl,he]
  exact (rowSum_mono _ _ hC).trans hB

theorem offdiag_scalar {A S R ρ c trunc err rmax : ℝ}
    (hA : A≤c*S) (hTrunc : |S-R|≤trunc) (hR : |R|≤rmax)
    (hρ : 0≤1-ρ) (hErr : 1-ρ≤err) :
    A-R*ρ≤(c-1)*S+trunc+err*rmax := by
  have h1 := (le_abs_self (S-R)).trans hTrunc
  have h2 := mul_le_mul (hErr) hR (abs_nonneg _) (hρ.trans hErr)
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self R) hρ
  nlinarith only [hA,h1,h2,h3]

#print axioms normalized_model
#print axioms actual_minus_model
#print axioms offdiag_scalar
end GBLinnikEnergySubtract
