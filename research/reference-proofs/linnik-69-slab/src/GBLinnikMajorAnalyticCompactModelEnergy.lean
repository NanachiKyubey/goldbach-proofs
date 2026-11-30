import GBLinnikMajorAnalyticCompactSineEnergy
import GBLinnikMajorAnalyticCompactNormalization

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticCompactModelEnergy
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactSineEnergy (model_energy)
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikFourier

noncomputable section

lemma card_reduced {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) : s.card≤q.totient := by
  let J (a : ↥s) : IsUnit (a.val : ZMod q) := by
    rw [← ZMod.natCast_zmod_val a.val]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hs _ a.property)
  let f : ↥s → (ZMod q)ˣ := fun a => (J a).unit
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (J a).unit_spec.symm.trans ((congrArg (fun u : (ZMod q)ˣ => (u:ZMod q)) h).trans (J b).unit_spec)
  simpa only [Fintype.card_coe,ZMod.card_units_eq_totient] using Fintype.card_le_of_injective f hf

def modelWeight (q : ℕ) : ℝ := if Squarefree q then (q.totient:ℝ)⁻¹ else 0

lemma reduced_model_coeff {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) : (s.card:ℝ)*‖moebiusRatio q‖^2≤modelWeight q := by
  classical
  have hc : (s.card:ℝ)≤q.totient := by exact_mod_cast card_reduced s hs
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hM : ‖(ArithmeticFunction.moebius q:ℂ)‖ = if Squarefree q then 1 else 0 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius (n:=q)
  unfold moebiusRatio modelWeight
  rw [norm_div,hM,Complex.norm_natCast]
  by_cases h : Squarefree q
  · simp only [if_pos h]
    apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
    field_simp
  · simp [h]

lemma disc_periodic (N : ℕ) : Function.Periodic (discreteMain N) 1 := by
  intro β
  unfold discreteMain
  simp_rw [wave_add_arg]
  have h1 (k : ℤ) : wave k 1 = 1 := by
    unfold wave
    simp only [Complex.ofReal_one,mul_one]
    rw [show (2:ℂ)*↑Real.pi*Complex.I*(k:ℂ) = (k:ℂ)*(2*↑Real.pi*Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [h1,mul_one]

theorem model_arc_energy {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) (hN : 2<N) {L : ℝ} (hL : 0≤L) (hL2 : 2*L≤1) :
    (∫ β in -L..L, ∑ _a ∈ s, ‖moebiusRatio q*discreteMain N β‖^2) ≤
      modelWeight q*((3:ℝ)*N/8) := by
  have hc : Continuous (discreteMain N) := by
    unfold discreteMain
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (wave ((n+1:ℕ):ℤ)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  have h0 : -L≤L := by linarith
  have hI : IntervalIntegrable (fun β => ‖discreteMain N β‖^2) volume (-L) (-L+1) :=
    (hc.norm.pow 2).intervalIntegrable _ _
  have hs0 : Ioc (-L) L⊆Ioc (-L) (-L+1) := Ioc_subset_Ioc_right (by linarith)
  have hD : (∫ β in -L..L, ‖discreteMain N β‖^2)≤(3:ℝ)*N/8 := by
    rw [intervalIntegral.integral_of_le h0,← model_energy hN]
    have hp : Function.Periodic (fun β => ‖discreteMain N β‖^2) 1 := by
      intro β
      change ‖discreteMain N (β+1)‖^2=‖discreteMain N β‖^2
      rw [disc_periodic N β]
    rw [← zero_add (1:ℝ),← hp.intervalIntegral_add_eq (-L) 0,
      intervalIntegral.integral_of_le (by linarith : -L≤ -L+1)]
    exact setIntegral_mono_set hI.1 (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hs0)
  simp_rw [sum_const,nsmul_eq_mul,norm_mul,mul_pow, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hC := reduced_model_coeff s hs
  exact mul_le_mul hC hD (intervalIntegral.integral_nonneg h0 fun _ _ => sq_nonneg _) (by unfold modelWeight; split_ifs <;> positivity)

theorem model_odd_twin_energy {N Q : ℕ} (hN : 2<N)
    {L : ℝ} (hL : 0≤L) (hL2 : 2*L≤1)
    (s : ∀ j : Fin ((Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1)) :
    2*(∑ j, ∫ β in -L..L, ∑ _a ∈ s j,
      ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2)/((3:ℝ)*N/4) ≤
      ∑ j : Fin ((Q+1)/2), modelWeight (2*j.val+1) := by
  have hOne (j : Fin ((Q+1)/2)) :
      (∫ β in -L..L, ∑ _a ∈ s j, ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2) ≤
      modelWeight (2*j.val+1)*((3:ℝ)*N/8) := by
    haveI : NeZero (2*j.val+1) := ⟨by omega⟩
    exact model_arc_energy (s j) (hs j) hN hL hL2
  have hSum := sum_le_sum (s:=Finset.univ) (fun j _ => hOne j)
  rw [← sum_mul] at hSum
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hSum]


end
end GBLinnikMajorAnalyticCompactModelEnergy
#print axioms GBLinnikMajorAnalyticCompactModelEnergy.model_arc_energy

#print axioms GBLinnikMajorAnalyticCompactModelEnergy.model_odd_twin_energy
