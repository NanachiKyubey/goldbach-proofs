import GBLinnikMajorAnalyticCompactPerQ

open MeasureTheory Complex Finset Set
namespace GBLinnikMajorAnalyticCompactUniform
set_option maxHeartbeats 1500000
open GBLinnikMajorAnalyticCompactL2 GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticPoissonActual (D six_le_D)
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikMajorAnalyticCompactRemainder (pref_pos)
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikMajorAnalyticCompactPerQ
open Classical GBLinnikFourier

noncomputable section

lemma main_continuous : Continuous GBLinnikMajorAnalyticCompactTransfer.main := by
  unfold GBLinnikMajorAnalyticCompactTransfer.main
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous (fun p : ℝ×ℝ => (↑(Real.sin (Real.pi*p.2)^2):ℂ) *
      GBLinnikMajorAnalyticFourierTransfer.osc (p.1*p.2)) := by
    unfold GBLinnikMajorAnalyticFourierTransfer.osc
    fun_prop
  have hh := continuous_parametric_integral_of_continuous (μ:=volume) (s:=Icc (0:ℝ) 1)
    (f:=fun δ x : ℝ => (↑(Real.sin (Real.pi*x)^2):ℂ)*GBLinnikMajorAnalyticFourierTransfer.osc (δ*x)) hc isCompact_Icc
  simpa only [MeasureTheory.integral_Icc_eq_integral_Ioc] using hh

lemma center_continuous {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (centered χ N) := by
  have hC : Continuous (GBLinnikMajorAnalyticCompactTransfer.compact N q χ) := by
    unfold GBLinnikMajorAnalyticCompactTransfer.compact
    apply continuous_finsetSum
    intro n _
    have hW : Continuous (wave (n:ℤ)) := by
      unfold wave
      fun_prop
    exact (continuous_const.mul hW).mul continuous_const
  unfold centered
  by_cases hh : χ=1
  · simp only [if_pos hh]
    exact hC.sub (continuous_const.mul (main_continuous.comp (continuous_const.mul continuous_id)))
  · simpa only [if_neg hh, sub_zero] using hC

def cap (N q : ℕ) (L U : ℝ) : ℝ := √(energyScale q U*2.088^2)+vert N q U*√(2*L)

lemma cap_mono {N d q : ℕ} [NeZero d] {L U : ℝ} (hU : 60≤U) (hd : d≤q) :
    cap N d L U ≤ cap N q L U := by
  have hU0 : 0<U := by linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast NeZero.pos d
  have hq : (d:ℝ)≤q := by exact_mod_cast hd
  have hD : D d U 0 ≤ D q U 0 := by
    unfold D
    exact add_le_add (add_le_add (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right hq hU0.le)) le_rfl) le_rfl
  have hg := six_le_D (q:=d) hU (by norm_num : (0:ℝ)≤0)
  unfold cap energyScale vert
  have hdsq := pow_le_pow_left₀ (show 0≤D d U 0 by linarith) hD 2
  have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdsq (show 0≤17*U by positivity)) (show (0:ℝ)≤2.088^2 by norm_num))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (show 0≤(21/2)*pref*(paramN N)^(-(1/4:ℝ))*√U by
      unfold paramN
      positivity [pref_pos])) (show (0:ℝ)≤2.088 by norm_num)) (Real.sqrt_nonneg (2*L))
  exact add_le_add h1 h2

lemma primitive_cap {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (hN : 0<N)
    {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    √(∫ β in -L..L, ‖centered χ N β‖^2) ≤ cap N q L U := by
  by_cases hh : χ=1
  · have hq : q=1 := ((DirichletCharacter.isPrimitive_def χ).mp hp).symm.trans
      ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp hh)
    subst q
    subst χ
    exact principal_l2 hGRH hN hL hU hV
  · exact primitive_l2 χ hh hp hGRH hN hL hU hV

lemma conductor_neZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor :=
  ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩

def primitiveCentered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) : ℂ :=
  letI := conductor_neZero χ
  centered χ.primitiveCharacter N β

/-- End-to-end numerical energy coefficient, before adding the separate
nonunit and induction corrections. Reduced numerator sets are arbitrary. -/
theorem primitive_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hGRH : rightNonvanishing) (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    (∫ β in -L..L, ∑ a ∈ s, angleEnergy a (fun χ => primitiveCentered χ N β)) ≤
      (q:ℝ)*(cap N q L U)^2 := by
  apply arc_energy s hL
  · intro χ
    letI := conductor_neZero χ
    exact ((center_continuous χ.primitiveCharacter).norm.pow 2).intervalIntegrable _ _
  · intro χ
    letI := conductor_neZero χ
    have h := (primitive_cap χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hGRH hN hL hU hV).trans
      (cap_mono hU (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))] at hs
    exact hs

end
end GBLinnikMajorAnalyticCompactUniform
#print axioms GBLinnikMajorAnalyticCompactUniform.primitive_arc
