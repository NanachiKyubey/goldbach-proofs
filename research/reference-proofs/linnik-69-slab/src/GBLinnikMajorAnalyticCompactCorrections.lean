import GBLinnikMajorAnalyticCompactUniform

open MeasureTheory Complex Set Finset
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactCorrections
open GBLinnikMajorAnalyticCompactUniform GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactPerQ GBLinnikMajorAnalyticCompactParseval
open GBLinnikMajorAnalyticCompactGauss GBLinnikMajorAnalyticCompactInduced
open GBLinnikFourier
noncomputable section

def errorLevel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) : ℂ :=
  centered χ N β-primitiveCentered χ N β

def boundLevel (q N : ℕ) : ℝ := (q.primeFactors.card:ℝ)*Real.log (N:ℝ)

theorem induction_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hN : 0<N) {L : ℝ} (hL : 0≤L) :
    (∫ β in -L..L, ∑ a ∈ s, angleEnergy a (fun χ => errorLevel χ N β)) ≤
      (q:ℝ)*(2*L)*(boundLevel q N)^2 := by
  rw [mul_assoc]
  apply arc_energy s hL
  · intro χ
    letI := conductor_neZero χ
    exact (((center_continuous χ).sub (center_continuous χ.primitiveCharacter)).norm.pow 2).intervalIntegrable _ _
  · intro χ
    letI := conductor_neZero χ
    have h0 : -L≤L := by linarith
    have hB (β : ℝ) : ‖errorLevel χ N β‖^2 ≤ (boundLevel q N)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (centered_induction_bound χ hN β) 2
    have hI : IntervalIntegrable (fun β => ‖errorLevel χ N β‖^2) volume (-L) L :=
      (((center_continuous χ).sub (center_continuous χ.primitiveCharacter)).norm.pow 2).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on h0 hI intervalIntegrable_const (fun β _ => hB β)
    simpa [intervalIntegral.integral_const,show L - -L = 2*L by ring, smul_eq_mul] using h

theorem bad_norm_le {q N : ℕ} [NeZero q] (hN : 0<N) (a : ℕ) (β : ℝ) :
    ‖bad N q a β‖ ≤ boundLevel q N := by
  apply le_trans _ (nonunitMass_le hN)
  unfold bad nonunitMass
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  by_cases h : n.Coprime q
  · rw [if_pos h,if_pos h,norm_zero]
  rw [if_neg h,if_neg h]
  have hw : ‖wave (n:ℤ) ((a:ℝ)/q+β)‖=1 := by
    unfold wave
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  unfold sineCoeff
  rw [norm_mul,norm_mul,hw,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (Real.sin_sq_le_one _)

theorem bad_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hN : 0<N) {L : ℝ} (hL : 0≤L) :
    (∫ β in -L..L, ∑ a ∈ s, ‖bad N q a.val β‖^2) ≤
      (q:ℝ)*(2*L)*(boundLevel q N)^2 := by
  have h0 : -L≤L := by linarith
  have hB (β : ℝ) : (∑ a ∈ s, ‖bad N q a.val β‖^2) ≤ (q:ℝ)*(boundLevel q N)^2 := by
    calc
      _ ≤ ∑ _a ∈ s, (boundLevel q N)^2 :=
        sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (bad_norm_le hN a.val β) 2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hh : s.card≤q := by simpa using card_le_univ s
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)
  rw [intervalIntegral.integral_of_le h0]
  have hx := integral_mono_of_nonneg
    (μ:=volume.restrict (Ioc (-L) L))
    (f:=fun β => ∑ a ∈ s, ‖bad N q a.val β‖^2)
    (g:=fun _ => (q:ℝ)*(boundLevel q N)^2)
    (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by exact integrableOn_const (measure_Ioc_lt_top.ne))
    (ae_of_all _ hB)
  apply hx.trans_eq
  rw [setIntegral_const,smul_eq_mul, measureReal_def,Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith : 0≤L- -L)]
  ring

def mix {q : ℕ} [NeZero q] (a : ZMod q) (x : DirichletCharacter ℂ q → ℂ) : ℂ :=
    (∑ χ, gaussMatrix a χ*x χ)/(q.totient:ℂ)

def centeredPrime {q : ℕ} [NeZero q] (N : ℕ) (a : ZMod q) (β : ℝ) : ℂ :=
  compactPrime N ((a.val:ℝ)/q+β) -
    gaussMatrix a (1 : DirichletCharacter ℂ q)/(q.totient:ℂ) *
      (N:ℂ)*GBLinnikMajorAnalyticCompactTransfer.main ((N:ℝ)*β)

theorem actual_decomposition {q : ℕ} [NeZero q] (N : ℕ) (a : ZMod q) (β : ℝ) :
    centeredPrime N a β =
      mix a (fun χ => primitiveCentered χ N β) +
      mix a (fun χ => errorLevel χ N β) + bad N q a.val β := by
  have hg : phase q (a.val) = fun u => ZMod.stdAddChar (a*u) := by
    funext u
    rw [packet_phase,ZMod.natCast_zmod_val]
  have h := centered_gauss (q:=q) N a.val β
  rw [hg] at h
  unfold centeredPrime gaussMatrix
  rw [h]
  unfold mix errorLevel gaussMatrix
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  ring


end
end GBLinnikMajorAnalyticCompactCorrections
#print axioms GBLinnikMajorAnalyticCompactCorrections.induction_arc
#print axioms GBLinnikMajorAnalyticCompactCorrections.bad_arc
