import GBLinnikMajorAnalyticCompactAggregate
import GBLinnikMajorAnalyticCompactPrimePower

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactDiscrete
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactAggregate
noncomputable section

def oddError (N q : ℕ) (a β : ℝ) : ℂ :=
    oddPrime N (a/q+β) - moebiusRatio q*discreteMain N β

def offsetError (N q : ℕ) (a β : ℝ) : ℂ :=
    oddPrime N (a/q+β+1/2) - moebiusRatio (2*q)*discreteMain N β

theorem twin_exact (N q : ℕ) (hq : Odd q) (a β : ℝ) :
    offsetError N q a β = -oddError N q a β := by
  unfold offsetError oddError
  rw [moebiusRatio_double hq,oddPrime_half]
  ring

theorem twin_energy (N q : ℕ) (hq : Odd q) (a L : ℝ) :
    (∫ β in -L..L, ‖oddError N q a β‖^2+‖offsetError N q a β‖^2) =
      2*(∫ β in -L..L, ‖oddError N q a β‖^2) := by
  simp_rw [twin_exact N q hq,norm_neg,← two_mul]
  exact intervalIntegral.integral_const_mul _ _

theorem twin_at_reduced_fraction {q a : ℕ} (hq : Odd q) (ha : a.Coprime q) :
    (2*a+q).Coprime (2*q) := by
  apply Nat.Coprime.mul_right
  · apply Nat.coprime_two_right.mpr
    obtain ⟨j,hj⟩ := hq
    exact ⟨a+j,by omega⟩
  · have hc := Nat.coprime_two_left.mpr hq
    simpa using (hc.mul_left ha)

theorem twin_argument {q : ℕ} (hq : 0<q) (a β : ℝ) :
    a/q+β+1/2=(2*a+q)/(2*q)+β := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  field_simp [hq']
  <;> ring

open GBLinnikMajorAnalyticCompactGauss
open GBLinnikMajorAnalyticCompactCorrections
open GBLinnikMajorAnalyticCompactFullQ
open GBLinnikMajorAnalyticCompactUniform (cap)
open GBLinnikMajorAnalyticCompactArcTriangle
open GBLinnikMajorAnalyticCompactAssembly GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactProfile (shiftRate)

def oddLambda (N : ℕ) (β : ℝ) : ℂ := compactPrime N β-bad N 2 0 β

lemma oddLambda_eq (N : ℕ) (β : ℝ) :
    oddLambda N β = ∑ n ∈ Ico 1 (N+1), if Odd n then sineCoeff N n*GBLinnikFourier.wave (n:ℤ) β else 0 := by
  unfold oddLambda compactPrime bad
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [Nat.cast_zero,zero_div,zero_add,Nat.coprime_two_right]
  by_cases ho : Odd n <;> simp [ho]

lemma oddLambda_half (N : ℕ) (β : ℝ) :
    oddLambda N (β+1/2) = -oddLambda N β := by
  simp_rw [oddLambda_eq]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  by_cases ho : Odd n
  · rw [if_pos ho,if_pos ho,wave_add_arg,wave_half_odd ho]
    ring
  · rw [if_neg ho,if_neg ho,neg_zero]

def oddLambdaCentered {q : ℕ} (N : ℕ) (a : ZMod q) (β : ℝ) : ℂ :=
    oddLambda N ((a.val:ℝ)/q+β)-moebiusRatio q*discreteMain N β

lemma evenCorrection_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hN : 0<N) {L : ℝ} (hL : 0≤L) :
    arcNorm s L (fun a β => -bad N 2 0 ((a.val:ℝ)/q+β)) ≤
      √(q:ℝ)*√(2*L)*Real.log (N:ℝ) := by
  have hL0 : -L≤L := by linarith
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hb (x : ℝ) : ‖bad N 2 0 x‖≤Real.log (N:ℝ) := by
    have h := bad_norm_le (q:=2) hN 0 x
    have hP : (2:ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    simpa [boundLevel,hP] using h
  unfold arcNorm
  rw [intervalIntegral.integral_of_le hL0]
  apply (Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (g:=fun _ : ℝ => (q:ℝ)*(Real.log (N:ℝ))^2)
    (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (ae_of_all _ fun x => ?_))).trans_eq
  · rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0≤L- -L),show L- -L=2*L by ring,
      Real.sqrt_mul (show 0≤2*L by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hlog]
    ring
  · calc
      _ ≤ ∑ _a ∈ s, (Real.log (N:ℝ))^2 := by
        apply sum_le_sum
        intro a _
        rw [norm_neg]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb _) 2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hh : s.card≤q := by simpa using card_le_univ s
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

theorem oddLambda_arc_triangle {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hN : 0<N) {L : ℝ} (hL : 0≤L) :
    arcNorm s L (oddLambdaCentered N) ≤ arcNorm s L (discreteCentered N) +
      √(q:ℝ)*√(2*L)*Real.log (N:ℝ) := by
  have hcc (a : ZMod q) : Continuous (discreteCentered N a) := by
    unfold discreteCentered
    apply Continuous.sub
    · unfold compactPrime
      apply continuous_finsetSum
      intro n _
      have hw : Continuous (fun β : ℝ => GBLinnikFourier.wave (n:ℤ) ((a.val:ℝ)/q+β)) := by
        unfold GBLinnikFourier.wave
        fun_prop
      exact continuous_const.mul hw
    · apply continuous_const.mul
      unfold discreteMain
      apply continuous_finsetSum
      intro n _
      have hw : Continuous (GBLinnikFourier.wave ((n+1:ℕ):ℤ)) := by unfold GBLinnikFourier.wave; fun_prop
      exact continuous_const.mul hw
  have hc (a : ZMod q) : Continuous (fun β => -bad N 2 0 ((a.val:ℝ)/q+β)) :=
    ((bad_continuous (N:=N) (0:ZMod 2)).comp (continuous_const.add continuous_id)).neg
  have he (a : ZMod q) (β : ℝ) : oddLambdaCentered N a β =
      discreteCentered N a β + -bad N 2 0 ((a.val:ℝ)/q+β) := by
    unfold oddLambdaCentered oddLambda discreteCentered
    ring
  unfold arcNorm
  simp_rw [he]
  exact (arc_triangle s hL _ _ hcc hc).trans (add_le_add le_rfl (evenCorrection_arc s hN hL))


open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticPoissonActual (D six_le_D)
lemma gamma_plus_three_corrections_scale {q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) :
    √(energyScale q U*2.088^2)+(3/10)*√U ≤
       (2.0069*√(19.8664:ℝ))*√U*D q U 0 := by
  have hU0 : 0≤U := by linarith
  have hD := six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  have hD0 : 0≤D q U 0 := by linarith
  have hS1 : √(17:ℝ)≤4.124 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hS2 : 4.45≤√(19.8664:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hF : √(energyScale q U*2.088^2)=√(17:ℝ)*√U*D q U 0*2.088 := by
    unfold energyScale
    rw [Real.sqrt_mul (show 0≤17*U*D q U 0^2 by positivity),
      Real.sqrt_mul (show 0≤17*U by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤17),
      Real.sqrt_sq hD0,Real.sqrt_sq (by norm_num : (0:ℝ)≤2.088)]
  rw [hF]
  have hs : (√(17:ℝ)*2.088)*D q U 0+3/10 ≤ (2.0069*√(19.8664:ℝ))*D q U 0 := by
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS1 (show (0:ℝ)≤2.088 by norm_num)) hD0
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 (show (0:ℝ)≤2.0069 by norm_num)) hD0
    nlinarith only [hm1,hm2,hD]
  convert mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg U) using 1 <;> ring



theorem oddLambda_arc_paper_budget {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) (hGRH : rightNonvanishing)
    (hN : 10^20≤N) (hq : q≤2^100)
    {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U) (hYU : (q:ℝ)*U≤Y)
    (hUx : U≤(N:ℝ)^(1/4:ℝ))
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    arcNorm s L (oddLambdaCentered N) ≤ √(q:ℝ)*localBound N q L U Y := by
  have hN0 : 0<N := by omega
  have hS := GBLinnikMajorAnalyticCompactAbsorb.correction_small (q:=q) hN hq hL hU hV
  have hJ := discrete_small hN hL hU hUx hV
  have hK := GBLinnikMajorAnalyticCompactAbsorb.correction_small (q:=2) hN (by norm_num) hL hU hV
  have hp : (2:ℕ).primeFactors={2} := Nat.Prime.primeFactors Nat.prime_two
  have hEven : √(2*L)*Real.log (N:ℝ) ≤ (1/10)*√U := by
    have hk0 : 0≤√(2*L)*Real.log (N:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hN0))
    unfold boundLevel at hK
    simp only [hp,Finset.card_singleton,Nat.cast_one,one_mul] at hK
    linarith
  have hg := gamma_plus_three_corrections_scale (q:=q) hU
  have hW := GBLinnikMajorAnalyticCompactBudgetCompare.vert_major_budget (N:=N) hN0 hU hYU
  have hA := actual_arc s hGRH hN0 hL hU hV
  have hB := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg (2*L))
  apply (oddLambda_arc_triangle s hN0 hL).trans
  apply (add_le_add (discrete_arc_triangle s hs hN0 hL) le_rfl).trans
  apply (add_le_add (add_le_add hA le_rfl) le_rfl).trans
  rw [Real.sqrt_mul (by positivity : 0≤(q:ℝ))]
  unfold cap localBound
  have ht := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (q:ℝ))
  have hb := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (q:ℝ))
  have hj := mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg (q:ℝ))
  have hx := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg (q:ℝ))
  have hy := mul_le_mul_of_nonneg_left hEven (Real.sqrt_nonneg (q:ℝ))
  nlinarith only [ht,hb,hj,hx,hy]

theorem oddLambda_major_energy {N Q : ℕ} [NeZero Q] (hGRH : rightNonvanishing)
    (hN : 10^20≤N) (hQ : Q≤2^100)
    {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U) (hYU : (Q:ℝ)*U≤Y)
    (hUx : U≤(N:ℝ)^(1/4:ℝ))
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (s : ∀ j : Fin ((Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1)) :
    2*(∑ j, (arcNorm (s j) L (oddLambdaCentered N))^2) ≤
      2*((((Q+1)/2:ℕ):ℝ)^2)*(localBound N Q L U Y)^2 := by
  have hOne (j : Fin ((Q+1)/2)) :
      (arcNorm (s j) L (oddLambdaCentered N))^2 ≤ (2*(j.val:ℝ)+1)*(localBound N Q L U Y)^2 := by
    let q := 2*j.val+1
    letI : NeZero q := ⟨by unfold q; omega⟩
    have hqQ : q≤Q := by have := j.isLt; unfold q; omega
    have hqQ' : (q:ℝ)≤Q := by exact_mod_cast hqQ
    have hqYU : (q:ℝ)*U≤Y := (mul_le_mul_of_nonneg_right hqQ' (by linarith)).trans hYU
    have hE := oddLambda_arc_paper_budget (s j) (hs j) hGRH hN (hqQ.trans hQ) hL hU hqYU hUx hV
    have he := hE.trans (mul_le_mul_of_nonneg_left
      (localBound_mono (N:=N) (L:=L) (Y:=Y) (show 0<U by linarith) hqQ) (Real.sqrt_nonneg (q:ℝ)))
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
    push_cast at h
    exact h
  have hSum := sum_le_sum (s:=Finset.univ) (fun j _ => hOne j)
  rw [← sum_mul,odd_weight_sum] at hSum
  linarith only [hSum]

end
end GBLinnikMajorAnalyticCompactTwins
#print axioms GBLinnikMajorAnalyticCompactTwins.twin_energy
#print axioms GBLinnikMajorAnalyticCompactTwins.twin_at_reduced_fraction

#print axioms GBLinnikMajorAnalyticCompactTwins.oddLambda_arc_triangle

#print axioms GBLinnikMajorAnalyticCompactTwins.oddLambda_major_energy
