import GBLinnikMajorAnalyticCompactFullQ
import GBLinnikMajorAnalyticCompactBudgetCompare

namespace GBLinnikMajorAnalyticCompactAbsorb
open GBLinnikMajorAnalyticCompactFullQ GBLinnikMajorAnalyticCompactUniform
open GBLinnikMajorAnalyticCompactCorrections GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactProfile (shiftRate shiftRate_pos)
open GBLinnikMajorAnalyticPoissonActual (D six_le_D)
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticCompactBudgetCompare (vert_major_budget)
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

lemma card_le_100 {q : ℕ} [NeZero q] (hq : q≤2^100) : q.primeFactors.card≤100 := by
  have hp : (2:ℕ)^q.primeFactors.card≤q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors,p :=
        Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (hp.trans hq)

lemma correction_small {q N : ℕ} [NeZero q] (hN : 10^20≤N) (hq : q≤2^100)
    {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    2*√(2*L)*boundLevel q N ≤ (1/10)*√U := by
  have hN0 : 0<N := by omega
  have hN' : (10:ℝ)^20≤N := by exact_mod_cast hN
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN0
  have hU0 : 0≤U := by linarith
  let x := (N:ℝ)^(1/4:ℝ)
  have hx4 : x^4=(N:ℝ) := by
    unfold x
    rw [← Real.rpow_natCast,← Real.rpow_mul hNr.le]
    norm_num
  have hx0 : 0<x := by unfold x; positivity
  have hx : 100000≤x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hx0.le (by decide : (4:ℕ)≠0)).mp
    rw [hx4]
    norm_num at hN' ⊢
    exact hN'
  have hlog : Real.log (N:ℝ)≤4*x := by
    have h := Real.log_le_sub_one_of_pos hx0
    rw [show Real.log x = (1/4:ℝ)*Real.log (N:ℝ) from Real.log_rpow hNr _] at h
    linarith
  have hb : boundLevel q N≤400*x := by
    have hcard : (q.primeFactors.card:ℝ)≤100 := by exact_mod_cast card_le_100 hq
    unfold boundLevel
    have ht := mul_le_mul hcard hlog (Real.log_nonneg (by exact_mod_cast hN0)) (by norm_num : (0:ℝ)≤100)
    linarith
  have hl : 2*L≤U/(N:ℝ) := by
    have hlam : 0<paramN N := by unfold paramN; positivity
    have h1 := (div_le_iff₀ hlam).mp
      (show 2*Real.pi*L/paramN N≤U by linarith [shiftRate_pos])
    unfold paramN at h1
    rw [← mul_div_assoc] at h1
    have h2 := (le_div_iff₀ hNr).mp h1
    apply (le_div_iff₀ hNr).2
    nlinarith only [h2,Real.pi_gt_three,mul_nonneg (show 0≤Real.pi-6/5 by linarith [Real.pi_gt_three])
      (show 0≤L*(N:ℝ) by positivity)]
  have hS : √(2*L) ≤ √U/x^2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    rw [div_pow,Real.sq_sqrt hU0,← pow_mul,hx4]
    exact hl
  have hb0 : 0≤boundLevel q N := by unfold boundLevel; exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN0))
  calc
    _ ≤ 2*(√U/x^2)*(400*x) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hb hb0 (by positivity)
    _ = √U*(800/x) := by field_simp [hx0.ne']; ring
    _ ≤ _ := by
      have he : 800/x≤(1/10:ℝ) := (div_le_iff₀ hx0).mpr (by linarith)
      calc
        _ ≤ √U*(1/10:ℝ) := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
        _ = _ := by ring

lemma gamma_plus_correction_scale {q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) :
    √(energyScale q U*2.088^2)+(1/10)*√U ≤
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
  have hs : (√(17:ℝ)*2.088)*D q U 0+1/10 ≤ (2.0069*√(19.8664:ℝ))*D q U 0 := by
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS1 (show (0:ℝ)≤2.088 by norm_num)) hD0
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 (show (0:ℝ)≤2.0069 by norm_num)) hD0
    nlinarith only [hm1,hm2,hD]
  convert mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg U) using 1 <;> ring

theorem actual_arc_paper_budget {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hGRH : rightNonvanishing) (hN : 10^20≤N) (hq : q≤2^100)
    {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U) (hYU : (q:ℝ)*U≤Y)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    arcNorm s L (centeredPrime N) ≤
      √(q:ℝ)*((2.0069*√(19.8664:ℝ))*√U*D q U 0 +
        (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log Y+5))*√U*(paramN N)^(-(1/4:ℝ))*√(2*L)) := by
  have hN0 : 0<N := by omega
  have hS := correction_small (q:=q) hN hq hL hU hV
  have hG := gamma_plus_correction_scale (q:=q) hU
  have hW := vert_major_budget (N:=N) hN0 hU hYU
  have hA := actual_arc s hGRH hN0 hL hU hV
  have hB := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg (2*L))
  apply hA.trans
  rw [Real.sqrt_mul (by positivity : 0≤(q:ℝ))]
  unfold cap
  have hh :
      (√(energyScale q U*2.088^2)+(1/10)*√U) +
        (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log Y+5))*√U*(paramN N)^(-(1/4:ℝ))*√(2*L) ≤ _ :=
    add_le_add hG le_rfl
  have ht := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (q:ℝ))
  have hx := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_rfl : √(energyScale q U*2.088^2) ≤ √(energyScale q U*2.088^2)) hS) hB) (Real.sqrt_nonneg (q:ℝ))
  nlinarith only [ht,hx]


end
end GBLinnikMajorAnalyticCompactAbsorb
#print axioms GBLinnikMajorAnalyticCompactAbsorb.correction_small
#print axioms GBLinnikMajorAnalyticCompactAbsorb.gamma_plus_correction_scale

#print axioms GBLinnikMajorAnalyticCompactAbsorb.actual_arc_paper_budget
