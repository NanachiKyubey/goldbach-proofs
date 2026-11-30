import GBLinnikMajorAnalyticCompactAbsorb
import GBLinnikMajorAnalyticCompactRiemann

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticCompactDiscrete
open GBLinnikMajorAnalyticCompactFullQ GBLinnikMajorAnalyticCompactArcTriangle
open GBLinnikMajorAnalyticCompactAssembly GBLinnikMajorAnalyticCompactCorrections
open GBLinnikMajorAnalyticCompactGauss GBLinnikMajorAnalyticCompactParseval
open GBLinnikMajorAnalyticCompactUniform GBLinnikMajorAnalyticCompactRiemann
open GBLinnikMajorAnalyticCompactProfile (shiftRate shiftRate_pos)
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticPoissonActual (D six_le_D)
open GBLinnikFourier
noncomputable section

def moebiusRatio (q : ℕ) : ℂ :=
    (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)

lemma norm_moebiusRatio (q : ℕ) [NeZero q] : ‖moebiusRatio q‖≤1 := by
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  have ht : 0<(q.totient:ℝ) := by exact_mod_cast hq
  have hq1 : 1≤(q.totient:ℝ) := by exact_mod_cast hq
  have hm : (|(ArithmeticFunction.moebius q:ℝ)|)≤1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  unfold moebiusRatio
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
  exact (div_le_iff₀ ht).mpr (by simpa using hm.trans hq1)

lemma principal_gauss_val {q : ℕ} [NeZero q] (a : ZMod q) (h : a.val.Coprime q) :
    gaussMatrix a (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q:ℂ) := by
  have hg : phase q a.val = fun u => ZMod.stdAddChar (a*u) := by
    funext u
    rw [packet_phase,ZMod.natCast_zmod_val]
  unfold gaussMatrix
  rw [← hg]
  exact GBLinnikMajorAnalyticCompactRamanujan.principal_gauss q a.val h

def discreteCentered {q : ℕ} (N : ℕ) (a : ZMod q) (β : ℝ) : ℂ :=
    compactPrime N ((a.val:ℝ)/q+β) - moebiusRatio q*discreteMain N β

def discrepancy (q N : ℕ) (β : ℝ) : ℂ :=
    moebiusRatio q*((N:ℂ)*GBLinnikMajorAnalyticCompactTransfer.main ((N:ℝ)*β)-discreteMain N β)

lemma center_prime_continuous {q N : ℕ} [NeZero q] (a : ZMod q) :
    Continuous (centeredPrime N a) := by
  have hP : Continuous (fun β => compactPrime N ((a.val:ℝ)/q+β)) := by
    unfold compactPrime
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (fun β : ℝ => wave (n:ℤ) ((a.val:ℝ)/q+β)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  exact hP.sub (continuous_const.mul (main_continuous.comp (continuous_const.mul continuous_id)))

lemma discrepancy_continuous (q N : ℕ) : Continuous (discrepancy q N) := by
  have hD : Continuous (discreteMain N) := by
    unfold discreteMain
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (wave ((n+1:ℕ):ℤ)) := by unfold wave; fun_prop
    exact continuous_const.mul hw
  unfold discrepancy
  exact continuous_const.mul
    ((continuous_const.mul (main_continuous.comp (continuous_const.mul continuous_id))).sub hD)

lemma discrepancy_arc {q N : ℕ} [NeZero q] (s : Finset (ZMod q)) (hN : 0<N)
    {L : ℝ} (hL : 0≤L) :
    arcNorm s L (fun _ => discrepancy q N) ≤ √(q:ℝ)*√(2*L)*(2*Real.pi*(1+(N:ℝ)*L)) := by
  let C : ℝ := 2*Real.pi*(1+(N:ℝ)*L)
  have hC : 0≤C := by unfold C; positivity
  have h0 : -L≤L := by linarith
  have hh (β : ℝ) (hβ : β∈Icc (-L) L) : ‖discrepancy q N β‖≤C := by
    unfold discrepancy C
    have hb : |β|≤L := abs_le.mpr ⟨hβ.1,hβ.2⟩
    have hS := principal_discrete_error N hN β
    rw [norm_mul,norm_sub_rev]
    apply (mul_le_of_le_one_left (norm_nonneg _) (norm_moebiusRatio q)).trans
    apply hS.trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N : 0≤(N:ℝ))]) (by positivity)
  have hB (β : ℝ) (hβ : β∈Icc (-L) L) :
      (∑ a ∈ s, ‖discrepancy q N β‖^2)≤(q:ℝ)*C^2 := by
    rw [sum_const,nsmul_eq_mul]
    have hS : s.card≤q := by simpa using card_le_univ s
    exact mul_le_mul (by exact_mod_cast hS) (pow_le_pow_left₀ (norm_nonneg _) (hh β hβ) 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
  have hI : IntervalIntegrable (fun β => ∑ a ∈ s, ‖discrepancy q N β‖^2) volume (-L) L :=
    (continuous_finsetSum _ fun _ _ => (discrepancy_continuous q N).norm.pow 2).intervalIntegrable _ _
  have hEn := intervalIntegral.integral_mono_on h0 hI intervalIntegrable_const hB
  rw [intervalIntegral.integral_const,smul_eq_mul] at hEn
  have hMul (q : ℕ) : (0:ℝ)≤q := Nat.cast_nonneg q
  unfold arcNorm
  refine (Real.sqrt_le_sqrt hEn).trans_eq ?_
  rw [show L - -L=2*L by ring,Real.sqrt_mul (show 0≤2*L by positivity),Real.sqrt_mul (hMul q),Real.sqrt_sq hC]
  ring

theorem discrete_arc_triangle {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) (hN : 0<N) {L : ℝ} (hL : 0≤L) :
    arcNorm s L (discreteCentered N) ≤ arcNorm s L (centeredPrime N) +
      √(q:ℝ)*√(2*L)*(2*Real.pi*(1+(N:ℝ)*L)) := by
  have hEq (a : ZMod q) (ha : a∈s) (β : ℝ) :
      discreteCentered N a β=centeredPrime N a β+discrepancy q N β := by
    unfold discreteCentered centeredPrime discrepancy moebiusRatio
    rw [principal_gauss_val a (hs a ha)]
    ring
  have hc := arc_triangle s hL (centeredPrime N) (fun _ => discrepancy q N)
    center_prime_continuous (fun _ => discrepancy_continuous q N)
  have hh : (∫ β in -L..L, ∑ a ∈ s, ‖discreteCentered N a β‖^2) =
      ∫ β in -L..L, ∑ a ∈ s, ‖centeredPrime N a β+discrepancy q N β‖^2 := by
    apply intervalIntegral.integral_congr
    intro β _
    exact sum_congr rfl fun a ha => by rw [hEq a ha β]
  unfold arcNorm
  rw [hh]
  exact hc.trans (add_le_add le_rfl (discrepancy_arc s hN hL))

lemma discrete_small {N : ℕ} (hN : 10^20≤N)
    {L U : ℝ} (hL : 0≤L) (hU : 60≤U) (hUx : U≤(N:ℝ)^(1/4:ℝ))
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    √(2*L)*(2*Real.pi*(1+(N:ℝ)*L)) ≤ (1/10)*√U := by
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
  have hh := (le_div_iff₀ hNr).mp hl
  have hdisc : 2*Real.pi*(1+(N:ℝ)*L)≤16*x := by
    have hx' : U≤x := hUx
    have hF := mul_le_mul (show 2*Real.pi≤8 by linarith [Real.pi_lt_four])
      (show 1+(N:ℝ)*L≤2*x by nlinarith) (by positivity : 0≤1+(N:ℝ)*L) (by norm_num)
    nlinarith only [hF]
  calc
    _ ≤ (√U/x^2)*(16*x) := mul_le_mul hS hdisc (by positivity) (by positivity)
    _ = √U*(16/x) := by field_simp [hx0.ne']<;> ring
    _ ≤ _ := by
      have he : 16/x≤(1/10:ℝ) := (div_le_iff₀ hx0).mpr (by linarith)
      calc
        _ ≤ √U*(1/10:ℝ) := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
        _ = _ := by ring


lemma gamma_plus_two_corrections_scale {q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) :
    √(energyScale q U*2.088^2)+(1/5)*√U ≤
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
  have hs : (√(17:ℝ)*2.088)*D q U 0+1/5 ≤ (2.0069*√(19.8664:ℝ))*D q U 0 := by
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS1 (show (0:ℝ)≤2.088 by norm_num)) hD0
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 (show (0:ℝ)≤2.0069 by norm_num)) hD0
    nlinarith only [hm1,hm2,hD]
  convert mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg U) using 1 <;> ring


/-- Major arc energy with the exact discrete Ramanujan × sine² main term,
matching (in fact below) the separate v3 spectral and vertical budgets. -/
theorem discrete_arc_paper_budget {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) (hGRH : rightNonvanishing)
    (hN : 10^20≤N) (hq : q≤2^100)
    {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U) (hYU : (q:ℝ)*U≤Y)
    (hUx : U≤(N:ℝ)^(1/4:ℝ))
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    arcNorm s L (discreteCentered N) ≤
      √(q:ℝ)*((2.0069*√(19.8664:ℝ))*√U*D q U 0 +
        (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log Y+5))*√U*(paramN N)^(-(1/4:ℝ))*√(2*L)) := by
  have hN0 : 0<N := by omega
  have hS := GBLinnikMajorAnalyticCompactAbsorb.correction_small (q:=q) hN hq hL hU hV
  have hJ := discrete_small hN hL hU hUx hV
  have hg := gamma_plus_two_corrections_scale (q:=q) hU
  have hW := GBLinnikMajorAnalyticCompactBudgetCompare.vert_major_budget (N:=N) hN0 hU hYU
  have hA := actual_arc s hGRH hN0 hL hU hV
  have hB := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg (2*L))
  apply (discrete_arc_triangle s hs hN0 hL).trans
  apply (add_le_add hA le_rfl).trans
  rw [Real.sqrt_mul (by positivity : 0≤(q:ℝ))]
  unfold cap
  let g := √(energyScale q U*2.088^2)
  have ht := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (q:ℝ))
  have hb := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (q:ℝ))
  have hj := mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg (q:ℝ))
  have hx := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg (q:ℝ))
  nlinarith only [ht,hb,hj,hx]


end
end GBLinnikMajorAnalyticCompactDiscrete
#print axioms GBLinnikMajorAnalyticCompactDiscrete.discrete_arc_triangle

#print axioms GBLinnikMajorAnalyticCompactDiscrete.discrete_arc_paper_budget
