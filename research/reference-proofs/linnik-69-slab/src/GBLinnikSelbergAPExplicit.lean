import GBLinnikSelbergFiniteMellin
import GBLinnikSelbergMellinZeroBudget
import GBLinnikSelbergShiftedAP

open Complex Finset Set MeasureTheory
open scoped ArithmeticFunction Classical
noncomputable section
namespace GBLinnikSelbergAPExplicit
open GBLinnikSelbergMellinIBP GBLinnikSelbergMellinPrime
open GBLinnikSelbergFiniteMellin GBLinnikSelbergWeightedInduction
open GBLinnikSelbergMellinActualShift GBLinnikSelbergMainMass
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticContourPrincipal GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikWeilDirichletPrime (s c)
set_option maxHeartbeats 1000000

def mainMass (N h : ℕ) : ℝ :=
  (N:ℝ)*∫ u in (0:ℝ)..(1-shift N h), taper (shift N h) u

def Czero (q : ℕ) : ℝ :=
  (8/5)*max (rowBudget q (5/2)) (rowBudget 1 (5/2)+32/15)

lemma norm_quarter_cast (v : ℂ) :
    ‖(1/(2*Real.pi):ℝ) • v‖ = (1/(2*Real.pi):ℝ)*‖v‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]

lemma kernel_one_eq_real (N h : ℕ) : kernel N (shift N h) 1 = (mainMass N h:ℂ) := by
  rw [kernel_one,mainMass,Complex.ofReal_mul,← intervalIntegral.integral_ofReal]
  rfl

lemma support_subset {N h : ℕ} : support N h ⊆ range (N+1) := by
  intro n hn
  exact mem_range.mpr ((mem_Ico.mp hn).2.trans_le (Nat.add_le_add_right (Nat.sub_le ..) 1))

lemma omega_rpow {N q : ℕ} [NeZero q] (hN : 0<N) (hqN : q≤N) :
    (q.primeFactors.card:ℝ) ≤ 8*(N:ℝ)^(1/4:ℝ) := by
  have hprod : 2^q.primeFactors.card ≤ q :=
    calc
      _ = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ _ := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have h1 := Real.log_le_log (show 0<(2:ℝ)^q.primeFactors.card by positivity)
    (show (2:ℝ)^q.primeFactors.card≤N by exact_mod_cast hprod.trans hqN)
  rw [Real.log_pow] at h1
  have h2 : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)
  have h4 := Real.log_le_rpow_div hN0.le (by norm_num : (0:ℝ)<1/4)
  linarith

theorem primitive_error {q N h : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hN : 0<N) (hL : 32≤Real.log (N:ℝ)) (hqN : q≤N) (hh : h≤N)
    (hM₀ : moment (shift N h) (f (shift N h)) (-1/2) ≤ 61/100)
    (hM₂ : moment (shift N h) (f2 (shift N h)) (3/2) ≤ 32/5) :
    ‖twisted χ (support N h) (weightNat N h) -
        (if χ=1 then (mainMass N h:ℂ) else 0)‖ ≤
      Real.sqrt N*Czero q + 100*(N:ℝ)^(1/4:ℝ)*Real.log N := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hδ₀ : 0≤shift N h := by unfold shift; positivity
  have hδ₁ : shift N h≤1 := by unfold shift; exact (div_le_one hN0).mpr (by exact_mod_cast hh)
  by_cases hc : χ=1
  · have hq1 : q=1 := ((DirichletCharacter.isPrimitive_def _).mp hp).symm.trans
      ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp hc)
    subst q
    have hχ : χ=chi := hc
    subst χ
    rw [if_pos (rfl : (1:DirichletCharacter ℂ 1)=1)]
    change ‖twisted chi (support N h) (weightNat N h)-(mainMass N h:ℂ)‖≤_
    rw [← tsum_eq_finite chi hN hh,principal hGRH hN1 hδ₀ hδ₁, kernel_one_eq_real]
    have heq : (mainMass N h:ℂ) - (∑' r : XiZeros.NontrivialZero,
        (analyticOrderNatAt riemannZeta r.val:ℂ)*kernel N (shift N h) r.val) +
        (1/(2*Real.pi):ℝ) • (∫ t, G₁ (s (1/4) t)*kernel N (shift N h) (s (1/4) t)) -
        (mainMass N h:ℂ) =
        -(∑' r : XiZeros.NontrivialZero,
          (analyticOrderNatAt riemannZeta r.val:ℂ)*kernel N (shift N h) r.val) +
        (1/(2*Real.pi):ℝ) • (∫ t, G₁ (s (1/4) t)*kernel N (shift N h) (s (1/4) t)) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (GBLinnikSelbergMellinZeroBudget.principal hGRH hN0 hδ₁ hM₀ hM₂).trans ?_
      unfold Czero
      have hm := mul_le_mul_of_nonneg_left
        (le_max_right (rowBudget 1 (5/2)) (rowBudget 1 (5/2)+32/15))
        (show 0≤(8/5:ℝ)*Real.sqrt (N:ℝ) by positivity)
      convert hm using 1 <;> ring
    · rw [norm_quarter_cast]
      simpa only [kernel,mul_assoc,quarter_point_eq] using
        GBLinnikSelbergQuarterActual.principal_error hGRH hN1 hL hδ₀ hδ₁
  · rw [if_neg hc,sub_zero,← tsum_eq_finite χ hN hh,nonprincipal χ hc hp hGRH hN1 hδ₀ hδ₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (GBLinnikSelbergMellinZeroBudget.nonprincipal χ hc hp hGRH hN0 hδ₁ hM₀ hM₂).trans ?_
      unfold Czero
      have hm := mul_le_mul_of_nonneg_left
        (le_max_left (rowBudget q (5/2)) (rowBudget 1 (5/2)+32/15))
        (show 0≤(8/5:ℝ)*Real.sqrt (N:ℝ) by positivity)
      convert hm using 1 <;> ring
    · rw [norm_quarter_cast]
      simpa only [kernel,mul_assoc,quarter_point_eq] using
        GBLinnikSelbergQuarterActual.nonprincipal_error χ hc hp hGRH hN0 hL (by exact_mod_cast hqN) hδ₀ hδ₁

theorem shifted_AP {q N h : ℕ} [NeZero q] (hcop : h.Coprime q)
    (hGRH : rightNonvanishing)
    (hN : 0<N) (hL : 32≤Real.log (N:ℝ)) (hqN : q≤N) (hh : h≤N)
    (hM₀ : moment (shift N h) (f (shift N h)) (-1/2) ≤ 61/100)
    (hM₂ : moment (shift N h) (f2 (shift N h)) (3/2) ≤ 32/5) :
    |(∑ n ∈ support N h, if q∣n+h then (Λ n)*weightNat N h n else 0) -
        mainMass N h/(q.totient:ℝ)| ≤
      Real.sqrt N*Czero q + 108*(N:ℝ)^(1/4:ℝ)*Real.log N := by
  apply GBLinnikSelbergShiftedAP.shifted_ap_error q h hcop (support N h)
    (fun n => Λ n*weightNat N h n) (mainMass N h)
  intro χ
  have : NeZero χ.conductor := ⟨fun h => NeZero.ne q (Nat.zero_dvd.mp (h ▸ χ.conductor_dvd_level))⟩
  have hd : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hs := primitive_error χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hGRH
    hN hL (hd.trans hqN) hh hM₀ hM₂
  have hcoef : Czero χ.conductor≤Czero q := by
    unfold Czero
    apply mul_le_mul_of_nonneg_left (max_le_max _ le_rfl) (by norm_num)
    unfold rowBudget
    apply add_le_add_left
    have hpos : (0:ℝ) < χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
    apply Real.log_le_log (mul_pos hpos (by positivity))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  have hi := induction_error χ hN (support N h) support_subset (weightNat N h)
    (fun n _ => by
      unfold weightNat
      rw [abs_of_nonneg (taper_nonneg _ _)]
      exact taper_le_one _ _)
  have hm : (if χ.primitiveCharacter=1 then (mainMass N h:ℂ) else 0) =
      (if χ=1 then (mainMass N h:ℂ) else 0) := by
    by_cases hc : χ=1 <;> simp [hc,primitive_principal_iff χ]
  rw [hm] at hs
  simp only [Complex.ofReal_mul,← mul_assoc]
  change ‖twisted χ (support N h) (weightNat N h) - _‖≤_
  rw [show twisted χ (support N h) (weightNat N h) - (if χ=1 then (mainMass N h:ℂ) else 0) =
      (twisted χ (support N h) (weightNat N h)-twisted χ.primitiveCharacter (support N h) (weightNat N h)) +
      (twisted χ.primitiveCharacter (support N h) (weightNat N h)-(if χ=1 then (mainMass N h:ℂ) else 0)) by abel]
  have hnlog : 0≤Real.log (N:ℝ) := by linarith
  have hO := mul_le_mul_of_nonneg_right (omega_rpow hN hqN) hnlog
  have hp := mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg N)
  exact ((norm_add_le _ _).trans (add_le_add hi hs)).trans (by linarith only [hO,hp])

end GBLinnikSelbergAPExplicit
#print axioms GBLinnikSelbergAPExplicit.shifted_AP
