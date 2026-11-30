import GBLinnikMajorAnalyticCompactMersenneRam
import GBLinnikMajorAnalyticCompactSquaredEuler

open Finset Nat ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactSquaredEuler

noncomputable section

def primeRamCoeff (h p : ℕ) : ℝ :=
  if p∣h then 1/((p:ℝ)-1) else -(1/((p:ℝ)-1)^2)

def ramScore (q h : ℕ) : ℝ := (ram q (h:ℤ)).re/(q.totient:ℝ)^2

lemma totient_squarefree {q : ℕ} (hq : Squarefree q) :
    (q.totient:ℝ)=∏ p ∈ q.primeFactors,((p:ℝ)-1) := by
  have he := congrArg (fun x : ℕ => (x:ℝ)) (Nat.totient_mul_prod_primeFactors q)
  push_cast at he
  have hProd : (∏ p ∈ q.primeFactors,(p:ℝ))=(q:ℝ) := by
    rw [←Nat.cast_prod]
    exact congrArg (fun t : ℕ => (t:ℝ)) (Nat.prod_primeFactors_of_squarefree hq)
  have hP : (∏ p ∈ q.primeFactors,((p-1:ℕ):ℝ))=∏ p ∈ q.primeFactors,((p:ℝ)-1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
  rw [hP] at he
  rw [hProd] at he
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
  exact (mul_right_cancel₀ hq0) (by simpa only [mul_comm] using he)

theorem ramScore_squarefree {q : ℕ} (hq : Squarefree q) (h : ℕ) :
    ramScore q h=∏ p ∈ q.primeFactors,primeRamCoeff h p := by
  let f : ℕ→ℝ := fun p => if p∣h then (p:ℝ)-1 else -1
  have he : ram q (h:ℤ) = ((∏ p ∈ q.primeFactors,f p : ℝ):ℂ) := by
    rw [squarefree_ram_product hq,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p _
    unfold f
    split <;> push_cast <;> rfl
  unfold ramScore
  rw [he,Complex.ofReal_re,totient_squarefree hq,←Finset.prod_pow,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hn : (p:ℝ)-1≠0 := by linarith
  unfold f primeRamCoeff
  by_cases hh : p∣h <;> simp only [hh,if_true,if_false] <;> field_simp

def divPhi (h : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n∣h then invPhi n else 0
  map_zero' := by simp [invPhi_apply]

lemma divPhi_mult (h : ℕ) : IsMultiplicative (divPhi h) := by
  constructor
  · change (if 1∣h then invPhi 1 else 0)=1
    simp [invPhi_apply]
  · intro a b hab
    change (if a*b∣h then invPhi (a*b) else 0)=
      (if a∣h then invPhi a else 0)*(if b∣h then invPhi b else 0)
    have hh : a*b∣h ↔ a∣h ∧ b∣h :=
      ⟨fun he => ⟨(dvd_mul_right a b).trans he,(dvd_mul_left b a).trans he⟩,
       fun he => hab.mul_dvd_of_dvd_of_dvd he.1 he.2⟩
    rw [invPhi_mult.map_mul_of_coprime hab]
    by_cases ha : a∣h <;> by_cases hb : b∣h <;> simp [hh,ha,hb]

/-- Absolute normalized Ramanujan score bounded by the exact divisor
convolution used for all terms above the finite cutoff. -/
theorem ramScore_abs_divisors {q : ℕ} (hq : Squarefree q) (h : ℕ) :
    |ramScore q h| ≤ ∑ d ∈ q.divisors, if d∣h then invPhi d*sqInvPhi (q/d) else 0 := by
  rw [ramScore_squarefree hq,Finset.abs_prod]
  have hx := IsMultiplicative.prodPrimeFactors_add_of_squarefree (divPhi_mult h) sqInvPhi_mult hq
  rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => divPhi h a*sqInvPhi b)] at hx
  have he : ∑ d ∈ q.divisors, (divPhi h d)*sqInvPhi (q/d) =
      ∑ d ∈ q.divisors, if d∣h then invPhi d*sqInvPhi (q/d) else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    change (if d∣h then invPhi d else 0)*sqInvPhi (q/d)=_
    split <;> simp
  rw [←he,←hx]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpos : 0<(p:ℝ)-1 := by exact (sub_pos.mpr (by exact_mod_cast hp'.one_lt))
  rw [ArithmeticFunction.add_apply]
  change |primeRamCoeff h p| ≤ (if p∣h then invPhi p else 0)+(invPhi p)^2
  rw [primeInvPhi hp']
  unfold primeRamCoeff
  by_cases hh : p∣h
  · simp only [hh,if_true,one_div]
    rw [abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · simp only [hh,if_false,abs_neg,one_div,zero_add]
    rw [abs_of_nonneg (by positivity),inv_pow]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ramScore_abs_divisors
