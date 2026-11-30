import GBLinnikMajorAnalyticCompactAngularRamArithmetic

open Finset ArithmeticFunction Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
noncomputable section

def divFreq (h : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n∣h then (n:ℂ) else 0
  map_zero' := by simp

lemma divFreq_mult (h : ℕ) : IsMultiplicative (divFreq h) := by
  constructor
  · change (if 1 ∣ h then (1:ℂ) else 0)=1
    simp
  · intro a b hab
    change (if a*b∣h then ((a*b:ℕ):ℂ) else 0) =
      (if a∣h then (a:ℂ) else 0)*(if b∣h then (b:ℂ) else 0)
    have he : a*b∣h ↔ a∣h ∧ b∣h :=
      ⟨fun hh => ⟨(dvd_mul_right a b).trans hh,(dvd_mul_left b a).trans hh⟩,
        fun hh => hab.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    by_cases ha : a∣h <;> by_cases hb : b∣h <;> simp [he,ha,hb]

theorem squarefree_ram_product {q : ℕ} (hq : Squarefree q) (h : ℕ) :
    ram q (h:ℤ)=∏ p ∈ q.primeFactors, if p∣h then (p:ℂ)-1 else -1 := by
  let mu : ArithmeticFunction ℂ := (ArithmeticFunction.moebius : ArithmeticFunction ℂ)
  have hm : IsMultiplicative mu := isMultiplicative_moebius.intCast
  have hx := IsMultiplicative.prodPrimeFactors_add_of_squarefree (divFreq_mult h) hm hq
  rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => divFreq h a * mu b)] at hx
  rw [ram_nat_divisor_formula q h (Nat.pos_of_ne_zero hq.ne_zero)]
  trans (∏ p ∈ q.primeFactors,(divFreq h+mu) p)
  · rw [hx]
    apply Finset.sum_congr rfl
    intro d _
    change _ = (if d∣h then (d:ℂ) else 0)*mu (q/d)
    unfold mu
    by_cases hh : d∣h <;> simp [hh,ArithmeticFunction.intCoe_apply]
  · apply Finset.prod_congr rfl
    intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hMu : mu p=(-1:ℂ) := by
      unfold mu
      rw [ArithmeticFunction.intCoe_apply,ArithmeticFunction.moebius_apply_prime hP]
      norm_num
    rw [ArithmeticFunction.add_apply,hMu]
    change (if p∣h then (p:ℂ) else 0)+(-1)=_
    by_cases hh : p∣h <;> simp [hh,sub_eq_add_neg]

/-- Odd prime divisor of a shifted power difference is detected solely by
the Mersenne part, so a rational replay needs only one row per lag. -/
theorem prime_dvd_shift_difference {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (a s : ℕ) :
    p∣(2^(a+s)-2^a : ℕ) ↔ p∣(2^s-1 : ℕ) := by
  have he : (2^(a+s)-2^a:ℕ)=2^a*(2^s-1) := by
    rw [pow_add,Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [he]
  constructor
  · intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
    · exact h
  · intro h
    exact h.trans (dvd_mul_left _ _)

theorem ram_shift_lag {q : ℕ} (hq : Squarefree q) (ho : Odd q) (a s : ℕ) :
    ram q ((2^(a+s)-2^a:ℕ):ℤ) = ram q ((2^s-1:ℕ):ℤ) := by
  rw [squarefree_ram_product hq,squarefree_ram_product hq]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  have ht : p≠2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hd))
  simp only [prime_dvd_shift_difference hp' ht]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.ram_shift_lag
