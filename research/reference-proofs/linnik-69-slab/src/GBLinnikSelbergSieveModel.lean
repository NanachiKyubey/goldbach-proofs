import GBLinnikSelbergFiniteMath

open Finset
namespace GBLinnikSelbergWeighted

/-- Reciprocal-totient local density for the one shifted progression. -/
noncomputable def reciprocalTotient : ArithmeticFunction ℝ :=
  ⟨fun n => ((n.totient : ℝ)⁻¹), by simp⟩

theorem reciprocalTotient_mult : reciprocalTotient.IsMultiplicative := by
  constructor
  · simp [reciprocalTotient]
  · intro a b hab
    simp [reciprocalTotient, Nat.totient_mul hab, mul_comm]

theorem reciprocalTotient_prime {p : ℕ} (hp : p.Prime) :
    reciprocalTotient p = 1 / ((p:ℝ)-1) := by
  simp [reciprocalTotient, Nat.totient_prime hp, Nat.cast_sub hp.one_le, one_div]

noncomputable def shiftEmbedding (h : ℕ) : ℕ ↪ ℕ :=
  ⟨fun n => n+h, by intro a b eq; change a+h=b+h at eq; omega⟩

/-- The actual abstract sieve on shifted, nonnegative weights. Its sieve
    multSum in level d is precisely the weighted progression n≡−h mod d. -/
noncomputable def shiftedSieve (I : Finset ℕ) (h : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (E : ℝ) (P : ℕ)
    (hPsf : Squarefree P) (hPodd : Odd P) : BoundingSieve where
  support := I.map (shiftEmbedding h)
  prodPrimes := P
  prodPrimes_squarefree := hPsf
  weights := fun n => w (n-h)
  weights_nonneg := fun n => hw _
  totalMass := E
  nu := reciprocalTotient
  nu_mult := reciprocalTotient_mult
  nu_pos_of_prime p hp _ := by
    rw [reciprocalTotient_prime hp]
    have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    exact one_div_pos.mpr (by linarith)
  nu_lt_one_of_prime p hp hd := by
    rw [reciprocalTotient_prime hp]
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hPodd) (even_iff_two_dvd.mpr hd)
    have hpR : (2:ℝ) < (p:ℝ) := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
    exact (div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)

theorem shiftedSieve_multSum (I : Finset ℕ) (h : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (E : ℝ) (P : ℕ)
    (hPsf : Squarefree P) (hPodd : Odd P) (d : ℕ) :
    (shiftedSieve I h w hw E P hPsf hPodd).multSum d =
      ∑ n ∈ I, if d ∣ n + h then w n else 0 := by
  unfold BoundingSieve.multSum shiftedSieve
  rw [sum_map]
  apply sum_congr rfl
  intro n _
  change (if d ∣ n+h then w (n+h-h) else 0) = _
  simp

theorem shiftedSieve_siftedSum (I : Finset ℕ) (h : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (E : ℝ) (P : ℕ)
    (hPsf : Squarefree P) (hPodd : Odd P) :
    (shiftedSieve I h w hw E P hPsf hPodd).siftedSum =
      ∑ n ∈ I, if (n+h).Coprime P then w n else 0 := by
  rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
  classical
  unfold shiftedSieve
  rw [sum_map]
  apply sum_congr rfl
  intro n hn
  change w (n+h-h) * (if P.gcd (n+h)=1 then 1 else 0) = _
  by_cases hp : (n+h).Coprime P
  · have hq : P.gcd (n+h) = 1 := hp.symm
    simp [hp,hq]
  · have hq : ¬ P.gcd (n+h) = 1 := fun ha => hp (Nat.Coprime.symm ha)
    simp [hp,hq]

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.shiftedSieve_multSum
#print axioms GBLinnikSelbergWeighted.shiftedSieve_siftedSum
