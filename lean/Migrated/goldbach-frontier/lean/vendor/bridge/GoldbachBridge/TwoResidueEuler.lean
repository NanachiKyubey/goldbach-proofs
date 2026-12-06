import GoldbachBridge.OddPrimeMultiplier
import GoldbachBridge.TwoResidueOrthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- The sieving primes after the factors at two and three have been removed. -/
def sievingOddPrimes (y : ℕ) : Finset ℕ := (Nat.primesLE y).filter (5 ≤ ·)

/-- All positive integers up to `y` appear in the Euler product over primes up to `y`. -/
theorem log_le_prime_euler_product (y : ℕ) :
    Real.log y ≤ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by simp [mul_comm] }
  have hnorm {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp'
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hnorm (y+1)).2
  let A := Icc 1 y
  let incl : ↥A ↪ (y+1).smoothNumbers :=
    { toFun := fun n => ⟨n, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
        (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun m : (y+1).smoothNumbers => (m : ℕ)) h) }
  have hfinite := sum_le_hasSum (A.attach.map incl) (fun n _ => show 0 ≤ f n by
    change 0 ≤ ((n : ℕ) : ℝ)⁻¹
    positivity) hsum
  calc
    Real.log y ≤ (harmonic y : ℝ) := by simpa using log_le_harmonic_floor y (Nat.cast_nonneg y)
    _ = ∑ n ∈ A, f n := by simp [A, f, harmonic_eq_sum_Icc]
    _ = ∑ n ∈ A.attach.map incl, f n := by
      rw [sum_map]
      exact (sum_attach A f).symm
    _ ≤ _ := hfinite

private theorem primesLE_split {y : ℕ} (hy : 3 ≤ y) :
    Nat.primesLE y = insert 2 (insert 3 (sievingOddPrimes y)) := by
  ext p
  simp only [Nat.mem_primesLE, mem_insert, sievingOddPrimes, mem_filter]
  constructor
  · rintro ⟨hle,hp⟩
    by_cases h5 : 5 ≤ p
    · exact Or.inr (Or.inr ⟨⟨hle,hp⟩,h5⟩)
    · have h2 := hp.two_le
      have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      have h23 : p = 2 ∨ p = 3 := by omega
      exact h23.elim Or.inl (fun e => Or.inr (Or.inl e))
  · rintro (rfl | rfl | h)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨hy, Nat.prime_three⟩
    · exact h.1

private theorem geometric_local_sq_le {t : ℝ} (ht : 2 < t) :
    ((1 - t⁻¹)⁻¹)^2 ≤ t / (t-2) := by
  have h₀ : t ≠ 0 := by linarith
  have h₁ : 0 < t-1 := by linarith
  have h₂ : 0 < t-2 := by linarith
  have heq : (1 - t⁻¹)⁻¹ = t/(t-1) := by
    have h : 1 - t⁻¹ = (t-1)/t := by field_simp
    rw [h, inv_div]
  rw [heq, div_pow, div_le_div_iff₀ (sq_pos_of_pos h₁) h₂]
  nlinarith

private theorem log_sq_le_odd_local_product {y : ℕ} (hy : 3 ≤ y) :
    (Real.log y)^2 ≤ 9 * ∏ p ∈ sievingOddPrimes y, (p : ℝ) / (p-2) := by
  let g := fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹
  have h2 : 2 ∉ insert 3 (sievingOddPrimes y) := by simp [sievingOddPrimes]
  have h3 : 3 ∉ sievingOddPrimes y := by simp [sievingOddPrimes]
  calc
    (Real.log y)^2 ≤ (∏ p ∈ Nat.primesLE y, g p)^2 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg _) (log_le_prime_euler_product y) 2
    _ = 9 * ∏ p ∈ sievingOddPrimes y, (g p)^2 := by
      rw [primesLE_split hy, prod_insert h2, prod_insert h3, prod_pow]
      norm_num [g]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply prod_le_prod (fun p _ => sq_nonneg (g p))
      intro p hp
      have h5 := (mem_filter.mp hp).2
      exact geometric_local_sq_le (by exact_mod_cast (show 2 < p by omega))

/-- The odd-prime singular multiplier supplies exactly the local correction
at every sieving prime dividing the target. Removing two and three from the
geometric Euler product costs a factor of nine after squaring. -/
theorem two_residue_euler_lower {Y y : ℕ} (hY : 0 < Y) (hy : 3 ≤ y) :
    (Real.log (y : ℝ))^2 ≤
      9 * oddPrimeMultiplier Y * (∏ p ∈ sievingOddPrimes y, (1 + twoResidueOdds Y p)) := by
  let P := sievingOddPrimes y
  let c := fun p : ℕ => if p ∣ Y then 1 + 1 / ((p : ℝ)-2) else 1
  have hpbig {p : ℕ} (hp : p ∈ P) : (2 : ℝ) < p := by
    have h5 : 5 ≤ p := (mem_filter.mp hp).2
    exact_mod_cast (show 2 < p by omega)
  have hlocal (p : ℕ) (hp : p ∈ P) :
      (p : ℝ) / (p-2) = c p * (1 + twoResidueOdds Y p) := by
    have h := hpbig hp
    have h₂ : (p : ℝ)-2 ≠ 0 := by linarith
    have h₁ : (p : ℝ)-1 ≠ 0 := by linarith
    by_cases hd : p ∣ Y <;> simp only [c, twoResidueOdds, twoResidueCount, hd, ↓reduceIte]
    all_goals
      field_simp
      ring
  have hCorrection : (∏ p ∈ P, c p) ≤ oddPrimeMultiplier Y := by
    change (∏ p ∈ P, if p ∣ Y then 1 + 1 / ((p : ℝ)-2) else 1) ≤ _
    rw [← prod_filter, oddPrimeMultiplier]
    have hsub : P.filter (· ∣ Y) ⊆ Y.primeFactors.filter (2 < ·) := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨hp'.mem_primeFactors hd hY.ne', by exact_mod_cast hpbig hp⟩
    have hge {p : ℕ} (hp : p ∈ Y.primeFactors.filter (2 < ·)) :
        1 ≤ 1 + 1 / ((p : ℝ)-2) := by
      have hr : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
      exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr hr.le))
    exact prod_le_prod_of_subset_of_one_le hsub
      (fun _ hp => zero_le_one.trans (hge (hsub hp))) (fun _ hp _ => hge hp)
  have hprod : 0 ≤ ∏ p ∈ P, (1 + twoResidueOdds Y p) :=
    prod_nonneg (fun _ hp => add_nonneg zero_le_one (twoResidueOdds_nonneg Y (mem_filter.mp hp).2))
  calc
    _ ≤ 9 * ∏ p ∈ P, (p : ℝ) / (p-2) := log_sq_le_odd_local_product hy
    _ = 9 * ((∏ p ∈ P, c p) * ∏ p ∈ P, (1 + twoResidueOdds Y p)) := by
      rw [← prod_mul_distrib, prod_congr rfl hlocal]
    _ ≤ 9 * (oddPrimeMultiplier Y * ∏ p ∈ P, (1 + twoResidueOdds Y p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCorrection hprod) (by norm_num)
    _ = _ := by ring

end GoldbachBridge.RoughReflection
