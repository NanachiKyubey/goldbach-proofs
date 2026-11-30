import Mathlib
import Conjectures.Goldbach.MixedCoefficient

open MeasureTheory

theorem Conjectures.Cuts.Task953d192e0d056e2acf2dbbfe : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : Finset ℕ → ℝ → ℂ := fun (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 ∈ x2, (if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); ∀ (x3 : ℕ),   (1 : ℕ) ≤ x3 →     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};     (∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), x2 x6 x7 * x2 (Finset.range (x5 + (1 : ℕ))) x7 * x1 (-↑x5 * x7)).re ≤ Real.log ↑x5 ^ (2 : ℕ) * ↑{x7 ∈ x6 | Nat.Prime x7 ∧ Nat.Prime (x5 - x7)}.card) := by
  intro E S k _ n C
  let I := Finset.range (n + 1)
  let w (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
  let u (p : ℕ) : ℝ := if p ∈ C then w p else 0
  let P := C.filter (fun p => p.Prime ∧ (n - p).Prime)
  change (∫ t in (0 : ℝ)..1, S C t * S I t * E (-(n : ℝ) * t)).re ≤
    (Real.log (n : ℝ)) ^ 2 * (P.card : ℝ)
  have hCI : C ⊆ I := fun _ hp => (Finset.mem_filter.mp hp).1
  have hC : I.filter (fun p => p ∈ C) = C := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨hCI hp, hp⟩⟩
  have hw (p : ℕ) : (if p.Prime then (Real.log (p : ℝ) : ℂ) else 0) = (w p : ℂ) := by
    by_cases hp : p.Prime <;> simp [w, hp]
  have hwindow (t : ℝ) : S C t = ∑ p ∈ I, (u p : ℂ) * E ((p : ℝ) * t) := by
    simp only [S, hw]
    rw [← hC, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ C <;> simp [u, hp]
  have hfull (t : ℝ) : S I t = ∑ p ∈ I, (w p : ℂ) * E ((p : ℝ) * t) := by
    simp only [S, hw]
  have hcoeff : (∫ t in (0 : ℝ)..1, S C t * S I t * E (-(n : ℝ) * t)) =
      ((∑ p ∈ I, u p * w (n - p) : ℝ) : ℂ) := by
    simp_rw [hwindow, hfull]
    exact Conjectures.Goldbach.MixedCoefficient n u w
  have hweight (p : ℕ) : u p * w (n - p) =
      if p ∈ C ∧ p.Prime ∧ (n - p).Prime then Real.log p * Real.log (↑(n - p) : ℝ) else 0 := by
    by_cases hc : p ∈ C <;> by_cases hp : p.Prime <;> by_cases hq : (n - p).Prime <;>
      simp [u, w, hc, hp, hq]
  have hP : I.filter (fun p => p ∈ C ∧ p.Prime ∧ (n - p).Prime) = P := by
    ext p
    simp only [P, Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hCI hp.1, hp⟩⟩
  rw [hcoeff, Complex.ofReal_re]
  simp_rw [hweight]
  rw [← Finset.sum_filter, hP]
  calc
    _ ≤ ∑ _p ∈ P, (Real.log (n : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpC, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hp
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hCI hpC))
      have hqn : n - p ≤ n := Nat.sub_le n p
      have hplog : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpPrime.pos) (by exact_mod_cast hpn)
      have hqlog : Real.log (↑(n - p) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hqPrime.pos) (by exact_mod_cast hqn)
      have hq0 : 0 ≤ Real.log (↑(n - p) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hqPrime.one_le)
      have hn0 : 0 ≤ Real.log (n : ℝ) := hq0.trans hqlog
      rw [pow_two]
      exact mul_le_mul hplog hqlog hq0 hn0
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
