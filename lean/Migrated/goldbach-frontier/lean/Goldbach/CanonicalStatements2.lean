import Goldbach.ClassicalForm
import Goldbach.DoubleSieve7Data150Endpoint

/-! The explicitly assumed Kloosterman bound and its exceptional-set consequences. -/

namespace Goldbach.Canonical

open Finset
open scoped BigOperators Classical

private theorem kloosterman_eq_exp {q : ℕ} [NeZero q] (a b : ZMod q) :
    Goldbach.Kloosterman.sum a b = ∑ x : (ZMod q)ˣ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((a.val : ℂ) * (x : ZMod q).val + (b.val : ℂ) * (↑x⁻¹ : ZMod q).val) / q) := by
  simpa only [Goldbach.Kloosterman.sumInt, Int.cast_natCast, ZMod.natCast_zmod_val] using
    (Goldbach.Kloosterman.sumInt_eq_exp (q := q) (a.val : ℤ) (b.val : ℤ))

theorem goldbach_exceptional_double_sieve7_19_150 (H : DirichletLZerosOnLine)
    (hP :
      ∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω →
        Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
          ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
            0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) →
            let C := H * Real.sqrt (R : ℝ)
            let g := (Nat.gcd R m : ℝ)
            let d := g * m
            let M := (m : ℝ) * J
            let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) *
              Real.sqrt (max J (R : ℝ)))
            let A := Real.sqrt (∑ j ∈ Ioc ⌊J⌋₊ ⌊2 * J⌋₊, ‖γ j‖ ^ 2)
            ‖∑ j ∈ Ioc ⌊J⌋₊ ⌊2 * J⌋₊, γ j *
              ∑ i ∈ range ⌈(5 / 2 : ℝ) * H⌉₊,
                if (i + 1).Coprime R then
                  let u := ((i + 1 : ℕ) : ℝ) / H
                  let a := (m : ZMod (i + 1)).val
                  let b := ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) *
                    (R : ZMod (i + 1))⁻¹).val
                  ω u * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((τ * u : ℝ) : ℂ)) *
                    ∑ x : (ZMod (i + 1))ˣ,
                      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                        ((a : ℂ) * (x : ZMod (i + 1)).val + (b : ℂ) *
                          (↑x⁻¹ : ZMod (i + 1)).val) / ((i + 1 : ℕ) : ℂ))
                else 0‖ ≤
              K * (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε *
                (1 + T) ^ (1 / 2 : ℝ) * (C ^ 2 * A / (C + Real.sqrt M)) *
                Real.sqrt (1 + M / C ^ 2 + Real.sqrt d / (R : ℝ)) *
                Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        (((Icc X (2 * X)).filter (fun n =>
          Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  have h : Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2) := by
    simpa only [Goldbach.DS7.PublishedKloostermanBoundWith, Goldbach.DS7.classicalModulusAverage,
      Goldbach.DS7.determinantDyad, Goldbach.DS7.modulusPhase, kloosterman_eq_exp] using hP
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_exceptional_double_sieve7_19_150 h H

theorem goldbach_exceptional_classical_19_150 (H : DirichletLZerosOnLine)
    (hP :
      ∀ (ω : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ω →
        Function.support ω ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) →
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
          ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
            0 < R → 0 < m → 1 ≤ H → 1 / 2 ≤ J → (s = 1 ∨ s = -1) →
            let C := H * Real.sqrt (R : ℝ)
            let g := (Nat.gcd R m : ℝ)
            let d := g * m
            let M := (m : ℝ) * J
            let T := C / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / g)) *
              Real.sqrt (max J (R : ℝ)))
            let A := Real.sqrt (∑ j ∈ Ioc ⌊J⌋₊ ⌊2 * J⌋₊, ‖γ j‖ ^ 2)
            ‖∑ j ∈ Ioc ⌊J⌋₊ ⌊2 * J⌋₊, γ j *
              ∑ i ∈ range ⌈(5 / 2 : ℝ) * H⌉₊,
                if (i + 1).Coprime R then
                  let u := ((i + 1 : ℕ) : ℝ) / H
                  let a := (m : ZMod (i + 1)).val
                  let b := ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) *
                    (R : ZMod (i + 1))⁻¹).val
                  ω u * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((τ * u : ℝ) : ℂ)) *
                    ∑ x : (ZMod (i + 1))ˣ,
                      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                        ((a : ℂ) * (x : ZMod (i + 1)).val + (b : ℂ) *
                          (↑x⁻¹ : ZMod (i + 1)).val) / ((i + 1 : ℕ) : ℂ))
                else 0‖ ≤
              K * (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε *
                (1 + T) ^ (1 / 2 : ℝ) * (C ^ 2 * A / (C + Real.sqrt M)) *
                Real.sqrt (1 + M / C ^ 2 + Real.sqrt d / (R : ℝ)) *
                Real.sqrt (1 + M / C ^ 2 + J / (R : ℝ))) :
    ∀ θ : ℝ, (19 / 150 : ℝ) < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Icc 4 X).filter (fun n =>
          Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  apply Goldbach.classical_bound_of_dyadic_bound (19 / 150) (by norm_num)
  exact goldbach_exceptional_double_sieve7_19_150 H hP

end Goldbach.Canonical
