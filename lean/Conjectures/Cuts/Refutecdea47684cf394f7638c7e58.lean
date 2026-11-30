import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedSites4661Refute

open scoped BigOperators Classical

-- Negation of the assigned lemma L-square-packing-cut-9a37420e3f9a1b66dd95b58d.
-- A multi-layer certificate (layers i : Fin n, each with m i rational points and
-- natural weights) flattens, via the equivalence Fin (Fintype.card (Σ i, Fin (m i))) ≃ Σ i, Fin (m i),
-- to a single-layer weighted-point certificate with the same total mass and the same
-- covered weight for every admissible square.  The accepted, site-verified module
-- Conjectures.SquarePacking.SeventeenWeightedSites4661Refute refutes exactly that
-- single-layer statement at side 4661/1000, so the assigned statement is false.
theorem neg :
    ¬ (let x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∃ (x2 : ℕ) (x3 : Fin x2 → ℕ) (x4 : (x4 : Fin x2) → Fin (x3 x4) → ℚ) (x5 : (x5 : Fin x2) → Fin (x3 x5) → ℚ) (x6 : (x6 : Fin x2) → Fin (x3 x6) → ℕ) (x7 : ℕ), (∀ (x8 x9 x10 x11 : ℝ), x10 ^ (2 : ℕ) + x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10| + |x11| ≤ (2 : ℝ) * x8 ∧ |x10| + |x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x8) ∧ |x10| + |x11| ≤ (2 : ℝ) * x9 ∧ |x10| + |x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x9) → x7 ≤ ∑ x13 : Fin x2, ∑ x14 : Fin (x3 x13), if x1 x8 x9 x10 x11 ↑(x4 x13 x14) ↑(x5 x13 x14) then x6 x13 x14 else (0 : ℕ)) ∧ ∑ x8 : Fin x2, ∑ x9 : Fin (x3 x8), x6 x8 x9 < (17 : ℕ) * x7) := by
  intro h
  dsimp only at h
  obtain ⟨n, m, X, Y, w, q, hcov, hmass⟩ := h
  have hq : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    subst hq0'
    simp only [Nat.mul_zero] at hmass
    exact absurd hmass (Nat.not_lt_zero _)
  let S : Type := Σ i : Fin n, Fin (m i)
  let k : ℕ := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let X' : Fin k → ℚ := fun j => X (e j).1 (e j).2
  let Y' : Fin k → ℚ := fun j => Y (e j).1 (e j).2
  let w' : Fin k → ℕ := fun j => w (e j).1 (e j).2
  have hmass' : (∑ j : Fin k, w' j) < 17 * q := by
    have h1 : (∑ j : Fin k, w' j) = ∑ s : S, w s.1 s.2 :=
      Fintype.sum_equiv e (fun j => w' j) (fun s => w s.1 s.2) (fun _ => rfl)
    have h2 : (∑ s : S, w s.1 s.2) = ∑ i : Fin n, ∑ j : Fin (m i), w i j := by
      exact Fintype.sum_sigma (fun s : S => w s.1 s.2)
    rw [h1, h2]
    exact hmass
  have hcov' : ∀ x y a b : ℝ, (a ^ 2 + b ^ 2 = 1 ∧ |a| + |b| ≤ 2 * x ∧ |a| + |b| ≤ 2 * ((4661 / 1000 : ℝ) - x) ∧ |a| + |b| ≤ 2 * y ∧ |a| + |b| ≤ 2 * ((4661 / 1000 : ℝ) - y)) →
      q ≤ ∑ j : Fin k, (if |a * ((X' j : ℝ) - x) + b * ((Y' j : ℝ) - y)| < 1 / 2 ∧ |(-b) * ((X' j : ℝ) - x) + a * ((Y' j : ℝ) - y)| < 1 / 2 then w' j else 0) := by
    intro x y a b hbox
    have hc := hcov x y a b hbox
    have h1 : (∑ j : Fin k, (if |a * ((X' j : ℝ) - x) + b * ((Y' j : ℝ) - y)| < 1 / 2 ∧ |(-b) * ((X' j : ℝ) - x) + a * ((Y' j : ℝ) - y)| < 1 / 2 then w' j else 0))
        = ∑ s : S, (if |a * ((X s.1 s.2 : ℝ) - x) + b * ((Y s.1 s.2 : ℝ) - y)| < 1 / 2 ∧ |(-b) * ((X s.1 s.2 : ℝ) - x) + a * ((Y s.1 s.2 : ℝ) - y)| < 1 / 2 then w s.1 s.2 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have h2 : (∑ s : S, (if |a * ((X s.1 s.2 : ℝ) - x) + b * ((Y s.1 s.2 : ℝ) - y)| < 1 / 2 ∧ |(-b) * ((X s.1 s.2 : ℝ) - x) + a * ((Y s.1 s.2 : ℝ) - y)| < 1 / 2 then w s.1 s.2 else 0))
        = ∑ i : Fin n, ∑ j : Fin (m i), (if |a * ((X i j : ℝ) - x) + b * ((Y i j : ℝ) - y)| < 1 / 2 ∧ |(-b) * ((X i j : ℝ) - x) + a * ((Y i j : ℝ) - y)| < 1 / 2 then w i j else 0) := by
      exact Fintype.sum_sigma _
    rw [h1, h2]
    exact hc
  exact Conjectures.SquarePacking.SeventeenWeightedSites4661Refute ⟨k, X', Y', w', q, hq, hmass', hcov'⟩

theorem Conjectures.Cuts.Refutecdea47684cf394f7638c7e58 : ¬ (let x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∃ (x2 : ℕ) (x3 : Fin x2 → ℕ) (x4 : (x4 : Fin x2) → Fin (x3 x4) → ℚ) (x5 : (x5 : Fin x2) → Fin (x3 x5) → ℚ) (x6 : (x6 : Fin x2) → Fin (x3 x6) → ℕ) (x7 : ℕ), (∀ (x8 x9 x10 x11 : ℝ), x10 ^ (2 : ℕ) + x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10| + |x11| ≤ (2 : ℝ) * x8 ∧ |x10| + |x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x8) ∧ |x10| + |x11| ≤ (2 : ℝ) * x9 ∧ |x10| + |x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x9) → x7 ≤ ∑ x13 : Fin x2, ∑ x14 : Fin (x3 x13), if x1 x8 x9 x10 x11 ↑(x4 x13 x14) ↑(x5 x13 x14) then x6 x13 x14 else (0 : ℕ)) ∧ ∑ x8 : Fin x2, ∑ x9 : Fin (x3 x8), x6 x8 x9 < (17 : ℕ) * x7) := by
  first
  | exact neg
