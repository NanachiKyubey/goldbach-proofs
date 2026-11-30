import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic


-- The first input isolates the interval controlled by a two-harmonic
-- moment bound for the dyadic cosine sum. The second retains the full
-- arc restrictions and upper bin thresholds in the remaining interval.

-- child 1 zh: 当 1000j 不超过 259L 时，证明高段素数和在深次弧上的分层预算。
-- child 1 en: Prove the high-prime deep minor arc bin budget when 1000j is at most 259L.
-- child 2 zh: 当 1000j 严格超过 259L 时，证明原中间振幅范围的分层预算。
-- child 2 en: Prove the original medium-height bin budget when 1000j strictly exceeds 259L.

theorem Conjectures.Cuts.Cutf2b85537c046ed961f514aa2
  (initialStrip :
    ∃ N : ℕ, ∀ n ≥ N,
      let L := max 1 (Nat.log 2 n / 2)
      let Q := (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun (limit : ℕ) => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ limit ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (limit : ℝ) / ((q : ℝ) * n)}
      let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
      let sq := fun t : ℝ => ‖∑ k ∈ Finset.range (n + 1),
        ((w k - if k ^ 3 ≤ n then w k else 0 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
      let scale := 1 + Real.log (n : ℝ)
      ∀ j : ℕ, 1000 * j ≤ 259 * L →
        let y := (2 : ℝ) ^ j * ((n : ℝ) * scale ^ 4)
        y * (∫ t in (0 : ℝ)..1, ({t : ℝ |
          t ∉ arcs Q ∧
          (1 / 2 : ℝ) < (∑ r ∈ Finset.range L,
            Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L : ℝ) ∧
          t ∉ arcs (Q ^ 2) ∧ y < sq t ∧ sq t ≤ 2 * y} : Set ℝ).indicator
          (fun _ => (1 : ℝ)) t) ≤ (n : ℝ) / (100000 * scale ^ 2))
  (remainingStrip :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := max 1 (Nat.log 2 n / 2)
      let Q := (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun (limit : ℕ) => {t : ℝ | ∃ q a : ℕ,
        1 ≤ q ∧ q ≤ limit ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ (limit : ℝ) / ((q : ℝ) * n)}
      let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
      let sq := fun t : ℝ => ‖∑ k ∈ Finset.range (n + 1),
        ((w k - if k ^ 3 ≤ n then w k else 0 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2
      let scale := 1 + Real.log (n : ℝ)
      ∀ j : ℕ, L / 4 < j → j < Nat.log 2 n + 3 → 259 * L < 1000 * j →
        let y := (2 : ℝ) ^ j * ((n : ℝ) * scale ^ 4)
        y < 4 * (n : ℝ) ^ 2 → y < (n : ℝ) ^ (7 / 4 : ℝ) →
        y * (∫ t in (0 : ℝ)..1, ({t : ℝ |
          t ∉ arcs Q ∧
          (1 / 2 : ℝ) < (∑ r ∈ Finset.range L,
            Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L : ℝ) ∧
          t ∉ arcs (Q ^ 2) ∧ y < sq t ∧ sq t ≤ 2 * y} : Set ℝ).indicator
          (fun _ => (1 : ℝ)) t) ≤ (n : ℝ) / (100000 * scale ^ 2)) :
  (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑x4 / (↑x6 * ↑x3)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => if Nat.Prime x4 then Real.log ↑x4 else (0 : ℝ); have x5 : ℕ → ℝ → ℝ := fun (x5 : ℕ) (x6 : ℝ) => ‖∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x4 x7 - if x7 ^ (3 : ℕ) ≤ x5 then x4 x7 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x7 * x6)) * Complex.I)‖ ^ (2 : ℕ); have x6 : ℕ → ℝ := fun (x6 : ℕ) => (1 : ℝ) + Real.log ↑x6; have x7 : ℕ → ℝ → Set ℝ := fun (x7 : ℕ) (x8 : ℝ) => {x9 : ℝ | x9 ∉ x3 x7 (x2 x7) ∧ (1 / 2 : ℝ) < (∑ x10 ∈ Finset.range (x1 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x10 + (1 : ℕ)) * x9)) / ↑(x1 x7) ∧ x9 ∉ x3 x7 (x2 x7 ^ (2 : ℕ)) ∧ x8 < x5 x7 x9 ∧ x5 x7 x9 ≤ (2 : ℝ) * x8}; ∃ (x8 : ℕ),   ∀ x9 ≥ x8,     Even x9 →       ∀ (x12 : ℕ),         x1 x9 / (4 : ℕ) < x12 →           x12 < Nat.log (2 : ℕ) x9 + (3 : ℕ) →             have x15 : ℝ := (2 : ℝ) ^ x12 * (↑x9 * x6 x9 ^ (4 : ℕ));             x15 < (4 : ℝ) * ↑x9 ^ (2 : ℕ) → x15 < ↑x9 ^ (7 / 4 : ℝ) → x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x9 x15).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x9 / ((100000 : ℝ) * x6 x9 ^ (2 : ℕ))) := by
  obtain ⟨Ns, hs⟩ := initialStrip
  obtain ⟨Nr, hr⟩ := remainingStrip
  refine ⟨max Ns Nr, ?_⟩
  intro n hn heven j hquarter htop
  dsimp only
  intro hupper hmiddle
  by_cases h : 1000 * j ≤ 259 * max 1 (Nat.log 2 n / 2)
  · exact hs n (Nat.le_trans (Nat.le_max_left _ _) hn) j h
  · exact hr n (Nat.le_trans (Nat.le_max_right _ _) hn) heven j hquarter htop
      (Nat.lt_of_not_ge h) hupper hmiddle
