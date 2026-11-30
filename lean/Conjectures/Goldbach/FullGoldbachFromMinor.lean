import Mathlib
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.EffectiveArcEndpointBridge
import Conjectures.Goldbach.LogCorrelationIff

theorem Conjectures.Goldbach.FullGoldbachFromMinor :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) =>
      Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * E ((k : ℝ) * t))
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let f := fun (n : ℕ) (t : ℝ) => (S n t) ^ 2 * E (-(n : ℝ) * t)
    let major := fun n : ℕ =>
      intervalIntegral (fun t => (arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    let minor := fun n : ℕ =>
      intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    ∀ (B : ℕ) (c : ℝ), 4 ≤ B → 0 < c →
      (∀ n : ℕ, 4 ≤ n → n ≤ B → Even n →
        0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p))) →
      (∀ n : ℕ, B < n → Even n → c * (n : ℝ) ≤ (major n).re) →
      (∀ n : ℕ, B < n → Even n → -(c / 2 * (n : ℝ)) ≤ (minor n).re) →
      ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  intro w E S Q arcs f major minor B c hB hc hfin hmaj hmin
  have hpos : ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) :=
    Conjectures.Goldbach.EffectiveArcEndpointBridge B c hB hc hfin
      (fun n hn hev => hmaj n hn hev) (fun n hn hev => hmin n hn hev)
  intro n hn hev
  exact (Conjectures.Goldbach.LogCorrelationIff n).mp (hpos n hn hev)

namespace Conjectures.Goldbach.FullGoldbachFromMinor_aux

/-- Eventual form: the verified major-arc floor supplies the major premise above its own threshold, so a
signed minor-arc saving together with finite checks up to every prescribed bound gives every even
number as a sum of two primes.  The finite premise is the deliverable of the finite-range branch. -/
theorem eventual_form :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) =>
      Finset.sum (Finset.range (n + 1)) (fun k => (w k : ℂ) * E ((k : ℝ) * t))
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let f := fun (n : ℕ) (t : ℝ) => (S n t) ^ 2 * E (-(n : ℝ) * t)
    let major := fun n : ℕ =>
      intervalIntegral (fun t => (arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    let minor := fun n : ℕ =>
      intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    (∀ B : ℕ, 4 ≤ B → ∀ n : ℕ, 4 ≤ n → n ≤ B → Even n →
      0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p))) →
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (minor n).re) →
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  intro w E S Q arcs f _major minor hfin hminor
  obtain ⟨c, N₀, hc, hfloor⟩ := Conjectures.Goldbach.ArcMajorFloor
  have he : 0 < c / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := hminor (c / 2) he
  have hB : 4 ≤ max 4 (max N₀ N₁) := le_max_left 4 (max N₀ N₁)
  have hpos : ∀ n : ℕ, 4 ≤ n → Even n →
      0 < Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)) :=
    Conjectures.Goldbach.EffectiveArcEndpointBridge (max 4 (max N₀ N₁)) c hB hc
      (hfin (max 4 (max N₀ N₁)) hB)
      (fun n hn hev => hfloor n (le_trans (le_trans (le_max_left N₀ N₁) (le_max_right 4 (max N₀ N₁)))
        (le_of_lt hn)) hev)
      (fun n hn hev => hN₁ n (le_trans (le_trans (le_max_right N₀ N₁) (le_max_right 4 (max N₀ N₁)))
        (le_of_lt hn)) hev)
  intro n hn hev
  exact (Conjectures.Goldbach.LogCorrelationIff n).mp (hpos n hn hev)

end Conjectures.Goldbach.FullGoldbachFromMinor_aux
