import Mathlib
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.LogCorrelationIff

theorem Conjectures.Goldbach.MajorUpperToGoldbach :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
      Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
    let major := fun n : ℕ =>
      intervalIntegral (fun t => (arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    let conv := fun (u v : ℕ → ℝ) (n : ℕ) => Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (major n).re ≤ conv w w n + e * (n : ℝ)) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  intro w E S Q arcs f major conv hupper
  obtain ⟨c, N₀, hc, hfloor⟩ := Conjectures.Goldbach.ArcMajorFloor
  have he : 0 < c / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := hupper (c / 2) he
  refine ⟨max (max N₀ N₁) 1, ?_⟩
  intro n hn hev
  have hn₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ N₁) (le_max_left (max N₀ N₁) 1)) hn
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_right N₀ N₁) (le_max_left (max N₀ N₁) 1)) hn
  have h1 := hfloor n hn₀ hev
  have h2 := hN₁ n hn₁ hev
  have hnpos : 0 < (n : ℝ) := by
    have hnat : 0 < n := by
      have h1n : 1 ≤ n := le_trans (le_max_right (max N₀ N₁) 1) hn
      omega
    exact_mod_cast hnat
  have hpos : 0 < conv w w n := by nlinarith
  exact (Conjectures.Goldbach.LogCorrelationIff n).mp hpos
