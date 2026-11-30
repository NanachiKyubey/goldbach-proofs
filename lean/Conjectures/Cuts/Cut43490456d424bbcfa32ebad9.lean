import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

-- child 1 zh: 短段位移：偶数 h ≤ ⌊⌊√n⌋⌋ 的部分，带符号超额至多 n/18432。
-- child 1 en: Short even lags: even h at most floor(sqrt (sqrt n)) are bounded by n/18432.
-- child 2 zh: 中段位移：偶数且 ⌊⌊√n⌋⌋ < h ≤ ⌊√n⌋ 的部分，带符号超额也至多 n/18432。
-- child 2 en: Intermediate even lags: even h with floor(sqrt (sqrt n)) below h and h at most floor(sqrt n), also bounded by n/18432.

theorem Conjectures.Cuts.Cut43490456d424bbcfa32ebad9
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then if x16 ≤ (x13.sqrt).sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (18432 : ℝ)))
    (h₂ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then if (x13.sqrt).sqrt < x16 ∧ x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (18432 : ℝ))) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (9216 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨Max.max N₁ N₂, ?_⟩
  intro n hn he
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let Q : ℕ → ℕ := fun m => Nat.log 2 (m + 2) ^ 2
  let arcs : ℕ → Set ℝ := fun m => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q m ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q m : ℝ) / ((q : ℝ) * (m : ℝ))}
  let low : ℕ → ℕ → ℝ := fun m k => if k ^ 3 ≤ m then w k else 0
  let high : ℕ → ℕ → ℝ := fun m k => w k - low m k
  let L : ℕ → ℕ := fun m => Max.max 1 (Nat.log 2 m / 2)
  let K : ℕ → ℝ → ℝ := fun m t => (∑ j ∈ Finset.range (L m), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L m : ℝ)
  let B : ℕ → Set ℝ := fun m => {t : ℝ | t ∉ arcs m ∧ (1 / 2 : ℝ) < K m t}
  let V : ℕ → ℕ → ℝ := fun m h => intervalIntegral ((B m).indicator fun t => Real.cos (2 * Real.pi * (h : ℝ) * t)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
  let A : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m h a => ∑ k ∈ Finset.range (m + 1 - h), a k * a (k + h)
  let rho : ℕ → ℝ := fun h => if 2 ∣ h then ((15 / 32 : ℝ) * if 3 ∣ h then (2 : ℝ) else (1 : ℝ)) * if 5 ∣ h then (4 : ℝ) else (3 : ℝ) else (0 : ℝ)
  let f : ℕ → ℕ → ℝ := fun m h => (A m h (high m) - ((m + 1 - h : ℕ) : ℝ) * rho h) * V m h
  have hts : Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (Nat.sqrt_le_self n)
  change ∀ m ≥ N₁, Even m → 2 * ∑ h ∈ Finset.Icc (L m ^ 2 + 1) m, (if Even h then (if h ≤ Nat.sqrt (Nat.sqrt m) then f m h else 0) else 0) ≤ (m : ℝ) / (18432 : ℝ) at hN₁
  change ∀ m ≥ N₂, Even m → 2 * ∑ h ∈ Finset.Icc (L m ^ 2 + 1) m, (if Even h then (if Nat.sqrt (Nat.sqrt m) < h ∧ h ≤ Nat.sqrt m then f m h else 0) else 0) ≤ (m : ℝ) / (18432 : ℝ) at hN₂
  change 2 * ∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0) ≤ (n : ℝ) / (9216 : ℝ)
  have hpoint : ∀ h : ℕ, (if Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0) =
      (if Even h then (if h ≤ Nat.sqrt (Nat.sqrt n) then f n h else 0) else 0) +
      (if Even h then (if Nat.sqrt (Nat.sqrt n) < h ∧ h ≤ Nat.sqrt n then f n h else 0) else 0) := by
    intro h
    by_cases hE : Even h
    · simp only [hE, ite_true]
      by_cases h1 : h ≤ Nat.sqrt (Nat.sqrt n)
      · have h2 : h ≤ Nat.sqrt n := le_trans h1 hts
        have h3 : ¬ Nat.sqrt (Nat.sqrt n) < h := not_lt.mpr h1
        simp [h1, h2, h3]
      · have h2 : Nat.sqrt (Nat.sqrt n) < h := lt_of_not_ge h1
        by_cases h3 : h ≤ Nat.sqrt n
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
    · simp [hE]
  have hsum : (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0)) =
      (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if Even h then (if h ≤ Nat.sqrt (Nat.sqrt n) then f n h else 0) else 0)) +
      (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if Even h then (if Nat.sqrt (Nat.sqrt n) < h ∧ h ≤ Nat.sqrt n then f n h else 0) else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => hpoint h)
  have e1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn) he
  have e2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn) he
  rw [hsum]
  linarith
