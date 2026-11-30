import Mathlib

-- child 1 zh: 偶数位移上的中段带符号超额：位移 h ≤ ⌊√n⌋ 且 h 为偶数时，超额至多 n/9216。
-- child 1 en: Even-lag moderate half of the signed excess: lags h at most floor(sqrt n) are bounded by n/9216.
-- child 2 zh: 同一中段区间上奇数位移部分的带符号超额，同样至多 n/9216。
-- child 2 en: Odd-lag part of the same moderate range, also bounded by n/9216.

theorem Conjectures.Cuts.Cut8629870d0e22453bc08a0510
    (h₁ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then (if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) else (0 : ℝ)) ≤ ↑x13 / (9216 : ℝ)))
    (h₂ : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if ¬ Even x16 then (if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) else (0 : ℝ)) ≤ ↑x13 / (9216 : ℝ))) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x16 ≤ x13.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (4608 : ℝ)) := by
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
  change ∀ m ≥ N₁, Even m → 2 * ∑ h ∈ Finset.Icc (L m ^ 2 + 1) m, (if Even h then (if h ≤ Nat.sqrt m then f m h else 0) else 0) ≤ (m : ℝ) / (9216 : ℝ) at hN₁
  change ∀ m ≥ N₂, Even m → 2 * ∑ h ∈ Finset.Icc (L m ^ 2 + 1) m, (if ¬ Even h then (if h ≤ Nat.sqrt m then f m h else 0) else 0) ≤ (m : ℝ) / (9216 : ℝ) at hN₂
  change 2 * ∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if h ≤ Nat.sqrt n then f n h else 0) ≤ (n : ℝ) / (4608 : ℝ)
  have hpoint : ∀ h : ℕ, (if h ≤ Nat.sqrt n then f n h else 0) =
      (if Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0) +
      (if ¬ Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0) := by
    intro h
    by_cases hE : Even h
    · simp [hE]
    · simp [hE]
  have hsum : (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if h ≤ Nat.sqrt n then f n h else 0)) =
      (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0)) +
      (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n, (if ¬ Even h then (if h ≤ Nat.sqrt n then f n h else 0) else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => hpoint h)
  have e1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn) he
  have e2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn) he
  rw [hsum]
  linarith
