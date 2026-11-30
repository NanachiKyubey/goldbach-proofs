import Mathlib

-- child 1 zh: 在原长位移上，模 210 密度中心化的总超额至多为同余位移超额的 48 倍加任意小的线性误差，两边均含系数 2。
-- child 1 en: The total centered long-lag excess is at most 48 times its part on multiples of 210 plus epsilon times n eventually, including the original factor two.
-- child 2 zh: 只对 210 倍位移估计高段真实素数对，用恒定密度 35/8 中心化，保留原掩膜与系数 2，对充分大的偶数控制在 n/442368。
-- child 2 en: On lags divisible by 210 bound the actual high-prime correlation centered at density 35/8 by n/442368, with the original mask and factor two, for all sufficiently large even n.

theorem Conjectures.Cuts.Cutd172e9a2335b55d1403d3190
    (hc : (by
      classical
      let x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)
      let x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(x1 x2) / (↑x4 * ↑x2)}
      let x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ))
      let x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / ↑(x3 x4)
      let x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}
      let x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x7 * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
      let x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)
      let x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => if x9 ^ (3 : ℕ) ≤ x8 then x7 x9 else (0 : ℝ)
      let x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x7 x10 - x8 x9 x10
      let x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ) - x11), x9 x10 x12 * x9 x10 (x12 + x11)
      let x11 : ℕ → ℝ := fun (x11 : ℕ) => (210 : ℝ) / (48 : ℝ) ^ (2 : ℕ) * ↑{x12 ∈ Finset.range (210 : ℕ) | x12.Coprime (210 : ℕ) ∧ (x11 + (210 : ℕ) - x12).Coprime (210 : ℕ)}.card
      let H := fun n : ℕ => Finset.Icc ((x3 n)^2+1) n
      let T := fun n : ℕ => 2*∑ h ∈ H n, (x10 n h - ((n+1-h:ℕ):ℝ)*x11 h)*x6 n h
      let U := fun n : ℕ => 2*∑ h ∈ (H n).filter (fun h => 210 ∣ h), (x10 n h - ((n+1-h:ℕ):ℝ)*(35/8))*x6 n h
      exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, T n ≤ 48*U n + ε*n))
    (hu : (by
      classical
      let x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)
      let x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(x1 x2) / (↑x4 * ↑x2)}
      let x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ))
      let x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / ↑(x3 x4)
      let x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}
      let x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x7 * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
      let x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)
      let x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => if x9 ^ (3 : ℕ) ≤ x8 then x7 x9 else (0 : ℝ)
      let x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x7 x10 - x8 x9 x10
      let x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ) - x11), x9 x10 x12 * x9 x10 (x12 + x11)
      let H := fun n : ℕ => Finset.Icc ((x3 n)^2+1) n
      let U := fun n : ℕ => 2*∑ h ∈ (H n).filter (fun h => 210 ∣ h), (x10 n h - ((n+1-h:ℕ):ℝ)*(35/8))*x6 n h
      exact ∃ P : ℕ, ∀ n ≥ P, Even n → U n ≤ (n:ℝ)/442368)) : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(x1 x2) / (↑x4 * ↑x2)}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ)); have x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / ↑(x3 x4); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x7 * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => if x9 ^ (3 : ℕ) ≤ x8 then x7 x9 else (0 : ℝ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x7 x10 - x8 x9 x10; have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ) - x11), x9 x10 x12 * x9 x10 (x12 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => (210 : ℝ) / (48 : ℝ) ^ (2 : ℕ) * ↑{x12 ∈ Finset.range (210 : ℕ) | x12.Coprime (210 : ℕ) ∧ (x11 + (210 : ℕ) - x12).Coprime (210 : ℕ)}.card; ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → (2 : ℝ) * ∑ x16 ∈ Finset.Icc (x3 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, (x10 x13 x16 - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x6 x13 x16 ≤ ↑x13 / (4608 : ℝ)) := by
  classical
  let x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ)
  let x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - ↑x5 / ↑x4| ≤ ↑(x1 x2) / (↑x4 * ↑x2)}
  let x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ))
  let x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / ↑(x3 x4)
  let x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}
  let x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x7 * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
  let x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)
  let x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => if x9 ^ (3 : ℕ) ≤ x8 then x7 x9 else (0 : ℝ)
  let x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x7 x10 - x8 x9 x10
  let x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ) - x11), x9 x10 x12 * x9 x10 (x12 + x11)
  let x11 : ℕ → ℝ := fun (x11 : ℕ) => (210 : ℝ) / (48 : ℝ) ^ (2 : ℕ) * ↑{x12 ∈ Finset.range (210 : ℕ) | x12.Coprime (210 : ℕ) ∧ (x11 + (210 : ℕ) - x12).Coprime (210 : ℕ)}.card
  let H := fun n : ℕ => Finset.Icc ((x3 n)^2+1) n
  let T := fun n : ℕ => 2*∑ h ∈ H n, (x10 n h - ((n+1-h:ℕ):ℝ)*x11 h)*x6 n h
  let U := fun n : ℕ => 2*∑ h ∈ (H n).filter (fun h => 210 ∣ h), (x10 n h - ((n+1-h:ℕ):ℝ)*(35/8))*x6 n h
  have hcomp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, T n ≤ 48*U n + ε*n := hc
  have hclass : ∃ P : ℕ, ∀ n ≥ P, Even n → U n ≤ (n:ℝ)/442368 := hu
  obtain ⟨S,hS⟩ := hcomp (1/9216) (by norm_num)
  obtain ⟨P,hP⟩ := hclass
  refine ⟨max S P, ?_⟩
  intro n hn he
  change T n ≤ (n:ℝ)/4608
  linarith only [hS n (by omega), hP n (by omega) he]
