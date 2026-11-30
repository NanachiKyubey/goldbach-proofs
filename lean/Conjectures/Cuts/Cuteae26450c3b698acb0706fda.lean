import Mathlib

open MeasureTheory Set
open scoped BigOperators

-- child 1 zh: 左半目标区间上的好频率计数下界。
-- child 1 en: Lower bound for good frequencies in the lower target interval.
-- child 2 zh: 右半目标区间上的好频率计数下界。
-- child 2 en: Lower bound for good frequencies in the upper target interval.

theorem Conjectures.Cuts.Cuteae26450c3b698acb0706fda
    (h₁ : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      let S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n u t =>
        ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
      let B : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let H : ℕ → ℕ := fun n => 256 * B n * (Nat.log 2 (n + 2)) ^ 2
      let W : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let A : ℕ → ℂ := fun n => ∫ t in (0 : ℝ)..1,
        (W n)ᶜ.indicator (fun u => S n w u ^ 2 * E (-(n : ℝ) * u)) t
      let C : ℕ → ℕ → ℂ := fun n m => ∫ t in (0 : ℝ)..1,
        (W n)ᶜ.indicator (fun u => S n w u ^ 2 * E (-(m : ℝ) * u)) t
      (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
        (({m ∈ Finset.Icc n (n + n / 2) |
          (C n m).re ≤ (A n).re + η / 2 * (n : ℝ)}).card : ℝ))
    (h₂ : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      let S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n u t =>
        ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
      let B : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let H : ℕ → ℕ := fun n => 256 * B n * (Nat.log 2 (n + 2)) ^ 2
      let W : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
      let A : ℕ → ℂ := fun n => ∫ t in (0 : ℝ)..1,
        (W n)ᶜ.indicator (fun u => S n w u ^ 2 * E (-(n : ℝ) * u)) t
      let C : ℕ → ℕ → ℂ := fun n m => ∫ t in (0 : ℝ)..1,
        (W n)ᶜ.indicator (fun u => S n w u ^ 2 * E (-(m : ℝ) * u)) t
      (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
        (({m ∈ Finset.Icc (n + n / 2 + 1) (2 * n) |
          (C n m).re ≤ (A n).re + η / 2 * (n : ℝ)}).card : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (4 : ℝ) / x11 ^ (2 : ℕ) * (↑x14 : ℝ) ^ (3 / 4 : ℝ) ≤ (↑{x17 ∈ Finset.Icc x14 ((2 : ℕ) * x14) | (x10 x14 x17).re ≤ (x9 x14).re + x11 / (2 : ℝ) * (↑x14 : ℝ)}.card : ℝ)) := by
  intro weight phase fourier logScale kernel cubeScale arcWidth wideArcs deepMinor deepCoeff η hη
  obtain ⟨N₁, hN₁⟩ := h₁ η hη
  obtain ⟨N₂, hN₂⟩ := h₂ η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hLow := hN₁ n hn₁ hEven
  have hHigh := hN₂ n hn₂ hEven
  change (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
    (({m ∈ Finset.Icc n (n + n / 2) |
      (deepCoeff n m).re ≤ (deepMinor n).re + η / 2 * (n : ℝ)}).card : ℝ) at hLow
  change (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
    (({m ∈ Finset.Icc (n + n / 2 + 1) (2 * n) |
      (deepCoeff n m).re ≤ (deepMinor n).re + η / 2 * (n : ℝ)}).card : ℝ) at hHigh
  let mid := n + n / 2
  let good : ℕ → Prop := fun m =>
    (deepCoeff n m).re ≤ (deepMinor n).re + η / 2 * (n : ℝ)
  let low := (Finset.Icc n mid).filter good
  let high := (Finset.Icc (mid + 1) (2 * n)).filter good
  have hDisjoint : Disjoint (Finset.Icc n mid) (Finset.Icc (mid + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro m hmLow hmHigh
    have hLow' := Finset.mem_Icc.mp hmLow
    have hHigh' := Finset.mem_Icc.mp hmHigh
    omega
  have hGood : {m ∈ Finset.Icc n (2 * n) | good m} = low ∪ high := by
    ext m
    dsimp only [low, high]
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hm₁, hm₂⟩, hg⟩
      by_cases hm : m ≤ mid
      · exact Or.inl ⟨⟨hm₁, hm⟩, hg⟩
      · exact Or.inr ⟨⟨by omega, hm₂⟩, hg⟩
    · rintro (⟨⟨hm₁, hm₂⟩, hg⟩ | ⟨⟨hm₁, hm₂⟩, hg⟩)
      · exact ⟨⟨hm₁, by omega⟩, hg⟩
      · exact ⟨⟨by omega, hm₂⟩, hg⟩
  have hCard : ({m ∈ Finset.Icc n (2 * n) | good m}).card = low.card + high.card := by
    rw [hGood, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro m hmLow hmHigh
    exact Finset.disjoint_left.mp hDisjoint
      (Finset.mem_filter.mp hmLow).1 (Finset.mem_filter.mp hmHigh).1
  have hLowR : (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (low.card : ℝ) := by
    exact_mod_cast hLow
  have hHighR : (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (high.card : ℝ) := by
    exact_mod_cast hHigh
  change (4 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
    (({m ∈ Finset.Icc n (2 * n) | good m}).card : ℝ)
  calc
    (4 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) =
        (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) +
          (2 / η ^ (2 : ℕ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
    _ ≤ (low.card : ℝ) + (high.card : ℝ) := add_le_add hLowR hHighR
    _ = (({m ∈ Finset.Icc n (2 * n) | good m}).card : ℝ) := by
      rw [hCard]
      push_cast
      ring
