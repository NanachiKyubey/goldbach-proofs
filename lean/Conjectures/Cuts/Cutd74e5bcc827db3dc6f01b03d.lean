import Mathlib

open Finset

/- child 1 zh: Type II 中段：平方根与 n^(3/4) 之间的频段在深次弧上逐点不超过目标界的四分之一。
   child 1 en: Type II middle band: the frequencies between sqrt n and n^(3/4) meet one quarter of the target pointwise bound on the deep minor arcs.
   child 2 zh: Type II 高段：n^(3/4) 以上的频段在深次弧上逐点不超过目标界的四分之一。
   child 2 en: Type II upper band: the frequencies above n^(3/4) meet the other quarter of the target pointwise bound.
   Source: the further bisection of the Type II band follows the standard dyadic band decomposition of the type2 dyadic-matrix route in goldbach-proofs (FrontierType2B2B4, FrontierType2B3B4). -/

theorem Conjectures.Cuts.Cutd74e5bcc827db3dc6f01b03d
    (hMid : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x7 x11 → ‖∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0‖ ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8))
    (hHigh : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x7 x11 → ‖∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ ¬ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0‖ ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x7 x11 → ‖∑ x16 ∈ Finset.range (x11 + (1 : ℕ)) with ¬x16 ≤ x11.sqrt, (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13)‖ ≤ (1 / 2 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8)) := by

  intro x1 x2 x3 x4 x5 x6 x7
  intro x8 hx8
  obtain ⟨x10, h10⟩ := hMid x8 hx8
  obtain ⟨x10', h10'⟩ := hHigh x8 hx8
  refine ⟨max x10 x10', ?_⟩
  intro x11 hx11 x13 hx13 hxnot
  have hmid := h10 x11 (le_trans (le_max_left _ _) hx11) x13 hx13 hxnot
  have hhigh := h10' x11 (le_trans (le_max_right _ _) hx11) x13 hx13 hxnot
  have hsum : (∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0) =
      (∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0) +
      (∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ ¬ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x16 hx16
    by_cases h1 : x16 ≤ x11.sqrt
    · simp [h1]
    · by_cases h2 : x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊
      · simp [h1, h2]
      · simp [h1, h2]
  have hmidR : ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖
      ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by
    have h := hmid
    simpa only [Finset.sum_filter] using h
  have hhighR : ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ ¬ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖
      ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by
    have h := hhigh
    simpa only [Finset.sum_filter] using h
  have htriR : ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖
      ≤ ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖ +
        ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ ¬ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖ := by
    rw [hsum]
    exact norm_add_le _ _
  have hquarter : (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) + (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8)
      = (1 / 2 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by
    have hq : (1/4:ℝ) + (1/4:ℝ) = (1/2:ℝ) := by norm_num
    calc (1/4:ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) + (1/4:ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8)
        = ((1/4:ℝ) + (1/4:ℝ)) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by rw [add_mul]
      _ = (1/2:ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by rw [hq]
  have hgoal : ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)) with ¬x16 ≤ x11.sqrt, (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13))‖
      ≤ (1 / 2 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by
    calc ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)) with ¬x16 ≤ x11.sqrt, (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13))‖
        = ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖ := by
          simp only [Finset.sum_filter]
      _ ≤ ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖ +
            ‖(∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬ x16 ≤ x11.sqrt ∧ ¬ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else 0)‖ := htriR
      _ ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) + (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := add_le_add hmidR hhighR
      _ = (1 / 2 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := hquarter
  exact hgoal
