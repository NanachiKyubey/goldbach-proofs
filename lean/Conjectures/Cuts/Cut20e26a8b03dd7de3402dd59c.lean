import Mathlib

-- child 1 zh: 中带（(log₂(n+2))² < q ≤ ⌊n^(1/5)⌋₊，窄窗半径 Q·n^(1/6)/(qn)）上素数平方积分减去主项模型的实部满足无条件单侧下界 ≥ -εn。
-- child 1 en: Signed middle-band remainder floor: on (log₂(n+2))² < q ≤ ⌊n^(1/5)⌋₊ with narrow radius Q·n^(1/6)/(qn), the real part of (prime square integral minus principal model) is ≥ -εn for all sufficiently large even n.
-- child 2 zh: 中带（(log₂(n+2))² < q ≤ ⌊n^(1/5)⌋₊，窄窗半径 Q·n^(1/6)/(qn)）上的主项模型实部满足无条件单侧下界 ≥ -εn。
-- child 2 en: Middle-band principal model floor: on (log₂(n+2))² < q ≤ ⌊n^(1/5)⌋₊ with narrow radius Q·n^(1/6)/(qn), the real part of the principal arc model is ≥ -εn for all sufficiently large even n.

theorem Conjectures.Cuts.Cut20e26a8b03dd7de3402dd59c
    (hSignedMid :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
        ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
      let midBand := fun n : ℕ =>
        {t : ℝ | ∃ q a : ℕ, Q n < q ∧ 1 ≤ q ∧ q ≤ A n ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
      let M := fun n : ℕ =>
        ∑ q ∈ Finset.Ioc (Q n) (A n),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            ∫ t in (0 : ℝ)..1,
              ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} ∩ Set.Ioc (0 : ℝ) 1).indicator
                (fun t => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                  ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (t - (a : ℝ) / (q : ℝ)))) ^ 2 * E (-(n : ℝ) * t)) t
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(e * (n : ℝ)) ≤ ((∫ t in (0 : ℝ)..1, (midBand n).indicator (f n) t) - M n).re)
    (hModelFloor :
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let M := fun n : ℕ =>
        ∑ q ∈ Finset.Ioc (Q n) (A n),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            ∫ t in (0 : ℝ)..1,
              ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} ∩ Set.Ioc (0 : ℝ) 1).indicator
                (fun t => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                  ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (t - (a : ℝ) / (q : ℝ)))) ^ 2 * E (-(n : ℝ) * t)) t
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(e * (n : ℝ)) ≤ (M n).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → Even x11 → -(x8 * (↑x11 : ℝ)) ≤ (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x11).indicator (x6 x11) x14).re) := by
  dsimp only
  intro e he
  have he2 : 0 < e / 2 := by positivity
  obtain ⟨N₁, h₁⟩ := hSignedMid (e / 2) he2
  obtain ⟨N₂, h₂⟩ := hModelFloor (e / 2) he2
  refine ⟨max N₁ N₂, fun n hn hEven => ?_⟩
  have a := h₁ n ((le_max_left N₁ N₂).trans hn) hEven
  have b := h₂ n ((le_max_right N₁ N₂).trans hn) hEven
  dsimp only at a b
  rw [Complex.sub_re] at a
  linarith
