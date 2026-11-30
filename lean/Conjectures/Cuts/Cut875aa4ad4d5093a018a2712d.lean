import Mathlib

-- child 1 zh: 在 GRH 下，将素数权重替换为 von Mangoldt 权重 Λ 后的加权和 W_Λ 满足 U + 1000√N log N < W_Λ。
-- child 1 en: Under GRH, the von Mangoldt weighted representation sum W_Lambda satisfies U + 1000 * sqrt(N) * log(N) < W_Lambda.
-- child 2 zh: 无条件素数幂误差上界：对 N > (2¹³ − 2)·2⁶¹ + 4·10¹⁸ 及 7 ≤ d ≤ 10，有 |W_Λ − W| ≤ 1000√N log N。
-- child 2 en: Unconditional prime-power difference bound: for N > (2^13 - 2)*2^61 + 4*10^18 and 7 <= d <= 10, |W_Lambda - W| <= 1000 * sqrt(N) * log(N).
theorem Conjectures.Cuts.Cut875aa4ad4d5093a018a2712d :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cntL : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let WL : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ∑ f : Fin j → Fin 4, if ∑ i, 2 ^ ((f i : ℕ) + 1) < 24 then 1 else 0; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U + 1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) < WL)) →
    (∀ N d : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → 7 ≤ d → d ≤ 10 → (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let cntL : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let WL : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); |WL - W| ≤ 1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W)) := by
  intro h₁ h₂ hgrh N hN hEven
  have bad_sum_eq_card : ∀ j : ℕ,
      (∑ f : Fin j → Fin 4, if ∑ i, 2 ^ ((f i : ℕ) + 1) < 24 then 1 else 0) =
      ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card := by
    intro j
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have h2 : ∑ i : Fin j, 2 ^ ((f i : ℕ) + 1) = 2 * ∑ i : Fin j, 2 ^ (f i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.pow_succ, mul_comm]
    rw [h2]
    have hiff : (2 * ∑ i : Fin j, 2 ^ (f i : ℕ) < 24) ↔ (∑ i : Fin j, 2 ^ (f i : ℕ) < 12) := by omega
    simp [hiff]
  obtain ⟨d, hd7, hd10, hlt⟩ := h₁ hgrh N hN hEven
  have hdiff := h₂ N d hN hd7 hd10
  refine ⟨d, hd7, hd10, ?_⟩
  dsimp only at hlt hdiff ⊢
  simp only [bad_sum_eq_card] at hlt
  have hle : _ ≤ 1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := (le_abs_self _).trans hdiff
  linarith
