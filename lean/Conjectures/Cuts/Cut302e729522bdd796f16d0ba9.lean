import Mathlib

-- child 1 zh: 有限块区间 L = ⌊log₂(101N/800)⌋ ≤ 139（即上游 69 个有限块 L ∈ [71, 139]）在 GRH 下的加权下界 U < W。
-- child 1 en: GRH weighted lower bound U < W on the 69 finite slabs with L = floor(log_2(101N/800)) <= 139.
-- child 2 zh: 渐近尾部 L = ⌊log₂(101N/800)⌋ ≥ 140（对应 Collatz-Wielandt 尾部界）在 GRH 下的加权下界 U < W。
-- child 2 en: GRH weighted lower bound U < W on the asymptotic Collatz-Wielandt tail with L = floor(log_2(101N/800)) >= 140.
theorem Conjectures.Cuts.Cut302e729522bdd796f16d0ba9 :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → Nat.log 2 (101 * N / 800) ≤ 139 → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ∑ f : Fin j → Fin 4, if ∑ i, 2 ^ ((f i : ℕ) + 1) < 24 then 1 else 0; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W)) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → 140 ≤ Nat.log 2 (101 * N / 800) → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ∑ f : Fin j → Fin 4, if ∑ i, 2 ^ ((f i : ℕ) + 1) < 24 then 1 else 0; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W)) →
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
  by_cases hL : Nat.log 2 (101 * N / 800) ≤ 139
  · obtain ⟨d, hd7, hd10, hlt⟩ := h₁ hgrh N hN hEven hL
    refine ⟨d, hd7, hd10, ?_⟩
    simpa only [bad_sum_eq_card] using hlt
  · obtain ⟨d, hd7, hd10, hlt⟩ := h₂ hgrh N hN hEven (by omega)
    refine ⟨d, hd7, hd10, ?_⟩
    simpa only [bad_sum_eq_card] using hlt
