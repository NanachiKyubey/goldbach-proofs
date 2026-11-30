import Mathlib

-- child 1 zh: 逐卷积估计把冯·曼戈尔特权换成素数权时产生的素数幂误差。
-- child 1 en: Bound the prime-power error in each smoothed convolution when replacing von Mangoldt weights by prime weights.
-- child 2 zh: 在整个高区，把显式素数幂误差的 58 倍控制在 N/1000 以内。
-- child 2 en: Bound 58 times the explicit prime-power error by N/1000 throughout the high range.
-- child 3 zh: 证明有限的 Fejér 加权算子把逐点误差至多放大 58 倍。
-- child 3 en: Show that the finite weighted operator amplifies a uniform convolution error by at most 58.
-- child 4 zh: 在 Dirichlet GRH 下，对每个高区偶数找出一个阶数，使冯·曼戈尔特加权和超过 N/500。
-- child 4 en: Under Dirichlet GRH choose a degree for which the von Mangoldt weighted sum exceeds N/500.

theorem Conjectures.Cuts.Cut76d5a2b569d642e7a8dd6f65 :
    (∀ N M : ℕ, 2 ≤ N → M ≤ N →
      let θ : ℕ → ℝ := fun n : ℕ => if Nat.Prime n then Real.log (n:ℝ) else 0
      let w : ℕ → ℝ := fun n : ℕ => Real.sin (Real.pi * (n:ℝ) / (N:ℝ)) ^ 2
      let conv : (ℕ → ℝ) → ℕ → ℝ := fun (g : ℕ → ℝ) (M : ℕ) => ∑ n ∈ Finset.Ico 1 M, g n * g (M-n) * w n * w (M-n)
      |conv (fun n : ℕ => ArithmeticFunction.vonMangoldt n) M - conv θ M| ≤ 2 * Real.log (N:ℝ) * (Real.log 4 * Real.sqrt (N:ℝ) + 2 * (N:ℝ)^(1/3:ℝ) * Real.log (N:ℝ))) →
    (∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N →
      58 * (2 * Real.log (N:ℝ) * (Real.log 4 * Real.sqrt (N:ℝ) + 2 * (N:ℝ)^(1/3:ℝ) * Real.log (N:ℝ))) ≤ (N:ℝ)/1000) →
    (∀ N d : ℕ, (2^13-2)*2^61 + 4*10^18 < N → 7 ≤ d → d ≤ 10 →
      ∀ (f g : ℕ → ℝ) (E : ℝ), (∀ M : ℕ, M ≤ N → |f M - g M| ≤ E) →
      let L : ℕ := Nat.log 2 (101*N/800)
      let Le : ℝ := ((L-2:ℕ):ℝ)
      let wf : ℕ → ℝ := fun m : ℕ => if m = 1 ∨ m = L then 1/3 else if m = 2 ∨ m+1=L then 2/3 else 1
      let c : ℕ → ℝ := fun r : ℕ => (Nat.choose d r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d
      let W : (ℕ → ℝ) → ℝ := fun (f : ℕ → ℝ) => ∑ r ∈ Finset.range (d+1), c r * ∑ m : (Fin (12-r) → Fin L), (∏ i, wf ((m i : ℕ)+1) / Le) * (let s : ℕ := ∑ i, 2 ^ ((m i : ℕ)+1); if s < N then f (N-s) else 0)
      |W f - W g| ≤ 58 * E) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (500 : ℝ) < x13) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (1000 : ℝ) < x13) := by
  intro hcnt hnum hop hmain hgrh N hN heven
  obtain ⟨d, hd7, hd10, hΛ⟩ := hmain hgrh N hN heven
  refine ⟨d, hd7, hd10, ?_⟩
  let θ : ℕ → ℝ := fun n : ℕ => if Nat.Prime n then Real.log (n:ℝ) else 0
  let lam : ℕ → ℝ := fun n : ℕ => ArithmeticFunction.vonMangoldt n
  let w : ℕ → ℝ := fun n : ℕ => Real.sin (Real.pi * (n:ℝ) / (N:ℝ)) ^ 2
  let conv : (ℕ → ℝ) → ℕ → ℝ := fun (g : ℕ → ℝ) (M : ℕ) => ∑ n ∈ Finset.Ico 1 M, g n * g (M-n) * w n * w (M-n)
  let E : ℝ := 2 * Real.log (N:ℝ) * (Real.log 4 * Real.sqrt (N:ℝ) + 2 * (N:ℝ)^(1/3:ℝ) * Real.log (N:ℝ))
  let L : ℕ := Nat.log 2 (101*N/800)
  let Le : ℝ := ((L-2:ℕ):ℝ)
  let wf : ℕ → ℝ := fun m : ℕ => if m = 1 ∨ m = L then 1/3 else if m = 2 ∨ m+1=L then 2/3 else 1
  let c : ℕ → ℝ := fun r : ℕ => (Nat.choose d r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d
  let W : (ℕ → ℝ) → ℝ := fun (f : ℕ → ℝ) => ∑ r ∈ Finset.range (d+1), c r * ∑ m : (Fin (12-r) → Fin L), (∏ i, wf ((m i : ℕ)+1) / Le) * (let s : ℕ := ∑ i, 2 ^ ((m i : ℕ)+1); if s < N then f (N-s) else 0)
  have hn2 : 2 ≤ N := by norm_num at hN; omega
  have hconv : ∀ M : ℕ, M ≤ N → |conv lam M - conv θ M| ≤ E :=
    fun M hM => hcnt N M hn2 hM
  have hdiff : |W (conv lam) - W (conv θ)| ≤ 58 * E :=
    hop N d hN hd7 hd10 (conv lam) (conv θ) E hconv
  have herr : 58 * E ≤ (N:ℝ)/1000 := hnum N hN
  change (N:ℝ)/500 < W (conv lam) at hΛ
  change (N:ℝ)/1000 < W (conv θ)
  have hle := (le_abs_self (W (conv lam) - W (conv θ))).trans hdiff
  linarith only [hΛ, hle, herr]
