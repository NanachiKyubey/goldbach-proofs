import Mathlib

-- child 1 zh: 窗口内归一化粗糙计数的中心化一阶矩最终为 o(窗口偶数个数)。
-- child 1 en: The centred first moment of the normalized rough count over the window is eventually o(the number of even integers in the window).
-- child 2 zh: 同一归一化计数在窗口上的二阶矩最终不超过 c^2 加任意小量乘以偶数个数。
-- child 2 en: The second moment of the same normalized count over the window is eventually at most c squared plus a small amount times the number of even integers.

theorem Conjectures.Cuts.Cut2798889b69afaecbeba81073
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 |∑ x17 ∈ x16, (((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17)) - x6)| ≤ x7 * (↑x16.card : ℝ))
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, (((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17))) ^ (2 : ℕ) ≤ (x6 ^ (2 : ℕ) + x7) * (↑x16.card : ℝ)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∀ (x7 : ℝ),   (0 : ℝ) < x7 →     ∃ (x9 : ℕ),       ∀ (x10 x11 : ℕ),         x9 ≤ x10 →           x11 % (2 : ℕ) = (0 : ℕ) →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x16 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x17 ∈ x16, ((↑(x4 x17 (x5 x17)) : ℝ) / x3 x17 (x5 x17) - x6) ^ (2 : ℕ) ≤ x7 * (↑x16.card : ℝ)) := by
  have key : ∀ (s : Finset ℕ) (g : ℕ → ℝ) (c ε δ : ℝ), 0 < c → 0 < ε → (1 + 2 * c) * δ ≤ ε →
      0 ≤ (s.card : ℝ) →
      |∑ n ∈ s, (g n - c)| ≤ δ * (s.card : ℝ) →
      (∑ n ∈ s, (g n) ^ (2 : ℕ)) ≤ (c ^ (2 : ℕ) + δ) * (s.card : ℝ) →
      ∑ n ∈ s, (g n - c) ^ (2 : ℕ) ≤ ε * (s.card : ℝ) := by
    intro s g c ε δ hc hε hεδ hN hA hB
    have hlow : c * (s.card : ℝ) - δ * (s.card : ℝ) ≤ ∑ n ∈ s, g n := by
      have h := (abs_le.mp hA).1
      have hid : ∑ n ∈ s, (g n - c) = (∑ n ∈ s, g n) - c * (s.card : ℝ) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      linarith only [h, hid]
    have hvar : ∑ n ∈ s, (g n - c) ^ (2 : ℕ)
        = (∑ n ∈ s, (g n) ^ (2 : ℕ)) - 2 * c * (∑ n ∈ s, g n) + c ^ (2 : ℕ) * (s.card : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun n => (g n) ^ (2 : ℕ) - 2 * c * g n + c ^ (2 : ℕ)) (fun n _ => by ring)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hvar]
    nlinarith only [hB, hlow, hN, hc, hεδ]
  dsimp only at h₁ h₂ ⊢
  set c : ℝ := (Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3) ^ (2 : ℕ) with hcdef
  intro ε hε
  have log2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have exppos : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have basepos : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3 := by
    apply div_pos (mul_pos exppos (by linarith)) (by norm_num)
  have hc : (0 : ℝ) < c := by
    rw [hcdef]
    exact pow_pos basepos 2
  set δ : ℝ := ε / (2 * (1 + 2 * c)) with hδ
  have hδpos : (0 : ℝ) < δ := by
    rw [hδ]
    exact div_pos hε (by linarith)
  have hεδ : (1 + 2 * c) * δ ≤ ε := by
    rw [hδ]
    have hstep : (1 + 2 * c) * (ε / (2 * (1 + 2 * c))) = ε / 2 := by
      field_simp
    rw [hstep]
    linarith only [hε]
  obtain ⟨X₁, HX₁⟩ := h₁ δ hδpos
  obtain ⟨X₂, HX₂⟩ := h₂ δ hδpos
  refine ⟨max X₁ X₂, ?_⟩
  intro x H hx hH hxH hHx
  have hA := HX₁ x H (le_of_max_le_left hx) hH hxH hHx
  have hB := HX₂ x H (le_of_max_le_right hx) hH hxH hHx
  set E : Finset ℕ := Finset.filter Even (Finset.Icc x (x + H)) with hE
  have hN : (0 : ℝ) ≤ (E.card : ℝ) := by positivity
  exact key E _ c ε δ hc hε hεδ hN hA hB
