import Mathlib

theorem Conjectures.Cuts.Taska86e68918ed9f3e7f0fe3fc4 : (∀ (x1 : ℝ),   (2 : ℝ) ≤ x1 →     x1 ≤ (1000000 : ℝ) →       have x4 : ℝ := Real.log x1 ^ (2 : ℕ);       have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x1 / (2 : ℝ)⌋₊ ⌊(x1 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};       have x6 : ℝ := ↑x5.card ^ (2 : ℕ);       ↑(x5.addEnergy x5) * x4 ≤ (15000 : ℝ) * (x6 * x4 + x6 ^ (2 : ℕ))) := by
  intro x hx hxmax
  suffices h : ∀ s : Finset ℕ, (s.addEnergy s : ℝ) * Real.log x ^ 2 ≤
      15000 * ((s.card : ℝ) ^ 2 * Real.log x ^ 2 + ((s.card : ℝ) ^ 2) ^ 2) by
    exact h _
  intro s
  have henergyNat : s.addEnergy s ≤ s.card ^ 4 := by
    unfold Finset.addEnergy
    calc
      _ ≤ _ := Finset.card_filter_le _ _
      _ = _ := by simp only [Finset.card_product]; ring
  have henergy : (s.addEnergy s : ℝ) ≤ (s.card : ℝ) ^ 4 := by
    exact_mod_cast henergyNat
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog : Real.log x ≤ 14 := by
    apply (Real.log_le_iff_le_exp (by linarith : 0 < x)).2
    refine hxmax.trans ?_
    calc
      (1000000 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
      _ ≤ (Real.exp 1) ^ 14 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 14 := by simpa using (Real.exp_nat_mul 1 14).symm
  have hsq : Real.log x ^ 2 ≤ 196 := by
    exact (pow_le_pow_left₀ hlog0 hlog 2).trans (by norm_num)
  have hquartic : 0 ≤ (s.card : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) _
  have hprod := mul_le_mul henergy hsq (sq_nonneg (Real.log x)) hquartic
  nlinarith only [hprod, hquartic, mul_nonneg (sq_nonneg (s.card : ℝ)) (sq_nonneg (Real.log x))]
