import Mathlib

theorem Conjectures.Cuts.Taskb092ce70995ac33acaa0864e : (∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∃ (x7 : ℕ), ∀ (x8 : ℕ), x7 ≤ x8 → x1 * ↑x8 ^ (-x2) ≤ x3) := by
  intro x1 x2 x3 h1 h2 h3
  have hpos : (0 : ℝ) < x3 / x1 := div_pos h3 h1
  have ht : Filter.Tendsto (fun t : ℝ => t ^ (-x2)) Filter.atTop (nhds 0) := tendsto_rpow_neg_atTop h2
  have hev : ∀ᶠ t : ℝ in Filter.atTop, t ^ (-x2) ≤ x3 / x1 :=
    ht.eventually (Iic_mem_nhds hpos)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Nat.ceil a + 1, fun X hX => ?_⟩
  have hx1 : a ≤ (X : ℝ) := by
    have hle : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
    have hcast : (Nat.ceil a + 1 : ℕ) ≤ X := hX
    have h2' : (Nat.ceil a : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ (Nat.ceil a)) hcast)
    linarith
  have hstep : (X : ℝ) ^ (-x2) ≤ x3 / x1 := ha (X : ℝ) hx1
  calc x1 * (X : ℝ) ^ (-x2) ≤ x1 * (x3 / x1) := by gcongr
    _ = x3 := by field_simp
