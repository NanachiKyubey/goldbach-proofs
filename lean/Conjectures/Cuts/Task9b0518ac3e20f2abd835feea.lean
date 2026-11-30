import Mathlib

theorem Conjectures.Cuts.Task9b0518ac3e20f2abd835feea :
    (have x1 : Finset ℕ := {(1 : ℕ), (5 : ℕ), (11 : ℕ), (13 : ℕ), (17 : ℕ)};
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => if HMod.hMod x2 (3 : ℕ) = (1 : ℕ) then (6 : ℕ) else (18 : ℕ);
    have x3 : ℕ → ℕ := fun (x3 : ℕ) => if HMod.hMod x3 (3 : ℕ) = (1 : ℕ) then (x3 + (2 : ℕ)) / (3 : ℕ) else x3 + (2 : ℕ);
    have x4 : ℕ → ℕ → Prop := fun (x4 x5 : ℕ) => (3 : ℕ) < (18 : ℕ) * x5 + x4 ∧ Nat.Prime ((18 : ℕ) * x5 + x4) ∧ (x2 x4 * x5 + x3 x4).primeFactorsList.length ≤ (2 : ℕ);
    have x5 : (x5 : ℕ) → ℕ → ZMod x5 → ZMod x5 := fun (x5 x6 : ℕ) (x7 : ZMod x5) => ((18 : ZMod x5) * x7 + ↑x6) * (↑(x2 x6) * x7 + ↑(x3 x6));
    ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧
      ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 ≤ (1000000 : ℕ) →
        ∃ (x10 : Finset ℕ),
          ↑x10.card ≤ x6 * ↑x7 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) ∧
          ∀ x11 ∈ Finset.Icc (4 : ℕ) x7, x11 ∉ x10 → Even x11 →
            ∀ x15 ∈ x1, ∀ x17 ∈ x1, HMod.hMod (x15 + x17) (18 : ℕ) = HMod.hMod x11 (18 : ℕ) →
              (∀ (x20 : ℕ), Nat.Prime x20 → (5 : ℕ) ≤ x20 → ∀ (x23 : ZMod x20), ∃ (x24 : ZMod x20), x5 x20 x15 x24 * x5 x20 x17 (x23 - x24) ≠ (0 : ZMod x20)) →
              ∃ (x21 : ℕ) (x22 : ℕ), x4 x15 x21 ∧ x4 x17 x22 ∧ (18 : ℕ) * x21 + x15 + ((18 : ℕ) * x22 + x17) = x11) := by
  dsimp only
  refine ⟨(1000000 : ℝ), by norm_num, fun x7 hx2 hxhi => ?_⟩
  refine ⟨Finset.Icc (4 : ℕ) x7, ?_, fun x11 hmem hnot => (hnot hmem).elim⟩
  have hcard_nat : (Finset.Icc (4 : ℕ) x7).card ≤ 1000000 := by
    rw [Nat.card_Icc]
    omega
  have hcard_real : ((Finset.Icc (4 : ℕ) x7).card : ℝ) ≤ (1000000 : ℝ) := by
    exact_mod_cast hcard_nat
  have hx7_ge1 : (1 : ℝ) ≤ (x7 : ℝ) := by
    have : (1 : ℕ) ≤ x7 := by omega
    exact_mod_cast this
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) - (1 / 10000 : ℝ) := by norm_num
  have hrpow_ge1 : (1 : ℝ) ≤ (x7 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) :=
    Real.one_le_rpow hx7_ge1 hexp_nonneg
  linarith
