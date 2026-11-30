import Mathlib

open scoped BigOperators

namespace Conjectures.Cuts.Task5a80f7a45f4ba773eda91883_aux

/-- The prime logarithmic weight is at most `log X` on the indices below `X`. -/
lemma weight_abs_le_log {w : ℕ → ℝ}
    (hw : ∀ k, w k = if Nat.Prime k then Real.log (k : ℝ) else 0)
    {n : ℕ} {X : ℝ} (hn : (n : ℝ) ≤ X) (hX1 : 1 ≤ X) :
    |w n| ≤ Real.log X := by
  rw [hw n]
  split_ifs with hp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
    exact Real.log_le_log hnpos hn
  · rw [abs_zero]
    exact Real.log_nonneg hX1

/-- Constant sums over `range (M + 1)`. -/
lemma sum_range_const (M : ℕ) (c : ℝ) :
    (∑ _n ∈ Finset.range (M + 1), c) = ((M : ℝ) + 1) * c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end Conjectures.Cuts.Task5a80f7a45f4ba773eda91883_aux

/-- Premise 1/2 of a cut of L-goldbach-cut-9e5e1ff47719a7629bd969c6. -/
theorem Conjectures.Cuts.Task5a80f7a45f4ba773eda91883 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => (256 : ℕ) * x5 x6 * x4 x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x6 x7) : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x7 x11 → ‖∑ x16 ∈ Finset.range (x11 + (1 : ℕ)), if ¬x16 ≤ x11.sqrt ∧ x16 ≤ ⌊(↑x11 : ℝ) ^ (3 / 4 : ℝ)⌋₊ then (↑(x1 x16) : ℂ) * x2 ((↑x16 : ℝ) * x13) else (0 : ℂ)‖ ≤ (1 / 4 : ℝ) * (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x8) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 hx8
  have hE : ∀ y : ℝ, ‖x2 y‖ = 1 := by
    intro y
    dsimp only [x2]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)
  have hw : ∀ k, x1 k = if Nat.Prime k then Real.log (k : ℝ) else 0 := fun _ => rfl
  have hEv1 : ∀ᶠ N : ℝ in Filter.atTop, Real.log N ≤ N ^ (x8 / 2) := by
    filter_upwards [(isLittleO_log_rpow_atTop (half_pos hx8)).def one_pos,
      Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have h' : |Real.log N| ≤ |N ^ (x8 / 2)| := by simpa using hN
    rw [abs_of_nonneg (Real.log_nonneg hN1), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h'
    exact h'
  have hEv2 : ∀ᶠ N : ℝ in Filter.atTop, (6 : ℝ) ≤ N ^ (x8 / 2) :=
    (tendsto_rpow_atTop (half_pos hx8)).eventually_ge_atTop 6
  obtain ⟨a1, ha1⟩ := Filter.eventually_atTop.mp hEv1
  obtain ⟨a2, ha2⟩ := Filter.eventually_atTop.mp hEv2
  refine ⟨max 1 ⌈max a1 a2⌉₊, ?_⟩
  intro N hN x13 _ _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNa : max a1 a2 ≤ (N : ℝ) := by
    have : ⌈max a1 a2⌉₊ ≤ N := le_trans (le_max_right _ _) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ (x8 / 2) := ha1 (N : ℝ) (le_trans (le_max_left _ _) hNa)
  have hB : (6 : ℝ) ≤ (N : ℝ) ^ (x8 / 2) := ha2 (N : ℝ) (le_trans (le_max_right _ _) hNa)
  set A : ℝ := (N : ℝ) ^ (3 / 4 : ℝ)
  set B : ℝ := (N : ℝ) ^ (x8 / 2)
  have hA1 : (1 : ℝ) ≤ A := Real.one_le_rpow hN1 (by norm_num)
  have hA0 : (0 : ℝ) ≤ A := le_trans zero_le_one hA1
  have hB0 : (0 : ℝ) ≤ B := by dsimp [B]; exact Real.rpow_nonneg hNpos.le _
  set M : ℕ := ⌊A⌋₊
  have hMle : (M : ℝ) ≤ A := Nat.floor_le hA0
  have hMN : M ≤ N := by
    have hA_le : A ≤ (N : ℝ) := by
      dsimp [A]
      calc (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (y := 3 / 4) (z := 1) hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have : (M : ℝ) ≤ (N : ℝ) := le_trans hMle hA_le
    exact_mod_cast this
  have hsub : Finset.range (M + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.add_le_add_right hMN 1)
  have hterm : ∀ n ∈ Finset.range (N + 1),
      ‖if ¬n ≤ N.sqrt ∧ n ≤ M then (↑(x1 n) : ℂ) * x2 ((↑n : ℝ) * x13) else (0 : ℂ)‖ ≤
        (3 / 4 : ℝ) * Real.log (N : ℝ) := by
    intro n _
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE, mul_one]
      have hnA : (n : ℝ) ≤ A := le_trans (by exact_mod_cast h.2) hMle
      have hlogA : Real.log A = (3 / 4 : ℝ) * Real.log (N : ℝ) := by
        dsimp [A]
        exact Real.log_rpow hNpos _
      have := Conjectures.Cuts.Task5a80f7a45f4ba773eda91883_aux.weight_abs_le_log hw hnA hA1
      linarith
    · have hcl : (0 : ℝ) ≤ (3 / 4 : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by norm_num) (Real.log_nonneg hN1)
      simpa using hcl
  have hM1 : (M : ℝ) + 1 ≤ 2 * A := by linarith
  have hrw : (N : ℝ) ^ ((3 / 4 : ℝ) + x8) = A * B * B := by
    rw [Real.rpow_add hNpos, show x8 = x8 / 2 + x8 / 2 by ring, Real.rpow_add hNpos]
    dsimp [A, B]
    ring
  have hkey : (3 / 2 : ℝ) * A * B ≤ (1 / 4 : ℝ) * (A * B * B) := by
    have h1 : (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) * B := by linarith
    calc (3 / 2 : ℝ) * A * B = (3 / 2 : ℝ) * (A * B) := by ring
      _ ≤ ((1 / 4 : ℝ) * B) * (A * B) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hA0 hB0)
      _ = (1 / 4 : ℝ) * (A * B * B) := by ring
  calc
    ‖∑ n ∈ Finset.range (N + 1), if ¬n ≤ N.sqrt ∧ n ≤ M then (↑(x1 n) : ℂ) * x2 ((↑n : ℝ) * x13) else (0 : ℂ)‖
        ≤ ∑ n ∈ Finset.range (N + 1), ‖if ¬n ≤ N.sqrt ∧ n ≤ M then (↑(x1 n) : ℂ) * x2 ((↑n : ℝ) * x13) else (0 : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ n ∈ Finset.range (M + 1), ‖if ¬n ≤ N.sqrt ∧ n ≤ M then (↑(x1 n) : ℂ) * x2 ((↑n : ℝ) * x13) else (0 : ℂ)‖ := by
          refine (Finset.sum_subset hsub ?_).symm
          intro n hn hnM
          have hnotM : ¬ (n ≤ M) := by
            intro h
            exact hnM (Finset.mem_range.mpr (by omega))
          simp [hnotM]
    _ ≤ ∑ _n ∈ Finset.range (M + 1), (3 / 4 : ℝ) * Real.log (N : ℝ) :=
          Finset.sum_le_sum (fun n hn => hterm n (hsub hn))
    _ = ((M : ℝ) + 1) * ((3 / 4 : ℝ) * Real.log (N : ℝ)) :=
          Conjectures.Cuts.Task5a80f7a45f4ba773eda91883_aux.sum_range_const M _
    _ ≤ (2 * A) * ((3 / 4 : ℝ) * Real.log (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right hM1 ?_
          exact mul_nonneg (by norm_num) (Real.log_nonneg hN1)
    _ ≤ (2 * A) * ((3 / 4 : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlogN (by norm_num)
    _ = (3 / 2 : ℝ) * A * B := by ring
    _ ≤ (1 / 4 : ℝ) * (A * B * B) := hkey
    _ = (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) + x8) := by rw [hrw]
