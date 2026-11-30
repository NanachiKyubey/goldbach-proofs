import Mathlib

-- child 1 zh: 偶数起点时，同时富集的二进制移位结论成立（模型常数任意取正）。
-- child 1 en: For even starting points the simultaneous binary-shift richness holds with an arbitrary positive model constant.
-- child 2 zh: 奇数起点时同一结论成立。
-- child 2 en: For odd starting points the same conclusion holds.

theorem Conjectures.Cuts.Cutb02487c6cb473782a69a5b5e
    (h0 : by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, (Even X) → let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4))
    (h2 : by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, (Odd X) → let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)) :
    (by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)) := by
  classical
  intro G
  obtain ⟨C0, hC0, T0, h0X⟩ := h0 1 one_pos
  obtain ⟨C2, hC2, T2, h2X⟩ := h2 1 one_pos
  have hCmax : (0:ℝ) < max C0 C2 := by
    rcases le_total C0 C2 with h | h
    · rw [max_eq_right h]; exact hC2
    · rw [max_eq_left h]; exact hC0
  refine ⟨1, max C0 C2, one_pos, hCmax, max T0 T2, ?_⟩
  intro X hX
  dsimp only
  have hX0 : T0 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : T2 ≤ X := le_trans (le_max_right _ _) hX
  have hXr : (0:ℝ) ≤ (X:ℝ)^((3:ℝ)/4) := Real.rpow_nonneg (by positivity) _
  rcases Nat.even_or_odd X with hev | hodd
  · have b := h0X X hX0 hev
    have hle : C0 ≤ max C0 C2 := le_max_left _ _
    nlinarith [b, mul_le_mul_of_nonneg_right hle hXr]
  · have b := h2X X hX2 hodd
    have hle : C2 ≤ max C0 C2 := le_max_right _ _
    nlinarith [b, mul_le_mul_of_nonneg_right hle hXr]
