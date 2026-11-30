import Mathlib

-- child 1 zh: 偶数起点时，分离指数带支撑的奇数目标计数与 X 同阶。
-- child 1 en: For even starting points the count of odd targets supported by both separated bands is of order X.
-- child 2 zh: 奇数起点时同一窗口的计数也与 X 同阶。
-- child 2 en: For odd starting points the count in the same window is also of order X.

theorem Conjectures.Cuts.Cut1421902f3dc81a6a313d6360
    (h1 : by
  classical
  exact let J := fun a b m : ℕ => ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card; ∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ X ≥ T, Even X → let L := Nat.log 2 X / 2; X ≤ q * (((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0<J 1 (L/2) m ∧ 0<J (L/2+1) L m)).card))
    (h3 : by
  classical
  exact let J := fun a b m : ℕ => ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card; ∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ X ≥ T, Odd X → let L := Nat.log 2 X / 2; X ≤ q * (((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0<J 1 (L/2) m ∧ 0<J (L/2+1) L m)).card)) :
    (by
  classical
  exact let J := fun a b m : ℕ => ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card; ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; c*(X:ℝ) ≤ (((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0<J 1 (L/2) m ∧ 0<J (L/2+1) L m)).card:ℝ)) := by
  classical
  obtain ⟨q1, hq1, T1, h1X⟩ := h1
  obtain ⟨q3, hq3, T3, h3X⟩ := h3
  have hq1R : (0:ℝ) < (q1:ℝ) := by exact_mod_cast hq1
  have hq3R : (0:ℝ) < (q3:ℝ) := by exact_mod_cast hq3
  have hqsum : (0:ℝ) < (q1:ℝ) + (q3:ℝ) := by linarith
  refine ⟨1/((q1:ℝ)+(q3:ℝ)), div_pos one_pos hqsum, max T1 T3, ?_⟩
  intro X hX
  have hX1 : T1 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : T3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : (0:ℝ) ≤ (X:ℝ) := by positivity
  have hcoef1 : (1:ℝ)/((q1:ℝ)+(q3:ℝ)) ≤ 1/(q1:ℝ) := by
    apply one_div_le_one_div_of_le hq1R
    linarith
  have hcoef3 : (1:ℝ)/((q1:ℝ)+(q3:ℝ)) ≤ 1/(q3:ℝ) := by
    apply one_div_le_one_div_of_le hq3R
    linarith
  rcases Nat.even_or_odd X with ⟨k, hk⟩ | ⟨k, hk⟩
  · have b := h1X X hX1 ⟨k, hk⟩
    have hb : (X:ℝ) ≤ (q1:ℝ) * ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := by exact_mod_cast b
    have hcard : (X:ℝ)/(q1:ℝ) ≤ ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := by
      rw [div_le_iff₀ hq1R]
      nlinarith [hb]
    calc (1/((q1:ℝ)+(q3:ℝ))) * (X:ℝ) ≤ (1/(q1:ℝ)) * (X:ℝ) := mul_le_mul_of_nonneg_right hcoef1 hX0
      _ = (X:ℝ)/(q1:ℝ) := by ring
      _ ≤ ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := hcard
  · have b := h3X X hX3 ⟨k, hk⟩
    have hb : (X:ℝ) ≤ (q3:ℝ) * ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := by exact_mod_cast b
    have hcard : (X:ℝ)/(q3:ℝ) ≤ ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := by
      rw [div_le_iff₀ hq3R]
      nlinarith [hb]
    calc (1/((q1:ℝ)+(q3:ℝ))) * (X:ℝ) ≤ (1/(q3:ℝ)) * (X:ℝ) := mul_le_mul_of_nonneg_right hcoef3 hX0
      _ = (X:ℝ)/(q3:ℝ) := by ring
      _ ≤ ((((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0 < ((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card ∧ 0 < ((Finset.Icc (((Nat.log 2 X / 2)/2) + 1) (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (m-2^e))).card)).card) : ℝ) := hcard
