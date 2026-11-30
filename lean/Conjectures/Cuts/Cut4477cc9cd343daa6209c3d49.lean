import Mathlib

-- child 1 zh: 偶数起点时，局部唯一带权奇数目标计数与窗口长度 H 同阶。
-- child 1 en: For even starting points the locally unique band-weighted odd target count is of order H.
-- child 2 zh: 奇数起点时同一计数也与 H 同阶。
-- child 2 en: For odd starting points the same count is also of order H.

theorem Conjectures.Cuts.Cut4477cc9cd343daa6209c3d49
    (h0 : let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → (Even X) → H ≤ q * (((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card))
    (h2 : let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ q : ℕ, 0 < q ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → (Odd X) → H ≤ q * (((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card)) :
    (by
  classical
  exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card):ℝ)) := by
  classical
  intro R
  obtain ⟨q0, hq0, T0, hT0⟩ := h0
  obtain ⟨q2, hq2, T2, hT2⟩ := h2
  have hq0R : (0:ℝ) < (q0:ℝ) := by exact_mod_cast hq0
  have hq2R : (0:ℝ) < (q2:ℝ) := by exact_mod_cast hq2
  have hqsum : (0:ℝ) < (q0:ℝ) + (q2:ℝ) := by linarith
  refine ⟨1/((q0:ℝ)+(q2:ℝ)), div_pos one_pos hqsum, max T0 T2, ?_⟩
  intro X H hT hXH2 hHX
  have hT0' : T0 ≤ X := le_trans (le_max_left _ _) hT
  have hT2' : T2 ≤ X := le_trans (le_max_right _ _) hT
  have hH0 : (0:ℝ) ≤ (H:ℝ) := by positivity
  have hcoef0 : (1:ℝ)/((q0:ℝ)+(q2:ℝ)) ≤ 1/(q0:ℝ) := by
    apply one_div_le_one_div_of_le hq0R
    linarith
  have hcoef2 : (1:ℝ)/((q0:ℝ)+(q2:ℝ)) ≤ 1/(q2:ℝ) := by
    apply one_div_le_one_div_of_le hq2R
    linarith
  rcases Nat.even_or_odd X with ⟨k, hk⟩ | ⟨k, hk⟩
  · have b := hT0 X H hT0' hXH2 hHX ⟨k, hk⟩
    have hb : (H:ℝ) ≤ (q0:ℝ) * ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := by exact_mod_cast b
    have hcard : (H:ℝ)/(q0:ℝ) ≤ ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := by
      rw [div_le_iff₀ hq0R]
      nlinarith [hb]
    calc (1/((q0:ℝ)+(q2:ℝ))) * (H:ℝ) ≤ (1/(q0:ℝ)) * (H:ℝ) := mul_le_mul_of_nonneg_right hcoef0 hH0
      _ = (H:ℝ)/(q0:ℝ) := by ring
      _ ≤ ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := hcard
  · have b := hT2 X H hT2' hXH2 hHX ⟨k, hk⟩
    have hb : (H:ℝ) ≤ (q2:ℝ) * ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := by exact_mod_cast b
    have hcard : (H:ℝ)/(q2:ℝ) ≤ ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := by
      rw [div_le_iff₀ hq2R]
      nlinarith [hb]
    calc (1/((q0:ℝ)+(q2:ℝ))) * (H:ℝ) ≤ (1/(q2:ℝ)) * (H:ℝ) := mul_le_mul_of_nonneg_right hcoef2 hH0
      _ = (H:ℝ)/(q2:ℝ) := by ring
      _ ≤ ((((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card) : ℝ) := hcard
