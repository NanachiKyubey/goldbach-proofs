import Mathlib

theorem Conjectures.Cuts.Task2b114347ad7c25cd7ded7927 :
(
∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < ⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) ∧ Real.log (Real.log ↑(⌈x1⌉₊ - (1 : ℕ))) + 6836e-9 / Real.log ↑(⌈x1⌉₊ - (1 : ℕ)) ≤ Real.log (Real.log x1) + 6836e-9 / Real.log x1
) := by
  intro x2 hx hx15
  have hlo : (10 : ℕ) ^ (12 : ℕ) < ⌈x2⌉₊ := Nat.lt_ceil.mpr (by rw [Nat.cast_pow]; exact hx)
  have hhi : ⌈x2⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) := Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact hx15)
  refine ⟨hlo, hhi, ?_⟩
  have hpow : (1 : ℕ) ≤ (10 : ℕ) ^ (12 : ℕ) := by norm_num
  have hmlo : (10 : ℕ) ^ (12 : ℕ) ≤ ⌈x2⌉₊ - 1 := by omega
  have hm1 : ⌈x2⌉₊ - 1 + 1 = ⌈x2⌉₊ := by omega
  have hm1r : ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) + 1 = (⌈x2⌉₊ : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hm1
    simpa using h
  have hx0 : (0 : ℝ) < x2 := by
    have h : (0 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by positivity
    linarith
  have hmlt : ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) < x2 := by
    have hc := Nat.ceil_lt_add_one hx0.le
    linarith
  have hmlt10 : (↑((10 : ℕ) ^ (12 : ℕ)) : ℝ) ≤ ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hmlo
  have hten : Real.exp 1 < (↑((10 : ℕ) ^ (12 : ℕ)) : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by rw [Nat.cast_pow]; norm_num)
  have hexp : Real.exp 1 < ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) := lt_of_lt_of_le hten hmlt10
  have hlog1 : (1 : ℝ) < Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hu1 : Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) ≤ Real.log x2 :=
    Real.log_le_log (lt_trans (Real.exp_pos 1) hexp) hmlt.le
  have hu1pos : 0 < Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) := zero_lt_one.trans hlog1
  have hu2pos : 0 < Real.log x2 := lt_of_lt_of_le hu1pos hu1
  have hls : Real.log (Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2) ≤
      Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu1pos hu2pos)
  have hld : Real.log (Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ)) - Real.log (Real.log x2) =
      Real.log (Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2) :=
    (Real.log_div hu1pos.ne' hu2pos.ne').symm
  have hsub : 1 - Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2 ≤
      Real.log (Real.log x2) - Real.log (Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ)) := by
    linarith
  have hnonneg : 0 ≤ 1 - Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2 :=
    sub_nonneg.mpr ((div_le_one hu2pos).mpr hu1)
  have hcle : 6836e-9 / Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hu1pos).mpr (le_trans (by norm_num : (6836e-9 : ℝ) ≤ 1) hlog1.le)
  have hmul : 6836e-9 / Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) * (1 - Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2) ≤
      1 - Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2 :=
    mul_le_of_le_one_left hnonneg hcle
  have hid : 6836e-9 / Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) - 6836e-9 / Real.log x2 =
      6836e-9 / Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) * (1 - Real.log ((⌈x2⌉₊ - (1 : ℕ) : ℕ) : ℝ) / Real.log x2) := by
    field_simp [hu1pos.ne', hu2pos.ne'] <;> ring
  linarith
