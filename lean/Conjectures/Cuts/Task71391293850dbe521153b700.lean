import Mathlib

open Finset Filter

theorem Conjectures.Cuts.Task71391293850dbe521153b700 : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x13 ^ (4 : ℕ) ≤ x6 ^ (3 : ℕ) → x1 (fun (x16 : ℕ) => ArithmeticFunction.vonMangoldt x16) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)) := by
  intro G M δ hδ
  have small := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show 0 < δ / 2 by linarith)).bound (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨T, hT⟩ := eventually_atTop.mp small
  refine ⟨T, ?_⟩
  intro N p hTN hN hp _ hscale X hX hcut
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let B := (1/2 : ℝ) * (N : ℝ) ^ (δ/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : Real.log (N : ℝ) ≤ B := by
    simpa only [B, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (Real.rpow_nonneg hn.le _)] using hT N hTN
  have weight (k : ℕ) (hk : k ≤ N) : ArithmeticFunction.vonMangoldt k ≤ B := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hB
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hk)).trans hlog)
  have square : X^2 ≤ 2*N*p^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (X^2)^2 = X^4 := by ring
      _ ≤ N^3 := hcut
      _ = N*N^2 := by ring
      _ ≤ (4*(p^2)^2)*N^2 := Nat.mul_le_mul_right _ hscale
      _ = _ := by ring
  let J := (X-1)/(p^2)
  have pairs : J*X ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos 2)
    calc
      J*X*p^2 = (J*p^2)*X := by ring
      _ ≤ X*X := Nat.mul_le_mul_right _ ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
      _ ≤ 2*N*p^2 := by simpa [sq] using square
  have inner (j : ℕ) :
      (∑ m ∈ range (X-p^2*j), ArithmeticFunction.vonMangoldt m *
        ArithmeticFunction.vonMangoldt (m+p^2*j)) ≤ (X:ℝ)*B^2 := by
    calc
      _ ≤ ∑ _m ∈ range (X-p^2*j), B^2 := by
        apply sum_le_sum
        intro m hm
        have hm' := mem_range.mp hm
        rw [sq B]
        exact mul_le_mul (weight m (by omega)) (weight (m+p^2*j) (by omega))
          ArithmeticFunction.vonMangoldt_nonneg hB
      _ = ((X-p^2*j : ℕ):ℝ)*B^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X (p^2*j)) (sq_nonneg _)
  have hG : G (fun k => ArithmeticFunction.vonMangoldt k) X (p^2) ≤ (2*(N:ℝ))*B^2 := by
    calc
      _ ≤ ∑ _j ∈ Icc 1 J, (X:ℝ)*B^2 := sum_le_sum fun j _ => inner j
      _ = ((J*X:ℕ):ℝ)*B^2 := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pairs) (sq_nonneg _)
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hM : 0 ≤ M X p := by dsimp [M]; positivity
  calc
    _ ≤ (2*(N:ℝ))*B^2 := (sub_le_self _ hM).trans hG
    _ = _ := by
      dsimp only [B]
      have he : (N : ℝ)^δ = (N : ℝ)^(δ/2) * (N : ℝ)^(δ/2) := by
        rw [← Real.rpow_add hn]
        congr 1
        ring
      rw [Real.rpow_add hn, Real.rpow_one, he]
      ring
