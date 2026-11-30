import Mathlib

/-!
Cut of `L-goldbach-cut-35d05a47eb26f61a1d223d68` at the midpoint of the dyadic band.

child 1 zh: 二进带下半段 [k/4+1, (k/4+1+k/2)/2] 上存在正密度素数对质量下界。
child 1 en: The lower half of the dyadic band carries a positive-density prime-pair mass.

child 2 zh: 二进带上半段 [(k/4+1+k/2)/2+1, k/2] 上存在正密度素数对质量下界。
child 2 en: The upper half of the dyadic band carries a positive-density prime-pair mass.
-/

theorem Conjectures.Cuts.Cutb2226094d24edacda34f7b40
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ),   (0 : ℝ) < x3 ∧     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (6 : ℕ) ≤ x5 →             have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) ((x5 / (4 : ℕ) + (1 : ℕ) + x5 / (2 : ℕ)) / (2 : ℕ));             x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ),   (0 : ℝ) < x3 ∧     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (6 : ℕ) ≤ x5 →             have x8 : Finset ℕ := Finset.Icc (((x5 / (4 : ℕ) + (1 : ℕ) + x5 / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (x5 / (2 : ℕ));             x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9)) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3); ∃ (x3 : ℝ),   (0 : ℝ) < x3 ∧     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (6 : ℕ) ≤ x5 →             have x8 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ));             x3 * ↑x8.card * (2 : ℝ) ^ x5 ≤ ∑ x9 ∈ x8, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x9) := by
  classical
  dsimp only at h₁ h₂
  dsimp only
  obtain ⟨c1, hc1, K1, hK1⟩ := h₁
  obtain ⟨c2, hc2, K2, hK2⟩ := h₂
  refine ⟨min c1 c2, lt_min hc1 hc2, max K1 K2, ?_⟩
  intro k hk hk6
  norm_num at hk6
  have e1 := hK1 k (le_trans (le_max_left _ _) hk) hk6
  have e2 := hK2 k (le_trans (le_max_right _ _) hk) hk6
  have hu : (Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))) ∪ (Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))) = Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))) (Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_Icc] at hx hx2
    omega
  rw [← hu, Finset.card_union_of_disjoint hd, Finset.sum_union hd]
  push_cast
  have hb1 : min c1 c2 * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k ≤ c1 * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k := by
    calc min c1 c2 * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k
        = min c1 c2 * (↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k) := by ring
      _ ≤ c1 * (↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c1 * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k := by ring
  have hb2 : min c1 c2 * ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k ≤ c2 * ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k := by
    calc min c1 c2 * ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k
        = min c1 c2 * (↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k) := by ring
      _ ≤ c2 * (↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c2 * ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k := by ring
  have hexp : min c1 c2 * (↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card + ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card) * (2 : ℝ) ^ k
      = min c1 c2 * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) ((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ))).card * (2 : ℝ) ^ k + min c1 c2 * ↑(Finset.Icc (((k / (4 : ℕ) + (1 : ℕ) + k / (2 : ℕ)) / (2 : ℕ)) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k := by
    ring
  linarith [hexp, hb1, hb2, e1, e2]
