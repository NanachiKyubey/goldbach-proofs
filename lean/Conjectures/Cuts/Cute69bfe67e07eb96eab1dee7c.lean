import Mathlib

-- child 1 zh: 低密度高斯超平面舍入（Cogentic 引理 3.2(1)）：对任意满支撑乘积分布下均值至多 1/2 且秩至多 r0 的布尔矩阵，存在测度至少 (9/16)*exp(-240*sqrt(r0*p)) 的全零单色矩形。
-- child 1 en: Low-density Gaussian hyperplane rounding (Cogentic Lemma 3.2(1)): every Boolean matrix of rank at most r0 and product-measure mean p at most 1/2 has a 0-monochromatic rectangle of measure at least (9/16)*exp(-240*sqrt(r0*p)).
-- child 2 zh: 盒约束偏置（Cogentic 引理 3.3）：对 r>=10、秩至多 r+2 且在满支撑乘积分布下均值非负的符号矩阵，存在乘积分布使均值至少 4*r^(-beta) 且对数密度比之和小于 800*r^(1/2-beta)+4。
-- child 2 en: Box-constrained biasing (Cogentic Lemma 3.3): for r at least 10, every sign matrix of rank at most r+2 with nonnegative expectation under a full-support product law admits a product law with bias at least 4*r^(-beta) and log-density sum below 800*r^(1/2-beta)+4.
-- child 3 zh: 偏置 KL 稳定符号矩阵的不存在性（收紧参数至 epsilon=1e-5、B0=r^(11/500000)、偏置下界 3*r^(-11/1000000) 的 Cogentic 定理 3.1）：对充分大的 r，不存在满足变分最优稳定不等式与正偏置区间的秩至多 r+2 的符号矩阵与满支撑乘积分布。
-- child 3 en: Nonexistence of biased KL-stable sign matrices (Cogentic Theorem 3.1 tightened to epsilon=1e-5 with B0=r^(11/500000) and bias in [3*r^(-11/1000000), 1-2*r^(-11/500000)]): above a rank threshold R0, no sign matrix with a rank-(r+2) factorization satisfies the variational Bregman-KL stability inequality.

set_option maxHeartbeats 1600000 in
theorem Conjectures.Cuts.Cute69bfe67e07eb96eab1dee7c
    (h₁ :
      ∀ (m n r₀ : ℕ), 0 < m → 0 < n → 1 ≤ r₀ →
        ∀ (πX : Fin m → ℝ) (πY : Fin n → ℝ),
          (∀ i, 0 < πX i) → (∑ i, πX i = 1) →
          (∀ j, 0 < πY j) → (∑ j, πY j = 1) →
          ∀ (M : Matrix (Fin m) (Fin n) ℝ),
            (∀ i j, M i j = 0 ∨ M i j = 1) →
            M.rank ≤ r₀ →
            let p : ℝ := ∑ i, ∑ j, πX i * πY j * M i j
            p ≤ 1 / 2 →
            ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
              (∀ i ∈ A, ∀ j ∈ B, M i j = 0) ∧
              (9 / 16 : ℝ) * Real.exp (-240 * Real.sqrt ((r₀ : ℝ) * p)) ≤
                (∑ i ∈ A, πX i) * (∑ j ∈ B, πY j))
    (h₂ :
      ∀ (r : ℕ) (β : ℝ), 10 ≤ r → 0 < β →
        100 ≤ (r : ℝ) ^ β → 1 ≤ (r : ℝ) ^ ((1 / 2 : ℝ) - β) →
        ∀ (m n : ℕ), 0 < m → 0 < n →
          ∀ (πX : Fin m → ℝ) (πY : Fin n → ℝ),
            (∀ i, 0 < πX i) → (∑ i, πX i = 1) →
            (∀ j, 0 < πY j) → (∑ j, πY j = 1) →
            ∀ (G : Matrix (Fin m) (Fin n) ℝ),
              (∀ i j, G i j ^ 2 = 1) →
              G.rank ≤ r + 2 →
              0 ≤ ∑ i, ∑ j, πX i * πY j * G i j →
              ∃ (νX : Fin m → ℝ) (νY : Fin n → ℝ),
                (∀ i, 0 ≤ νX i) ∧ (∑ i, νX i = 1) ∧
                (∀ j, 0 ≤ νY j) ∧ (∑ j, νY j = 1) ∧
                4 * (r : ℝ) ^ (-β) ≤ ∑ i, ∑ j, νX i * νY j * G i j ∧
                ∀ i j, 0 < νX i → 0 < νY j →
                  Real.log (νX i / πX i) + Real.log (νY j / πY j) <
                    800 * (r : ℝ) ^ ((1 / 2 : ℝ) - β) + 4)
    (h₃ :
      ∃ R₀ : ℕ, ∀ (r m n : ℕ), R₀ ≤ r →
        ¬ ∃ (μX : Fin m → ℝ) (μY : Fin n → ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
            (U₀ : Matrix (Fin m) (Fin (r + 2)) ℝ) (V₀ : Matrix (Fin (r + 2)) (Fin n) ℝ),
          (∀ i, 0 < μX i) ∧ (∑ i, μX i = 1) ∧
          (∀ j, 0 < μY j) ∧ (∑ j, μY j = 1) ∧
          (∀ i j, S i j ^ 2 = 1) ∧ U₀ * V₀ = S ∧
          let μ₀ : ℝ := dotProduct μX (S.mulVec μY)
          3 * (r : ℝ) ^ (-(11 / 1000000 : ℝ)) ≤ μ₀ ∧
          μ₀ ≤ 1 - 2 * (r : ℝ) ^ (-(11 / 500000 : ℝ)) ∧
          ∀ (νX : Fin m → ℝ) (νY : Fin n → ℝ),
            (∀ i, 0 ≤ νX i) → (∑ i, νX i = 1) →
            (∀ j, 0 ≤ νY j) → (∑ j, νY j = 1) →
            ∀ (U : Matrix (Fin m) (Fin (r + 2)) ℝ) (V : Matrix (Fin (r + 2)) (Fin n) ℝ),
              U * V = S →
              let Eν : ℝ := dotProduct νX (S.mulVec νY)
              (dotProduct νX (U₀ * U₀.transpose - U * U.transpose).diag +
                dotProduct νY (V₀.transpose * V₀ - V.transpose * V).diag) / 2 +
              (r : ℝ) ^ (125003 / 250000 : ℝ) *
                ((3 + μ₀) / 2 * (Eν - dotProduct νX (S.mulVec μY) - dotProduct (S.vecMul μX) νY + μ₀) +
                  (Eν - μ₀) ^ 2 / 4) ≤
              (r : ℝ) ^ (11 / 500000 : ℝ) *
                (∑ i, νX i * Real.log (νX i / μX i) + ∑ j, νY j * Real.log (νY j / μY j))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 + (1 : ℕ) → (2 : ℝ) * ∑ x13 : Fin x3, ∑ x14 : Fin x4, x10 x13 x14 ≤ (↑x3 : ℝ) * (↑x4 : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  -- Elementary scalar & KL utilities
  have h_neg_mul_log : ∀ u : ℝ, 0 ≤ u → -(u * Real.log u) ≤ Real.exp (-1) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp only [zero_mul, neg_zero]
      exact (Real.exp_pos _).le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hpos)
      rw [Real.log_div (Real.exp_pos (-1)).ne' hpos.ne', Real.log_exp] at h1
      have h2 : -Real.log u ≤ Real.exp (-1) / u := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
      rw [mul_div_cancel₀ _ hpos.ne'] at h3
      linarith
  have h_kl_nonneg : ∀ {k : ℕ} (p q : Fin k → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, 0 < q i) → (∑ i, q i = 1) →
      0 ≤ ∑ i, p i * Real.log (p i / q i) := by
    intro k p q hp hp1 hq hq1
    have hterm : ∀ i : Fin k, p i - q i ≤ p i * Real.log (p i / q i) := by
      intro i
      rcases eq_or_lt_of_le (hp i) with h0 | hpos
      · rw [← h0]; simp; exact (hq i).le
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) hpos)
        have h2 : Real.log (q i / p i) = -Real.log (p i / q i) := by
          rw [← Real.log_inv, inv_div]
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at h3
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
    exact hsum
  have h_rank_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ), (A + B).rank ≤ A.rank + B.rank := by
    intro m n A B
    have hsub : LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rintro y ⟨x, rfl⟩
      have heq : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
        ext i; simp
      rw [heq]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    have hmono := Submodule.finrank_mono hsub
    change Module.finrank ℝ ↥(LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) + Module.finrank ℝ ↥(LinearMap.range B.mulVecLin)
    omega
  have h_rank_neg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), (-A).rank = A.rank := by
    intro m n A
    have hEq : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        ext i; simp [Matrix.mulVec_neg]
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        ext i; simp [Matrix.mulVec_neg]
    change Module.finrank ℝ ↥(LinearMap.range (-A).mulVecLin) = Module.finrank ℝ ↥(LinearMap.range A.mulVecLin)
    rw [hEq]
  have h_rank_sub : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ), (A - B).rank ≤ A.rank + B.rank := by
    intro m n A B
    rw [sub_eq_add_neg, ← h_rank_neg B]
    exact h_rank_add A (-B)
  have h_rank_smul_le : ∀ {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ), (c • A).rank ≤ A.rank := by
    intro m n c A
    by_cases hc : c = 0
    · rw [hc, zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]
  have h_rank_ones : ∀ (m n : ℕ), (Matrix.of (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ))).rank ≤ 1 := by
    intro m n
    have hEq : Matrix.of (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) =
        Matrix.vecMulVec (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [hEq]
    exact Matrix.rank_vecMulVec_le _ _
  -- Lemma 3.2(2): KL transfer from h₁
  have h_kl_transfer : ∀ {m n r₀ : ℕ}, 0 < m → 0 < n → 1 ≤ r₀ →
      ∀ (π0X : Fin m → ℝ) (π0Y : Fin n → ℝ),
        (∀ i, 0 < π0X i) → (∑ i, π0X i = 1) →
        (∀ j, 0 < π0Y j) → (∑ j, π0Y j = 1) →
        ∀ (πX : Fin m → ℝ) (πY : Fin n → ℝ),
          (∀ i, 0 ≤ πX i) → (∑ i, πX i = 1) →
          (∀ j, 0 ≤ πY j) → (∑ j, πY j = 1) →
          ∀ (D₀ : ℝ), 0 ≤ D₀ →
            (∑ i, πX i * Real.log (πX i / π0X i)) + (∑ j, πY j * Real.log (πY j / π0Y j)) ≤ D₀ →
            ∀ (M₀ : Matrix (Fin m) (Fin n) ℝ),
              (∀ i j, M₀ i j = 0 ∨ M₀ i j = 1) →
              M₀.rank ≤ r₀ →
              ∀ (p₀ : ℝ), 0 ≤ p₀ → p₀ ≤ 1 / 8 →
                (∑ i, ∑ j, πX i * πY j * M₀ i j) ≤ p₀ →
                ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
                  (∀ i ∈ A, ∀ j ∈ B, M₀ i j = 0) ∧
                  (9 / 64 : ℝ) * Real.exp (-2 * D₀ - 4 - 480 * Real.sqrt ((r₀ : ℝ) * p₀)) <
                    (∑ i ∈ A, π0X i) * (∑ j ∈ B, π0Y j) := by
    clear h₂ h₃ h_rank_add h_rank_neg h_rank_sub h_rank_smul_le h_rank_ones
    intro m n r₀ hm hn hr₀ π0X π0Y hπ0X hπ0X1 hπ0Y hπ0Y1 πX πY hπX hπX1 hπY hπY1 D₀ hD₀ hKL M₀ hM0bin hM0rk p₀ hp0_nn hp0_le hM0mean
    let DX : ℝ := ∑ i, πX i * Real.log (πX i / π0X i)
    let DY : ℝ := ∑ j, πY j * Real.log (πY j / π0Y j)
    have hDX_nn : 0 ≤ DX := h_kl_nonneg πX π0X hπX hπX1 hπ0X hπ0X1
    have hDY_nn : 0 ≤ DY := h_kl_nonneg πY π0Y hπY hπY1 hπ0Y hπ0Y1
    have h_markov_half : ∀ {k : ℕ} (p q : Fin k → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, 0 < q i) → (∑ i, q i = 1) →
        let D := ∑ i, p i * Real.log (p i / q i)
        let S := Finset.univ.filter (fun i => 0 < p i ∧ Real.log (p i / q i) ≤ 2 * D + 2)
        (1 / 2 : ℝ) < ∑ i ∈ S, p i := by
      intro k p q hp hp1 hq hq1 D S
      have hD_nn : 0 ≤ D := h_kl_nonneg p q hp hp1 hq hq1
      have hpos_part : ∑ i, p i * max 0 (Real.log (p i / q i)) ≤ D + Real.exp (-1) := by
        have hdiff : ∀ i : Fin k, p i * max 0 (Real.log (p i / q i)) - p i * Real.log (p i / q i) ≤
            q i * Real.exp (-1) := by
          intro i
          by_cases hlog : 0 ≤ Real.log (p i / q i)
          · rw [max_eq_right hlog, sub_self]
            exact mul_nonneg (hq i).le (Real.exp_pos _).le
          · push Not at hlog
            rw [max_eq_left hlog.le, mul_zero, zero_sub]
            have hu : 0 ≤ p i / q i := div_nonneg (hp i) (hq i).le
            have hnm := h_neg_mul_log (p i / q i) hu
            have hmul := mul_le_mul_of_nonneg_left hnm (hq i).le
            have heq : q i * -(p i / q i * Real.log (p i / q i)) = -(p i * Real.log (p i / q i)) := by
              field_simp [(hq i).ne']
            linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiff i)
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul] at hsum
        linarith
      have hcompl : (2 * D + 2) * (∑ i ∈ Finset.univ \ S, p i) ≤
          ∑ i, p i * max 0 (Real.log (p i / q i)) := by
        have h1 : (2 * D + 2) * (∑ i ∈ Finset.univ \ S, p i) =
            ∑ i ∈ Finset.univ \ S, p i * (2 * D + 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        have h2 : ∑ i ∈ Finset.univ \ S, p i * (2 * D + 2) ≤
            ∑ i ∈ Finset.univ \ S, p i * max 0 (Real.log (p i / q i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_sdiff, Finset.mem_filter] at hi
          rcases eq_or_lt_of_le (hp i) with h0 | hpos
          · rw [← h0]; simp
          · have hgt : 2 * D + 2 < Real.log (p i / q i) := by
              by_contra hle; push Not at hle
              exact hi.2 ⟨Finset.mem_univ i, hpos, hle⟩
            exact mul_le_mul_of_nonneg_left (le_trans hgt.le (le_max_right _ _)) hpos.le
        refine le_trans h2 ?_
        refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
        exact mul_nonneg (hp i) (le_max_left _ _)
      have hexp1 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      have hlt_half : ∑ i ∈ Finset.univ \ S, p i < 1 / 2 := by
        have hle : (2 * D + 2) * (∑ i ∈ Finset.univ \ S, p i) ≤ D + Real.exp (-1) :=
          le_trans hcompl hpos_part
        have hpos2 : 0 < 2 * D + 2 := by linarith
        nlinarith
      have hsplit : ∑ i ∈ Finset.univ \ S, p i + ∑ i ∈ S, p i = 1 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S), hp1]
      linarith
    let X₀ : Finset (Fin m) := Finset.univ.filter (fun i => 0 < πX i ∧ Real.log (πX i / π0X i) ≤ 2 * DX + 2)
    let Y₀ : Finset (Fin n) := Finset.univ.filter (fun j => 0 < πY j ∧ Real.log (πY j / π0Y j) ≤ 2 * DY + 2)
    have hX₀_mass : (1 / 2 : ℝ) < ∑ i ∈ X₀, πX i := h_markov_half πX π0X hπX hπX1 hπ0X hπ0X1
    have hY₀_mass : (1 / 2 : ℝ) < ∑ j ∈ Y₀, πY j := h_markov_half πY π0Y hπY hπY1 hπ0Y hπ0Y1
    have hX₀_ne : X₀.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hX₀_mass; linarith
    have hY₀_ne : Y₀.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hY₀_mass; linarith
    let m' : ℕ := X₀.card
    let n' : ℕ := Y₀.card
    have hm' : 0 < m' := Finset.card_pos.mpr hX₀_ne
    have hn' : 0 < n' := Finset.card_pos.mpr hY₀_ne
    let eX : Fin m' ≃ {i // i ∈ X₀} := X₀.equivFin.symm
    let eY : Fin n' ≃ {j // j ∈ Y₀} := Y₀.equivFin.symm
    let SX : ℝ := ∑ i ∈ X₀, πX i
    let SY : ℝ := ∑ j ∈ Y₀, πY j
    have hSX_pos : 0 < SX := by linarith
    have hSY_pos : 0 < SY := by linarith
    let πhatX : Fin m' → ℝ := fun a => πX (eX a).1 / SX
    let πhatY : Fin n' → ℝ := fun b => πY (eY b).1 / SY
    have hπhatX_pos : ∀ a, 0 < πhatX a := fun a =>
      div_pos ((Finset.mem_filter.mp (eX a).2).2.1) hSX_pos
    have hπhatY_pos : ∀ b, 0 < πhatY b := fun b =>
      div_pos ((Finset.mem_filter.mp (eY b).2).2.1) hSY_pos
    have hπhatX_sum : ∑ a : Fin m', πhatX a = 1 := by
      have h1 : ∑ a : Fin m', πX (eX a).1 = SX := by
        rw [Equiv.sum_comp eX (fun x : {i // i ∈ X₀} => πX x.1)]
        exact Finset.sum_coe_sort X₀ πX
      simp only [πhatX, ← Finset.sum_div, h1, div_self hSX_pos.ne']
    have hπhatY_sum : ∑ b : Fin n', πhatY b = 1 := by
      have h1 : ∑ b : Fin n', πY (eY b).1 = SY := by
        rw [Equiv.sum_comp eY (fun y : {j // j ∈ Y₀} => πY y.1)]
        exact Finset.sum_coe_sort Y₀ πY
      simp only [πhatY, ← Finset.sum_div, h1, div_self hSY_pos.ne']
    let M' : Matrix (Fin m') (Fin n') ℝ := M₀.submatrix (fun a => (eX a).1) (fun b => (eY b).1)
    have hM'bin : ∀ a b, M' a b = 0 ∨ M' a b = 1 := fun a b => hM0bin (eX a).1 (eY b).1
    have hM'rk : M'.rank ≤ r₀ := le_trans (Matrix.rank_submatrix_le M₀ _ _) hM0rk
    have hM0_nn : ∀ i j, 0 ≤ M₀ i j := fun i j => by rcases hM0bin i j with h | h <;> linarith
    have hp'_le_4p0 : (∑ a : Fin m', ∑ b : Fin n', πhatX a * πhatY b * M' a b) ≤ 4 * p₀ := by
      have hsum_eq : (∑ a : Fin m', ∑ b : Fin n', πhatX a * πhatY b * M' a b) =
          (∑ i ∈ X₀, ∑ j ∈ Y₀, πX i * πY j * M₀ i j) / (SX * SY) := by
        have hinner : ∀ a : Fin m', ∑ b : Fin n', πhatX a * πhatY b * M' a b =
            (∑ j ∈ Y₀, πX (eX a).1 * πY j * M₀ (eX a).1 j) / (SX * SY) := by
          intro a
          have h2 : ∑ b : Fin n', πX (eX a).1 * πY (eY b).1 * M₀ (eX a).1 (eY b).1 =
              ∑ j ∈ Y₀, πX (eX a).1 * πY j * M₀ (eX a).1 j := by
            rw [Equiv.sum_comp eY (fun y : {j // j ∈ Y₀} => πX (eX a).1 * πY y.1 * M₀ (eX a).1 y.1)]
            exact Finset.sum_coe_sort Y₀ (fun j => πX (eX a).1 * πY j * M₀ (eX a).1 j)
          rw [← h2, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [πhatX, πhatY, M', Matrix.submatrix_apply]; ring
        simp_rw [hinner, ← Finset.sum_div]
        congr 1
        rw [Equiv.sum_comp eX (fun x : {i // i ∈ X₀} => ∑ j ∈ Y₀, πX x.1 * πY j * M₀ x.1 j)]
        exact Finset.sum_coe_sort X₀ (fun i => ∑ j ∈ Y₀, πX i * πY j * M₀ i j)
      rw [hsum_eq, div_le_iff₀ (mul_pos hSX_pos hSY_pos)]
      have hsub_sum : ∑ i ∈ X₀, ∑ j ∈ Y₀, πX i * πY j * M₀ i j ≤
          ∑ i, ∑ j, πX i * πY j * M₀ i j := by
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
        · exact Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (mul_nonneg (hπX i) (hπY j)) (hM0_nn i j)
        · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hπX i) (hπY j)) (hM0_nn i j)
      have hSXSY : (1 / 4 : ℝ) < SX * SY := by nlinarith
      nlinarith
    have hp'_le_half : (∑ a : Fin m', ∑ b : Fin n', πhatX a * πhatY b * M' a b) ≤ 1 / 2 := by
      linarith
    obtain ⟨A', B', hA'B'0, hA'B'mass⟩ := h₁ m' n' r₀ hm' hn' hr₀ πhatX πhatY hπhatX_pos hπhatX_sum hπhatY_pos hπhatY_sum M' hM'bin hM'rk hp'_le_half
    let fX : Fin m' ↪ Fin m := ⟨fun a => (eX a).1, fun a₁ a₂ h => eX.injective (Subtype.ext h)⟩
    let fY : Fin n' ↪ Fin n := ⟨fun b => (eY b).1, fun b₁ b₂ h => eY.injective (Subtype.ext h)⟩
    refine ⟨A'.map fX, B'.map fY, ?_, ?_⟩
    · intro i hi j hj
      rw [Finset.mem_map] at hi hj
      rcases hi with ⟨a, ha, rfl⟩
      rcases hj with ⟨b, hb, rfl⟩
      exact hA'B'0 a ha b hb
    · have hA_bound : ∑ a ∈ A', πX (eX a).1 ≤ Real.exp (2 * DX + 2) * ∑ i ∈ A'.map fX, π0X i := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hmem := Finset.mem_filter.mp (eX a).2
        have hle := Real.exp_le_exp.mpr hmem.2.2
        rw [Real.exp_log (div_pos hmem.2.1 (hπ0X (eX a).1))] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (hπ0X (eX a).1).le
        rw [div_mul_cancel₀ _ (hπ0X (eX a).1).ne'] at hmul
        exact hmul
      have hB_bound : ∑ b ∈ B', πY (eY b).1 ≤ Real.exp (2 * DY + 2) * ∑ j ∈ B'.map fY, π0Y j := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hmem := Finset.mem_filter.mp (eY b).2
        have hle := Real.exp_le_exp.mpr hmem.2.2
        rw [Real.exp_log (div_pos hmem.2.1 (hπ0Y (eY b).1))] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (hπ0Y (eY b).1).le
        rw [div_mul_cancel₀ _ (hπ0Y (eY b).1).ne'] at hmul
        exact hmul
      have hprod_hat : (∑ a ∈ A', πX (eX a).1) * (∑ b ∈ B', πY (eY b).1) =
          (SX * SY) * ((∑ a ∈ A', πhatX a) * (∑ b ∈ B', πhatY b)) := by
        simp only [πhatX, πhatY, ← Finset.sum_div]
        field_simp [hSX_pos.ne', hSY_pos.ne']
      have hsqrt_le : 240 * Real.sqrt ((r₀ : ℝ) * ∑ a, ∑ b, πhatX a * πhatY b * M' a b) ≤
          480 * Real.sqrt ((r₀ : ℝ) * p₀) := by
        have h1 : (r₀ : ℝ) * ∑ a, ∑ b, πhatX a * πhatY b * M' a b ≤ 4 * ((r₀ : ℝ) * p₀) := by
          have hr0_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h2
        linarith
      have hhat_pos : (9 / 16 : ℝ) * Real.exp (-480 * Real.sqrt ((r₀ : ℝ) * p₀)) ≤
          (∑ a ∈ A', πhatX a) * (∑ b ∈ B', πhatY b) := by
        refine le_trans ?_ hA'B'mass
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hSXSY : (1 / 4 : ℝ) < SX * SY := by nlinarith
      have hhat_gt0 : 0 < (∑ a ∈ A', πhatX a) * (∑ b ∈ B', πhatY b) :=
        lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hhat_pos
      have hstep1 : (9 / 64 : ℝ) * Real.exp (-480 * Real.sqrt ((r₀ : ℝ) * p₀)) <
          (∑ a ∈ A', πX (eX a).1) * (∑ b ∈ B', πY (eY b).1) := by
        rw [hprod_hat]
        have h1 : (1 / 4 : ℝ) * ((∑ a ∈ A', πhatX a) * (∑ b ∈ B', πhatY b)) <
            (SX * SY) * ((∑ a ∈ A', πhatX a) * (∑ b ∈ B', πhatY b)) :=
          mul_lt_mul_of_pos_right hSXSY hhat_gt0
        linarith
      have hstep2 : (∑ a ∈ A', πX (eX a).1) * (∑ b ∈ B', πY (eY b).1) ≤
          Real.exp (2 * D₀ + 4) * ((∑ i ∈ A'.map fX, π0X i) * (∑ j ∈ B'.map fY, π0Y j)) := by
        have hnn1 : 0 ≤ ∑ a ∈ A', πX (eX a).1 := Finset.sum_nonneg fun a _ => hπX _
        have hnn2 : 0 ≤ ∑ j ∈ B'.map fY, π0Y j := Finset.sum_nonneg fun j _ => (hπ0Y j).le
        have hnn3 : 0 ≤ ∑ i ∈ A'.map fX, π0X i := Finset.sum_nonneg fun i _ => (hπ0X i).le
        have hm1 := mul_le_mul hA_bound hB_bound (Finset.sum_nonneg fun b _ => hπY _)
          (mul_nonneg (Real.exp_pos _).le hnn3)
        have hexp_le : Real.exp (2 * DX + 2) * Real.exp (2 * DY + 2) ≤ Real.exp (2 * D₀ + 4) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        calc (∑ a ∈ A', πX (eX a).1) * (∑ b ∈ B', πY (eY b).1)
            ≤ (Real.exp (2 * DX + 2) * ∑ i ∈ A'.map fX, π0X i) *
              (Real.exp (2 * DY + 2) * ∑ j ∈ B'.map fY, π0Y j) := hm1
          _ = (Real.exp (2 * DX + 2) * Real.exp (2 * DY + 2)) *
              ((∑ i ∈ A'.map fX, π0X i) * (∑ j ∈ B'.map fY, π0Y j)) := by ring
          _ ≤ Real.exp (2 * D₀ + 4) * ((∑ i ∈ A'.map fX, π0X i) * (∑ j ∈ B'.map fY, π0Y j)) :=
              mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hnn3 hnn2)
      have hstep3 := lt_of_lt_of_le hstep1 hstep2
      have hmul := mul_lt_mul_of_pos_left hstep3 (Real.exp_pos (-(2 * D₀ + 4)))
      have heqL : Real.exp (-(2 * D₀ + 4)) * ((9 / 64 : ℝ) * Real.exp (-480 * Real.sqrt ((r₀ : ℝ) * p₀))) =
          (9 / 64 : ℝ) * Real.exp (-2 * D₀ - 4 - 480 * Real.sqrt ((r₀ : ℝ) * p₀)) := by
        rw [show Real.exp (-(2 * D₀ + 4)) * ((9 / 64 : ℝ) * Real.exp (-480 * Real.sqrt ((r₀ : ℝ) * p₀))) =
          (9 / 64 : ℝ) * (Real.exp (-(2 * D₀ + 4)) * Real.exp (-480 * Real.sqrt ((r₀ : ℝ) * p₀))) by ring]
        rw [← Real.exp_add]
        congr 2; ring
      have heqR : Real.exp (-(2 * D₀ + 4)) *
          (Real.exp (2 * D₀ + 4) * ((∑ i ∈ A'.map fX, π0X i) * (∑ j ∈ B'.map fY, π0Y j))) =
          (∑ i ∈ A'.map fX, π0X i) * (∑ j ∈ B'.map fY, π0Y j) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
  -- Dual nuclear norm & SVD attainment helper for full-support distributions
  have h_svd_dual : ∀ {m n d : ℕ} (μX : Fin m → ℝ) (μY : Fin n → ℝ) (S : Matrix (Fin m) (Fin n) ℝ),
      (∀ i, 0 < μX i) → (∑ i, μX i = 1) →
      (∀ j, 0 < μY j) → (∑ j, μY j = 1) →
      (∀ i j, S i j ^ 2 = 1) → S.rank ≤ d →
      let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => Real.sqrt (μX i) * Real.sqrt (μY j) * S i j
      let opLe1 : Matrix (Fin m) (Fin n) ℝ → Prop := fun W =>
        ∀ (u : Fin m → ℝ) (v : Fin n → ℝ), (∑ i, ∑ j, u i * W i j * v j) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ j, v j ^ 2)
      let Fval : ℝ := sSup { t : ℝ | ∃ W, opLe1 W ∧ t = ∑ i, ∑ j, W i j * M i j }
      ∃ (U₀ : Matrix (Fin m) (Fin d) ℝ) (V₀ : Matrix (Fin d) (Fin n) ℝ),
        U₀ * V₀ = S ∧
        (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 = Fval ∧
        Fval ≤ Real.sqrt (d : ℝ) := by
    clear h₁ h₂ h₃ h_neg_mul_log h_kl_nonneg h_rank_add h_rank_neg h_rank_sub h_rank_smul_le h_rank_ones h_kl_transfer
    intro m n d μX μY S hμX hμX1 hμY hμY1 hS2 hSrk M opLe1 Fval
    let G : Matrix (Fin n) (Fin n) ℝ := M.conjTranspose * M
    have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
    let eig : Fin n → ℝ := hG.eigenvalues
    have heig_nn : ∀ t, 0 ≤ eig t := fun t => (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg t
    let v : Fin n → EuclideanSpace ℝ (Fin n) := hG.eigenvectorBasis
    have hMv : ∀ t, G.mulVec (v t) = eig t • (v t) := fun t => by
      simpa [G, eig, v] using hG.mulVec_eigenvectorBasis t
    let P : Finset (Fin n) := Finset.univ.filter (fun t => eig t ≠ 0)
    have hPcard : P.card ≤ d := by
      have h1 : G.rank = Fintype.card {t : Fin n // eig t ≠ 0} := hG.rank_eq_card_non_zero_eigs
      have h2 : P.card = Fintype.card {t : Fin n // eig t ≠ 0} := by
        simpa [P] using (Fintype.card_subtype (fun t : Fin n => eig t ≠ 0)).symm
      have h3 : G.rank = M.rank := Matrix.rank_conjTranspose_mul_self M
      have hM_eq : M = Matrix.diagonal (fun i => Real.sqrt (μX i)) * S * Matrix.diagonal (fun j => Real.sqrt (μY j)) := by
        ext i j; simp [M, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
      have h4 : M.rank ≤ S.rank := by
        rw [hM_eq]
        exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      omega
    let σ : Fin n → ℝ := fun t => Real.sqrt (eig t)
    have hσ_nn : ∀ t, 0 ≤ σ t := fun t => Real.sqrt_nonneg _
    have hσ_sq : ∀ t, σ t ^ 2 = eig t := fun t => Real.sq_sqrt (heig_nn t)
    let p : Fin n → Fin m → ℝ := fun t => if eig t = 0 then 0 else (σ t)⁻¹ • M.mulVec (v t)
    have hv_ortho : ∀ t₁ t₂ : Fin n, dotProduct (fun j => (v t₁) j) (fun j => (v t₂) j) = if t₁ = t₂ then 1 else 0 := by
      intro t₁ t₂
      have h1 := hG.eigenvectorBasis.orthonormal.1
      have h2 := hG.eigenvectorBasis.orthonormal.2
      by_cases hEq : t₁ = t₂
      · subst hEq
        simp only [ite_true]
        have hn := h1 t₁
        have hinner : @inner ℝ _ _ (v t₁) (v t₁) = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa [dotProduct_comm] using hinner
      · simp only [hEq, ite_false]
        have hinner : @inner ℝ _ _ (v t₁) (v t₂) = 0 := h2 hEq
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa [dotProduct_comm] using hinner
    have hp_dot : ∀ t₁ t₂ : Fin n, t₁ ∈ P → t₂ ∈ P → dotProduct (p t₁) (p t₂) = if t₁ = t₂ then 1 else 0 := by
      intro t₁ t₂ ht₁ ht₂
      have hne1 : eig t₁ ≠ 0 := (Finset.mem_filter.mp ht₁).2
      have hne2 : eig t₂ ≠ 0 := (Finset.mem_filter.mp ht₂).2
      have hσ1 : 0 < σ t₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne (heig_nn t₁) (Ne.symm hne1))
      have hσ2 : 0 < σ t₂ := Real.sqrt_pos.mpr (lt_of_le_of_ne (heig_nn t₂) (Ne.symm hne2))
      have hGdot : dotProduct (M.mulVec (v t₁)) (M.mulVec (v t₂)) = eig t₂ * dotProduct (fun j => (v t₁) j) (fun j => (v t₂) j) := by
        have htr : dotProduct (M.mulVec (v t₁)) (M.mulVec (v t₂)) = dotProduct (fun j => (v t₁) j) (G.mulVec (v t₂)) := by
          simp only [G, Matrix.conjTranspose_eq_transpose_of_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
          calc ∑ i, (∑ j, M i j * v t₁ j) * (∑ k, M i k * v t₂ k)
              = ∑ j, ∑ k, ∑ i, v t₁ j * (M i j * M i k * v t₂ k) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ j, v t₁ j * ∑ k, (∑ i, M i j * M i k) * v t₂ k := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
        rw [htr, hMv t₂]
        simp [dotProduct, Finset.mul_sum, mul_left_comm]
      simp only [p, hne1, hne2, ite_false, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hpull : ∑ i, (σ t₁)⁻¹ * M.mulVec (v t₁) i * ((σ t₂)⁻¹ * M.mulVec (v t₂) i) =
          (σ t₁)⁻¹ * (σ t₂)⁻¹ * dotProduct (M.mulVec (v t₁)) (M.mulVec (v t₂)) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, hGdot, hv_ortho t₁ t₂]
      by_cases hEq : t₁ = t₂
      · subst hEq; simp only [ite_true, mul_one]
        rw [← hσ_sq t₁]; field_simp [hσ1.ne']
      · simp [hEq]
    have hM_mulVec_v : ∀ t : Fin n, M.mulVec (v t) = σ t • p t := by
      intro t
      by_cases h0 : eig t = 0
      · have hσ0 : σ t = 0 := by simp [σ, h0]
        rw [hσ0, zero_smul]
        have hdot0 : ∑ i, (M.mulVec (v t) i) ^ 2 = 0 := by
          have htr : ∑ i, (M.mulVec (v t) i) ^ 2 = dotProduct (fun j => (v t) j) (G.mulVec (v t)) := by
            simp only [G, Matrix.conjTranspose_eq_transpose_of_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
            calc ∑ i, (∑ j, M i j * v t j) * (∑ k, M i k * v t k)
                = ∑ j, ∑ k, ∑ i, v t j * (M i j * M i k * v t k) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ j, v t j * ∑ k, (∑ i, M i j * M i k) * v t k := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
          rw [htr, hMv t, h0, zero_smul]; simp [dotProduct]
        ext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (M.mulVec (v t) a))).mp hdot0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi0
      · have hσpos : σ t ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (heig_nn t) (Ne.symm h0))).ne'
        simp only [p, h0, ite_false, smul_smul, mul_inv_cancel₀ hσpos, one_smul]
    have hM_svd : ∀ i j, M i j = ∑ t ∈ P, σ t * p t i * v t j := by
      intro i j
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have hrepr : ∑ t : Fin n, (v t j) • (v t) = ej := by
        have h1 := hG.eigenvectorBasis.sum_repr' ej
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        simp [ej, v, EuclideanSpace.inner_single_right]
      have hcoord : ∀ k : Fin n, (∑ t : Fin n, v t j * v t k) = if k = j then 1 else 0 := by
        intro k
        have hk := congrArg (fun (x : EuclideanSpace ℝ (Fin n)) => x.ofLp k) hrepr
        simp [ej, EuclideanSpace.single, PiLp.single_apply] at hk
        simpa using hk
      have h1 : M i j = ∑ t : Fin n, v t j * M.mulVec (v t) i := by
        calc M i j = ∑ k : Fin n, M i k * (if k = j then 1 else 0) := by simp
          _ = ∑ k : Fin n, M i k * ∑ t : Fin n, v t j * v t k := by
              refine Finset.sum_congr rfl fun k _ => by rw [hcoord k]
          _ = ∑ t : Fin n, v t j * ∑ k : Fin n, M i k * v t k := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ t : Fin n, v t j * M.mulVec (v t) i := rfl
      rw [h1]
      have h2 : ∑ t : Fin n, v t j * M.mulVec (v t) i = ∑ t : Fin n, σ t * p t i * v t j := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hM_mulVec_v t]; simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [h2]
      symm
      refine Finset.sum_subset (Finset.subset_univ P) fun t _ ht => ?_
      have h0 : eig t = 0 := by
        by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
      simp [σ, h0]
    -- Show Fval = ∑ t ∈ P, σ t
    have hF_bdd : BddAbove { t : ℝ | ∃ W, opLe1 W ∧ t = ∑ i, ∑ j, W i j * M i j } := by
      refine ⟨Real.sqrt (m : ℝ) * Real.sqrt (∑ i, ∑ j, M i j ^ 2), ?_⟩
      rintro t ⟨W, hW, rfl⟩
      have hWfrob : ∑ i, ∑ j, W i j ^ 2 ≤ (m : ℝ) := by
        have hrow : ∀ i₀ : Fin m, ∑ j, W i₀ j ^ 2 ≤ 1 := by
          intro i₀
          let e0 : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
          have h := hW e0 (fun j => W i₀ j)
          have hL : ∑ i, ∑ j, e0 i * W i j * W i₀ j = ∑ j, W i₀ j ^ 2 := by
            have : ∀ i, ∑ j, e0 i * W i j * W i₀ j =
                if i = i₀ then ∑ j, W i₀ j ^ 2 else 0 := by
              intro i
              by_cases hi : i = i₀
              · subst hi; simp [e0, Pi.single_eq_same, sq]
              · simp [e0, hi]
            simp [this]
          have hR : ∑ i, e0 i ^ 2 = 1 := by
            have : ∀ i, e0 i ^ 2 = if i = i₀ then 1 else 0 := by
              intro i
              by_cases hi : i = i₀
              · subst hi; simp [e0, Pi.single_eq_same]
              · simp [e0, hi]
            simp [this]
          rw [hL, hR, one_mul] at h
          nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (W i₀ j))]
        calc ∑ i, ∑ j, W i j ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
          _ = (m : ℝ) := by simp
      have hcs : (∑ i, ∑ j, W i j * M i j) ^ 2 ≤ (∑ i, ∑ j, W i j ^ 2) * (∑ i, ∑ j, M i j ^ 2) := by
        simpa [Fintype.sum_prod_type] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
            (fun x => W x.1 x.2) (fun x => M x.1 x.2))
      have hMnn : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hsq : (∑ i, ∑ j, W i j * M i j) ^ 2 ≤ (Real.sqrt (m : ℝ) * Real.sqrt (∑ i, ∑ j, M i j ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hMnn]
        exact le_trans hcs (mul_le_mul_of_nonneg_right hWfrob hMnn)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (Real.sqrt_nonneg (∑ i, ∑ j, M i j ^ 2))]
    -- Construct dual witness W* = ∑_{t ∈ P} p t * (v t)ᵀ
    let W₀ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ∑ t ∈ P, p t i * v t j
    have hW₀_op : opLe1 W₀ := by
      intro u w
      have hsum : ∑ i, ∑ j, u i * W₀ i j * w j =
          ∑ t ∈ P, dotProduct u (p t) * dotProduct (fun j => v t j) w := by
        simp only [W₀, Matrix.of_apply, dotProduct]
        calc ∑ i, ∑ j, u i * (∑ t ∈ P, p t i * v t j) * w j
            = ∑ t ∈ P, ∑ i, ∑ j, (u i * p t i) * (v t j * w j) := by
              have hinner : ∀ i, ∑ j, u i * (∑ t ∈ P, p t i * v t j) * w j =
                  ∑ t ∈ P, ∑ j, (u i * p t i) * (v t j * w j) := fun i => by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
              simp_rw [hinner]
              rw [Finset.sum_comm]
          _ = ∑ t ∈ P, (∑ i, u i * p t i) * (∑ j, v t j * w j) := by
              refine Finset.sum_congr rfl fun t _ => by simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hsum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun t => dotProduct u (p t)) (fun t => dotProduct (fun j => v t j) w)
      have hbessel_p : ∑ t ∈ P, dotProduct u (p t) ^ 2 ≤ ∑ i, u i ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin m, (u i - ∑ t ∈ P, dotProduct u (p t) * p t i) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        have hexp : ∑ i : Fin m, (u i - ∑ t ∈ P, dotProduct u (p t) * p t i) ^ 2 =
            ∑ i, u i ^ 2 - ∑ t ∈ P, dotProduct u (p t) ^ 2 := by
          have h1 : ∀ i, (u i - ∑ t ∈ P, dotProduct u (p t) * p t i) ^ 2 =
              u i ^ 2 - 2 * u i * (∑ t ∈ P, dotProduct u (p t) * p t i) +
              (∑ t ∈ P, dotProduct u (p t) * p t i) * (∑ s ∈ P, dotProduct u (p s) * p s i) := fun i => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hcross : ∑ i, 2 * u i * (∑ t ∈ P, dotProduct u (p t) * p t i) =
              2 * ∑ t ∈ P, dotProduct u (p t) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [sq, show dotProduct u (p t) = ∑ i, u i * p t i from rfl]
            conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hquad : ∑ i, (∑ t ∈ P, dotProduct u (p t) * p t i) * (∑ s ∈ P, dotProduct u (p s) * p s i) =
              ∑ t ∈ P, dotProduct u (p t) ^ 2 := by
            calc ∑ i, (∑ t ∈ P, dotProduct u (p t) * p t i) * (∑ s ∈ P, dotProduct u (p s) * p s i)
                = ∑ t ∈ P, ∑ s ∈ P, dotProduct u (p t) * dotProduct u (p s) * dotProduct (p t) (p s) := by
                  have hdist : ∀ i, (∑ t ∈ P, dotProduct u (p t) * p t i) * (∑ s ∈ P, dotProduct u (p s) * p s i) =
                      ∑ t ∈ P, ∑ s ∈ P, (dotProduct u (p t) * p t i) * (dotProduct u (p s) * p s i) := fun i => by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
                  simp_rw [hdist]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  conv_rhs => rw [show dotProduct (p t) (p s) = ∑ i, p t i * p s i from rfl, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ t ∈ P, dotProduct u (p t) ^ 2 := by
                  refine Finset.sum_congr rfl fun t ht => ?_
                  have : ∀ s ∈ P, dotProduct u (p t) * dotProduct u (p s) * dotProduct (p t) (p s) =
                      if t = s then dotProduct u (p t) ^ 2 else 0 := by
                    intro s hs
                    rw [hp_dot t s ht hs]
                    by_cases hEq : t = s
                    · subst hEq; simp [sq]
                    · simp [hEq]
                  rw [Finset.sum_congr rfl this]; simp [ht]
          rw [hcross, hquad]; ring
        linarith
      have hbessel_v : ∑ t ∈ P, dotProduct (fun j => v t j) w ^ 2 ≤ ∑ j, w j ^ 2 := by
        have hnn : 0 ≤ ∑ j : Fin n, (w j - ∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hexp : ∑ j : Fin n, (w j - ∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) ^ 2 =
            ∑ j, w j ^ 2 - ∑ t ∈ P, dotProduct (fun j' => v t j') w ^ 2 := by
          have h1 : ∀ j, (w j - ∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) ^ 2 =
              w j ^ 2 - 2 * w j * (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) +
              (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) *
              (∑ s ∈ P, dotProduct (fun j' => v s j') w * v s j) := fun j => by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hcross : ∑ j, 2 * w j * (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) =
              2 * ∑ t ∈ P, dotProduct (fun j' => v t j') w ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [sq, show dotProduct (fun j' => v t j') w = ∑ j, v t j * w j from rfl]
            conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hquad : ∑ j, (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) *
              (∑ s ∈ P, dotProduct (fun j' => v s j') w * v s j) =
              ∑ t ∈ P, dotProduct (fun j' => v t j') w ^ 2 := by
            calc ∑ j, (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) *
                  (∑ s ∈ P, dotProduct (fun j' => v s j') w * v s j)
                = ∑ t ∈ P, ∑ s ∈ P, dotProduct (fun j' => v t j') w *
                    dotProduct (fun j' => v s j') w * dotProduct (fun j' => v t j') (fun j' => v s j') := by
                  have hdist : ∀ j, (∑ t ∈ P, dotProduct (fun j' => v t j') w * v t j) *
                      (∑ s ∈ P, dotProduct (fun j' => v s j') w * v s j) =
                      ∑ t ∈ P, ∑ s ∈ P, (dotProduct (fun j' => v t j') w * v t j) *
                        (dotProduct (fun j' => v s j') w * v s j) := fun j => by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
                  simp_rw [hdist]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  conv_rhs => rw [show dotProduct (fun j' => v t j') (fun j' => v s j') = ∑ j, v t j * v s j from rfl, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ t ∈ P, dotProduct (fun j' => v t j') w ^ 2 := by
                  refine Finset.sum_congr rfl fun t ht => ?_
                  have : ∀ s ∈ P, dotProduct (fun j' => v t j') w * dotProduct (fun j' => v s j') w *
                      dotProduct (fun j' => v t j') (fun j' => v s j') =
                      if t = s then dotProduct (fun j' => v t j') w ^ 2 else 0 := by
                    intro s _
                    rw [hv_ortho t s]
                    by_cases hEq : t = s
                    · subst hEq; simp [sq]
                    · simp [hEq]
                  rw [Finset.sum_congr rfl this]; simp [ht]
          rw [hcross, hquad]; ring
        linarith
      exact le_trans hcs (mul_le_mul hbessel_p hbessel_v (Finset.sum_nonneg fun t _ => sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have hW₀_val : ∑ i, ∑ j, W₀ i j * M i j = ∑ t ∈ P, σ t := by
      calc ∑ i, ∑ j, W₀ i j * M i j
          = ∑ i, ∑ j, (∑ t ∈ P, p t i * v t j) * (∑ s ∈ P, σ s * p s i * v s j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hM_svd i j]; rfl
        _ = ∑ t ∈ P, ∑ s ∈ P, σ s * dotProduct (p t) (p s) * dotProduct (fun j => v t j) (fun j => v s j) := by
            have hdist : ∀ i j, (∑ t ∈ P, p t i * v t j) * (∑ s ∈ P, σ s * p s i * v s j) =
                ∑ t ∈ P, ∑ s ∈ P, p t i * v t j * (σ s * p s i * v s j) := fun i j => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
            simp_rw [hdist]
            have hsw : ∀ i, ∑ j, ∑ t ∈ P, ∑ s ∈ P, p t i * v t j * (σ s * p s i * v s j) =
                ∑ t ∈ P, ∑ s ∈ P, σ s * (p t i * p s i) * dotProduct (fun j => v t j) (fun j => v s j) := by
              intro i
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              conv_rhs => rw [show dotProduct (fun j => v t j) (fun j => v s j) = ∑ j, v t j * v s j from rfl, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hsw]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            conv_rhs => rw [show dotProduct (p t) (p s) = ∑ i, p t i * p s i from rfl, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ t ∈ P, σ t := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have : ∀ s ∈ P, σ s * dotProduct (p t) (p s) * dotProduct (fun j => v t j) (fun j => v s j) =
                if t = s then σ t else 0 := by
              intro s hs
              rw [hp_dot t s ht hs, hv_ortho t s]
              by_cases hEq : t = s
              · subst hEq; simp
              · simp [hEq]
            rw [Finset.sum_congr rfl this]; simp [ht]
    have hF_ge_sum : ∑ t ∈ P, σ t ≤ Fval :=
      le_csSup hF_bdd ⟨W₀, hW₀_op, hW₀_val.symm⟩
    -- Build U₀, V₀ from P ↪ Fin d
    let eP : Fin P.card ≃ {t // t ∈ P} := P.equivFin.symm
    let U₀ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i k =>
      if hk : k.1 < P.card then
        (Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i
      else 0
    let V₀ : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun k j =>
      if hk : k.1 < P.card then
        (Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j
      else 0
    have hUV_eq : U₀ * V₀ = S := by
      ext i j
      have hsqX : Real.sqrt (μX i) ≠ 0 := (Real.sqrt_pos.mpr (hμX i)).ne'
      have hsqY : Real.sqrt (μY j) ≠ 0 := (Real.sqrt_pos.mpr (hμY j)).ne'
      have h1 : (U₀ * V₀) i j =
          (Real.sqrt (μX i) * Real.sqrt (μY j))⁻¹ *
            ∑ k : Fin d, if hk : k.1 < P.card then
              σ (eP ⟨k.1, hk⟩).1 * p (eP ⟨k.1, hk⟩).1 i * v (eP ⟨k.1, hk⟩).1 j else 0 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [U₀, V₀, Matrix.of_apply]
        by_cases hk : k.1 < P.card
        · simp only [hk, dite_true]
          have hsqσ := Real.mul_self_sqrt (hσ_nn (eP ⟨k.1, hk⟩).1)
          have : (Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i *
              ((Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j) =
              (Real.sqrt (μX i) * Real.sqrt (μY j))⁻¹ *
              ((Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * Real.sqrt (σ (eP ⟨k.1, hk⟩).1)) *
                p (eP ⟨k.1, hk⟩).1 i * v (eP ⟨k.1, hk⟩).1 j) := by
            rw [mul_inv]; ring
          rw [this, hsqσ]
        · simp [hk]
      rw [h1]
      have hsumP : (∑ k : Fin d, if hk : k.1 < P.card then
            σ (eP ⟨k.1, hk⟩).1 * p (eP ⟨k.1, hk⟩).1 i * v (eP ⟨k.1, hk⟩).1 j else 0) =
          ∑ t ∈ P, σ t * p t i * v t j := by
        have hfin : (∑ k : Fin d, if hk : k.1 < P.card then
              σ (eP ⟨k.1, hk⟩).1 * p (eP ⟨k.1, hk⟩).1 i * v (eP ⟨k.1, hk⟩).1 j else 0) =
            ∑ a : Fin P.card, σ (eP a).1 * p (eP a).1 i * v (eP a).1 j := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin d => k.1 < P.card) Finset.univ)]
          · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hPcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
              (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
          · intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
        rw [hfin, Equiv.sum_comp eP (fun x : {t // t ∈ P} => σ x.1 * p x.1 i * v x.1 j)]
        exact Finset.sum_coe_sort P (fun t => σ t * p t i * v t j)
      rw [hsumP, ← hM_svd i j]
      simp only [M, Matrix.of_apply]
      field_simp [hsqX, hsqY]
    have hEn_eq : (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 =
        ∑ t ∈ P, σ t := by
      have hX_en : dotProduct μX (U₀ * U₀.transpose).diag = ∑ t ∈ P, σ t := by
        have h1 : dotProduct μX (U₀ * U₀.transpose).diag =
            ∑ k : Fin d, if hk : k.1 < P.card then σ (eP ⟨k.1, hk⟩).1 else 0 := by
          simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 < P.card
          · simp only [U₀, Matrix.of_apply, hk, dite_true]
            have hterm : ∀ i, μX i * ((Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i *
                ((Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i)) =
                σ (eP ⟨k.1, hk⟩).1 * (p (eP ⟨k.1, hk⟩).1 i * p (eP ⟨k.1, hk⟩).1 i) := by
              intro i
              have hsqX := Real.sq_sqrt (hμX i).le
              have hsqX_ne : Real.sqrt (μX i) ≠ 0 := (Real.sqrt_pos.mpr (hμX i)).ne'
              have hsqσ := Real.mul_self_sqrt (hσ_nn (eP ⟨k.1, hk⟩).1)
              calc μX i * ((Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i *
                    ((Real.sqrt (μX i))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * p (eP ⟨k.1, hk⟩).1 i))
                  = (μX i * ((Real.sqrt (μX i)) ^ 2)⁻¹) *
                    (Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * Real.sqrt (σ (eP ⟨k.1, hk⟩).1)) *
                    (p (eP ⟨k.1, hk⟩).1 i * p (eP ⟨k.1, hk⟩).1 i) := by ring
                _ = σ (eP ⟨k.1, hk⟩).1 * (p (eP ⟨k.1, hk⟩).1 i * p (eP ⟨k.1, hk⟩).1 i) := by
                    rw [hsqX, hsqσ, mul_inv_cancel₀ (hμX i).ne', one_mul]
            simp_rw [hterm, ← Finset.mul_sum]
            have h1p := hp_dot (eP ⟨k.1, hk⟩).1 (eP ⟨k.1, hk⟩).1 (eP ⟨k.1, hk⟩).2 (eP ⟨k.1, hk⟩).2
            simp only [ite_true, dotProduct] at h1p
            rw [h1p, mul_one]
          · simp [U₀, hk]
        rw [h1]
        have hfin : (∑ k : Fin d, if hk : k.1 < P.card then σ (eP ⟨k.1, hk⟩).1 else 0) =
            ∑ a : Fin P.card, σ (eP a).1 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin d => k.1 < P.card) Finset.univ)]
          · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hPcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
              (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
          · intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
        rw [hfin, Equiv.sum_comp eP (fun x : {t // t ∈ P} => σ x.1)]
        exact Finset.sum_coe_sort P σ
      have hY_en : dotProduct μY (V₀.transpose * V₀).diag = ∑ t ∈ P, σ t := by
        have h1 : dotProduct μY (V₀.transpose * V₀).diag =
            ∑ k : Fin d, if hk : k.1 < P.card then σ (eP ⟨k.1, hk⟩).1 else 0 := by
          simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 < P.card
          · simp only [V₀, Matrix.of_apply, hk, dite_true]
            have hterm : ∀ j, μY j * ((Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j *
                ((Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j)) =
                σ (eP ⟨k.1, hk⟩).1 * (v (eP ⟨k.1, hk⟩).1 j * v (eP ⟨k.1, hk⟩).1 j) := by
              intro j
              have hsqY := Real.sq_sqrt (hμY j).le
              have hsqσ := Real.mul_self_sqrt (hσ_nn (eP ⟨k.1, hk⟩).1)
              calc μY j * ((Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j *
                    ((Real.sqrt (μY j))⁻¹ * Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * v (eP ⟨k.1, hk⟩).1 j))
                  = (μY j * ((Real.sqrt (μY j)) ^ 2)⁻¹) *
                    (Real.sqrt (σ (eP ⟨k.1, hk⟩).1) * Real.sqrt (σ (eP ⟨k.1, hk⟩).1)) *
                    (v (eP ⟨k.1, hk⟩).1 j * v (eP ⟨k.1, hk⟩).1 j) := by ring
                _ = σ (eP ⟨k.1, hk⟩).1 * (v (eP ⟨k.1, hk⟩).1 j * v (eP ⟨k.1, hk⟩).1 j) := by
                    rw [hsqY, hsqσ, mul_inv_cancel₀ (hμY j).ne', one_mul]
            simp_rw [hterm, ← Finset.mul_sum]
            have h1v := hv_ortho (eP ⟨k.1, hk⟩).1 (eP ⟨k.1, hk⟩).1
            simp only [ite_true, dotProduct] at h1v
            rw [h1v, mul_one]
          · simp [V₀, hk]
        rw [h1]
        have hfin : (∑ k : Fin d, if hk : k.1 < P.card then σ (eP ⟨k.1, hk⟩).1 else 0) =
            ∑ a : Fin P.card, σ (eP a).1 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin d => k.1 < P.card) Finset.univ)]
          · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hPcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
              (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
          · intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
        rw [hfin, Equiv.sum_comp eP (fun x : {t // t ∈ P} => σ x.1)]
        exact Finset.sum_coe_sort P σ
      linarith
    have hF_le_en : Fval ≤ (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 := by
      refine csSup_le ⟨0, 0, fun u v => by simp; exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), by simp⟩ ?_
      rintro t ⟨W, hW, rfl⟩
      have hM_fac : ∀ i j, M i j = ∑ k : Fin d, (Real.sqrt (μX i) * U₀ i k) * (Real.sqrt (μY j) * V₀ k j) := by
        intro i j
        have h := congrFun (congrFun hUV_eq i) j
        rw [Matrix.mul_apply] at h
        simp only [M, Matrix.of_apply, ← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsplit : ∑ i, ∑ j, W i j * M i j =
          ∑ k : Fin d, ∑ i, ∑ j, (Real.sqrt (μX i) * U₀ i k) * W i j * (Real.sqrt (μY j) * V₀ k j) := by
        simp_rw [hM_fac, Finset.mul_sum]
        have h1 : ∀ i, ∑ j, ∑ k : Fin d, W i j * (Real.sqrt (μX i) * U₀ i k * (Real.sqrt (μY j) * V₀ k j)) =
            ∑ k : Fin d, ∑ j, (Real.sqrt (μX i) * U₀ i k) * W i j * (Real.sqrt (μY j) * V₀ k j) := fun i => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
      rw [hsplit]
      have hle_k : ∀ k : Fin d,
          (∑ i, ∑ j, (Real.sqrt (μX i) * U₀ i k) * W i j * (Real.sqrt (μY j) * V₀ k j)) ≤
          (∑ i, μX i * U₀ i k ^ 2 + ∑ j, μY j * V₀ k j ^ 2) / 2 := by
        intro k
        have h := hW (fun i => Real.sqrt (μX i) * U₀ i k) (fun j => Real.sqrt (μY j) * V₀ k j)
        have hA : ∑ i, (Real.sqrt (μX i) * U₀ i k) ^ 2 = ∑ i, μX i * U₀ i k ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hμX i).le]
        have hB : ∑ j, (Real.sqrt (μY j) * V₀ k j) ^ 2 = ∑ j, μY j * V₀ k j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hμY j).le]
        rw [hA, hB] at h
        have hAnn : 0 ≤ ∑ i, μX i * U₀ i k ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hμX i).le (sq_nonneg _)
        have hBnn : 0 ≤ ∑ j, μY j * V₀ k j ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hμY j).le (sq_nonneg _)
        nlinarith [sq_nonneg ((∑ i, μX i * U₀ i k ^ 2) - (∑ j, μY j * V₀ k j ^ 2)),
          sq_nonneg ((∑ i, ∑ j, (Real.sqrt (μX i) * U₀ i k) * W i j * (Real.sqrt (μY j) * V₀ k j)) -
            (∑ i, μX i * U₀ i k ^ 2 + ∑ j, μY j * V₀ k j ^ 2) / 2)]
      have hsum_k := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hle_k k)
      have hRHS : (∑ k : Fin d, (∑ i, μX i * U₀ i k ^ 2 + ∑ j, μY j * V₀ k j ^ 2) / 2) =
          (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        congr 1; congr 1
        · simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        · simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      linarith
    have hF_eq : Fval = ∑ t ∈ P, σ t := le_antisymm (le_trans hF_le_en hEn_eq.le) hF_ge_sum
    have hF_le_sqrt : Fval ≤ Real.sqrt (d : ℝ) := by
      rw [hF_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) σ
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have htr : ∑ t ∈ P, σ t ^ 2 ≤ 1 := by
        calc ∑ t ∈ P, σ t ^ 2 = ∑ t ∈ P, eig t := Finset.sum_congr rfl fun t _ => hσ_sq t
          _ ≤ ∑ t : Fin n, eig t := Finset.sum_le_univ_sum_of_nonneg heig_nn
          _ = G.trace := hG.trace_eq_sum_eigenvalues.symm
          _ = ∑ i, ∑ j, M i j ^ 2 := by
              simp only [G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, sq]
              rw [Finset.sum_comm]
          _ = 1 := by
              have : ∀ i j, M i j ^ 2 = μX i * μY j := fun i j => by
                simp only [M, Matrix.of_apply, mul_pow, Real.sq_sqrt (hμX i).le, Real.sq_sqrt (hμY j).le, hS2 i j, mul_one]
              simp_rw [this, ← Finset.mul_sum, hμY1, mul_one, hμX1]
      have hsq : (∑ t ∈ P, σ t) ^ 2 ≤ (d : ℝ) := by
        have hp_le : (P.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hPcard
        nlinarith [Finset.sum_nonneg (s := P) (fun t _ => sq_nonneg (σ t))]
      have hsum_nn : 0 ≤ ∑ t ∈ P, σ t := Finset.sum_nonneg fun t _ => hσ_nn t
      exact Real.le_sqrt_of_sq_le hsq
    exact ⟨U₀, V₀, hUV_eq, by linarith, hF_le_sqrt⟩
  -- Section 3.1: Variational reduction to h₃
  obtain ⟨R₀, h₃R⟩ := h₃
  have hT_ev : ∀ᶠ r : ℕ in Filter.atTop, (100000 : ℝ) ≤ (r : ℝ) ^ (1 / 1000000 : ℝ) :=
    (Filter.Tendsto.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000000))
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (100000 : ℝ))
  rw [Filter.eventually_atTop] at hT_ev
  obtain ⟨R_asymp, hR_asymp⟩ := hT_ev
  let R₁ : ℕ := max (max 1000 R₀) R_asymp
  let C : ℝ := max 10 (350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro r m n hr1000 hm hn _hm2 _hn2 M hMbin hMrk hMsparse
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ex : ℝ := 49999 / 100000
  let π0X : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
  let π0Y : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hπ0X_pos : ∀ i, 0 < π0X i := fun _ => inv_pos.mpr hm_pos
  have hπ0Y_pos : ∀ j, 0 < π0Y j := fun _ => inv_pos.mpr hn_pos
  have hπ0X_sum : ∑ i : Fin m, π0X i = 1 := by
    simp [π0X, mul_inv_cancel₀ hm_pos.ne']
  have hπ0Y_sum : ∑ j : Fin n, π0Y j = 1 := by
    simp [π0Y, mul_inv_cancel₀ hn_pos.ne']
  have hM_mean_le_half : (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j) ≤ 1 / 2 := by
    have h1 : (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j) =
        (∑ i : Fin m, ∑ j : Fin n, M i j) / ((m : ℝ) * (n : ℝ)) := by
      simp only [π0X, π0Y, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_inv]; ring
    rw [h1, div_le_iff₀ (mul_pos hm_pos hn_pos)]
    linarith
  -- Case 1: r < R₁ via low-density Gaussian hyperplane rounding (h₁)
  by_cases hr_small : r < R₁
  · have hr1_ge1 : 1 ≤ r + 1 := by omega
    obtain ⟨A, B, hAB0, hABmass⟩ :=
      h₁ m n (r + 1) hm hn hr1_ge1 π0X π0Y hπ0X_pos hπ0X_sum hπ0Y_pos hπ0Y_sum M hMbin hMrk hM_mean_le_half
    refine ⟨A, B, 0, hAB0, ?_⟩
    have hmass_eq : (∑ i ∈ A, π0X i) * (∑ j ∈ B, π0Y j) =
        ((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
      simp only [π0X, π0Y, Finset.sum_const, nsmul_eq_mul]
      field_simp [hm_pos.ne', hn_pos.ne']
    rw [hmass_eq] at hABmass
    have hp_prod : ((r + 1 : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j) ≤ (r : ℝ) := by
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        linarith
      have hp_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        have hMnn : 0 ≤ M i j := by rcases hMbin i j with h | h <;> linarith
        exact mul_nonneg (mul_nonneg (hπ0X_pos i).le (hπ0Y_pos j).le) hMnn
      nlinarith
    have hsqrt_le : Real.sqrt (((r + 1 : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j)) ≤
        Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt hp_prod
    have hexp_neg1 : Real.exp (-1) ≤ 9 / 16 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hr_pos.le]
      exact_mod_cast (show 1 ≤ r by omega)
    have h_low : Real.exp (-241 * Real.sqrt (r : ℝ)) ≤
        ((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
      calc Real.exp (-241 * Real.sqrt (r : ℝ))
          ≤ Real.exp (-1 - 240 * Real.sqrt (r : ℝ)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = Real.exp (-1) * Real.exp (-240 * Real.sqrt (r : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        _ ≤ (9 / 16 : ℝ) * Real.exp (-240 * Real.sqrt (((r + 1 : ℕ) : ℝ) *
              (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j))) := by
            refine mul_le_mul hexp_neg1 ?_ (Real.exp_pos _).le (by norm_num)
            apply Real.exp_le_exp.mpr; linarith
        _ ≤ ((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ)) := hABmass
    have h_rpow_split : Real.sqrt (r : ℝ) ≤ (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex := by
      rw [Real.sqrt_eq_rpow]
      have hsplit : (r : ℝ) ^ (1 / 2 : ℝ) = (r : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex := by
        rw [← Real.rpow_add hr_pos]; congr 1; norm_num [ex]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
      exact Real.rpow_le_rpow hr_pos.le (by exact_mod_cast hr_small.le) (by norm_num)
    have h_log2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have h_exp_le_rpow : Real.exp (241 * Real.sqrt (r : ℝ)) ≤ Real.rpow 2 (C * (r : ℝ) ^ ex) := by
      change Real.exp (241 * Real.sqrt (r : ℝ)) ≤ (2 : ℝ) ^ (C * (r : ℝ) ^ ex)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hC_ge : 350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ) ≤ C := le_max_right _ _
      have hr_ex_nn : 0 ≤ (r : ℝ) ^ ex := Real.rpow_nonneg hr_pos.le _
      have h1 : 241 * Real.sqrt (r : ℝ) ≤ 241 * ((R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex) := by
        linarith
      have h2 : 241 * ((R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex) ≤
          (69 / 100 : ℝ) * (350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex) := by
        have hnn : 0 ≤ (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex :=
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R₁) _) hr_ex_nn
        nlinarith
      have h3 : (69 / 100 : ℝ) * (350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex) ≤
          Real.log 2 * (C * (r : ℝ) ^ ex) := by
        have h4 : 350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex ≤ C * (r : ℝ) ^ ex :=
          mul_le_mul_of_nonneg_right hC_ge hr_ex_nn
        have hnn : 0 ≤ 350 * (R₁ : ℝ) ^ (1 / 100000 : ℝ) * (r : ℝ) ^ ex :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg R₁) _)) hr_ex_nn
        nlinarith
      linarith
    rw [le_div_iff₀ (mul_pos hm_pos hn_pos)] at h_low
    have hmul := mul_le_mul_of_nonneg_right h_low (Real.exp_pos (241 * Real.sqrt (r : ℝ))).le
    have hcancel : Real.exp (-241 * Real.sqrt (r : ℝ)) * ((m : ℝ) * (n : ℝ)) * Real.exp (241 * Real.sqrt (r : ℝ)) =
        (m : ℝ) * (n : ℝ) := by
      calc Real.exp (-241 * Real.sqrt (r : ℝ)) * ((m : ℝ) * (n : ℝ)) * Real.exp (241 * Real.sqrt (r : ℝ))
          = (Real.exp (-241 * Real.sqrt (r : ℝ)) * Real.exp (241 * Real.sqrt (r : ℝ))) * ((m : ℝ) * (n : ℝ)) := by ring
        _ = 1 * ((m : ℝ) * (n : ℝ)) := by rw [← Real.exp_add, show -241 * Real.sqrt (r : ℝ) + 241 * Real.sqrt (r : ℝ) = 0 by ring, Real.exp_zero]
        _ = (m : ℝ) * (n : ℝ) := one_mul _
    rw [hcancel] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left h_exp_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  -- Case 2: r ≥ R₁ -> contradiction via h₂, variational J⁺ minimization, and h₃
  push Not at hr_small
  have hr_ge_R0 : R₀ ≤ r := le_trans (le_trans (le_max_right 1000 R₀) (le_max_left _ R_asymp)) hr_small
  have hr_ge_asymp : R_asymp ≤ r := le_trans (le_max_right _ R_asymp) hr_small
  let T : ℝ := (r : ℝ) ^ (1 / 1000000 : ℝ)
  have hT_ge : (100000 : ℝ) ≤ T := hR_asymp r hr_ge_asymp
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hr_rpow_T : ∀ a : ℝ, (r : ℝ) ^ a = T ^ (1000000 * a) := fun a => by
    simp only [T]
    rw [← Real.rpow_mul hr_pos.le]
    congr 1; ring
  -- Assume for contradiction no monochromatic rectangle satisfies the goal
  by_contra hno_rect
  have hno_unif : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)) (v : ℝ),
      (∀ i ∈ A, ∀ j ∈ B, M i j = v) →
      ((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ)) < Real.exp (-4 * (r : ℝ) ^ ex) := by
    intro A B v hmono
    by_contra hge; push Not at hge
    apply hno_rect
    refine ⟨A, B, v, hmono, ?_⟩
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
    have hexp_le : Real.exp (4 * (r : ℝ) ^ ex) ≤ Real.rpow 2 (C * (r : ℝ) ^ ex) := by
      change Real.exp (4 * (r : ℝ) ^ ex) ≤ (2 : ℝ) ^ (C * (r : ℝ) ^ ex)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hC10 : (10 : ℝ) ≤ C := le_max_left _ _
      have hr_ex_nn : 0 ≤ (r : ℝ) ^ ex := Real.rpow_nonneg hr_pos.le _
      have h1 : (5 : ℝ) ≤ Real.log 2 * C := by nlinarith only [hlog2, hC10]
      nlinarith only [h1, hr_ex_nn]
    rw [le_div_iff₀ (mul_pos hm_pos hn_pos)] at hge
    have hmul := mul_le_mul_of_nonneg_right hge (Real.exp_pos (4 * (r : ℝ) ^ ex)).le
    have hcancel : Real.exp (-4 * (r : ℝ) ^ ex) * ((m : ℝ) * (n : ℝ)) * Real.exp (4 * (r : ℝ) ^ ex) =
        (m : ℝ) * (n : ℝ) := by
      calc Real.exp (-4 * (r : ℝ) ^ ex) * ((m : ℝ) * (n : ℝ)) * Real.exp (4 * (r : ℝ) ^ ex)
          = (Real.exp (-4 * (r : ℝ) ^ ex) * Real.exp (4 * (r : ℝ) ^ ex)) * ((m : ℝ) * (n : ℝ)) := by ring
        _ = 1 * ((m : ℝ) * (n : ℝ)) := by rw [← Real.exp_add, show -4 * (r : ℝ) ^ ex + 4 * (r : ℝ) ^ ex = 0 by ring, Real.exp_zero]
        _ = (m : ℝ) * (n : ℝ) := one_mul _
    rw [hcancel] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  -- Step 1: Apply h₂ (box-constrained biasing) to S₀ = J - 2M at β = 11 / 1000000
  let β : ℝ := 11 / 1000000
  let S₀ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => 1 - 2 * M i j
  have hS₀_sq : ∀ i j, S₀ i j ^ 2 = 1 := fun i j => by
    simp only [S₀, Matrix.of_apply]
    rcases hMbin i j with h | h <;> rw [h] <;> norm_num
  have hS₀_rk : S₀.rank ≤ r + 2 := by
    have hEq : S₀ = Matrix.of (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) - (2 : ℝ) • M := by
      ext i j; simp [S₀]
    rw [hEq]
    have h1 := h_rank_sub (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) ((2 : ℝ) • M)
    have h2 := h_rank_ones m n
    have h3 := h_rank_smul_le (2 : ℝ) M
    omega
  have hS₀_mean_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * S₀ i j := by
    have h1 : ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * S₀ i j =
        1 - 2 * ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j := by
      calc ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * S₀ i j
          = ∑ i : Fin m, ∑ j : Fin n, (π0X i * π0Y j - 2 * (π0X i * π0Y j * M i j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [S₀]; ring
        _ = (∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j) - ∑ i : Fin m, ∑ j : Fin n, 2 * (π0X i * π0Y j * M i j) := by
            simp_rw [Finset.sum_sub_distrib]
        _ = 1 - 2 * ∑ i : Fin m, ∑ j : Fin n, π0X i * π0Y j * M i j := by
            congr 1
            · simp_rw [← Finset.mul_sum, hπ0Y_sum, mul_one, hπ0X_sum]
            · simp_rw [← Finset.mul_sum]
    linarith
  have hr_pow_β_ge100 : (100 : ℝ) ≤ (r : ℝ) ^ β := by
    rw [hr_rpow_T β, show (1000000 : ℝ) * β = 11 by norm_num [β]]
    have h1 : T ≤ T ^ (11 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 11)
    linarith
  have hr_pow_half_sub_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 / 2 : ℝ) - β) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ r by omega)) (by norm_num [β])
  obtain ⟨ν0X, ν0Y, hν0X_nn, hν0X_sum, hν0Y_nn, hν0Y_sum, hν0_bias, hν0_log⟩ :=
    h₂ r β (by omega) (by norm_num [β]) hr_pow_β_ge100 hr_pow_half_sub_ge1
      m n hm hn π0X π0Y hπ0X_pos hπ0X_sum hπ0Y_pos hπ0Y_sum S₀ hS₀_sq hS₀_rk hS₀_mean_nn
  -- Restrict ν0X, ν0Y, S₀ to their positive supports Xb × Yb
  let Xb : Finset (Fin m) := Finset.univ.filter (fun i => 0 < ν0X i)
  let Yb : Finset (Fin n) := Finset.univ.filter (fun j => 0 < ν0Y j)
  have hXb_sum : ∑ i ∈ Xb, ν0X i = 1 := by
    rw [← hν0X_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hle : ν0X i ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    exact le_antisymm hle (hν0X_nn i)
  have hYb_sum : ∑ j ∈ Yb, ν0Y j = 1 := by
    rw [← hν0Y_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hle : ν0Y j ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
    exact le_antisymm hle (hν0Y_nn j)
  have hXb_ne : Xb.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hXb_sum; norm_num at hXb_sum
  have hYb_ne : Yb.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hYb_sum; norm_num at hYb_sum
  let mb : ℕ := Xb.card
  let nb : ℕ := Yb.card
  have hmb : 0 < mb := Finset.card_pos.mpr hXb_ne
  have hnb : 0 < nb := Finset.card_pos.mpr hYb_ne
  let eXb : Fin mb ≃ {i // i ∈ Xb} := Xb.equivFin.symm
  let eYb : Fin nb ≃ {j // j ∈ Yb} := Yb.equivFin.symm
  let μ0X : Fin mb → ℝ := fun a => ν0X (eXb a).1
  let μ0Y : Fin nb → ℝ := fun b => ν0Y (eYb b).1
  have hμ0X_pos : ∀ a, 0 < μ0X a := fun a => (Finset.mem_filter.mp (eXb a).2).2
  have hμ0Y_pos : ∀ b, 0 < μ0Y b := fun b => (Finset.mem_filter.mp (eYb b).2).2
  have hμ0X_sum : ∑ a : Fin mb, μ0X a = 1 := by
    rw [Equiv.sum_comp eXb (fun x : {i // i ∈ Xb} => ν0X x.1), Finset.sum_coe_sort Xb ν0X, hXb_sum]
  have hμ0Y_sum : ∑ b : Fin nb, μ0Y b = 1 := by
    rw [Equiv.sum_comp eYb (fun y : {j // j ∈ Yb} => ν0Y y.1), Finset.sum_coe_sort Yb ν0Y, hYb_sum]
  let Sb : Matrix (Fin mb) (Fin nb) ℝ := S₀.submatrix (fun a => (eXb a).1) (fun b => (eYb b).1)
  have hSb_sq : ∀ a b, Sb a b ^ 2 = 1 := fun a b => hS₀_sq (eXb a).1 (eYb b).1
  have hSb_rk : Sb.rank ≤ r + 2 := le_trans (Matrix.rank_submatrix_le S₀ _ _) hS₀_rk
  let t₀ : ℝ := ∑ a : Fin mb, ∑ b : Fin nb, μ0X a * μ0Y b * Sb a b
  have ht₀_ge : 4 * (r : ℝ) ^ (-β) ≤ t₀ := by
    have heq : t₀ = ∑ i : Fin m, ∑ j : Fin n, ν0X i * ν0Y j * S₀ i j := by
      have hinner : ∀ a : Fin mb, ∑ b : Fin nb, μ0X a * μ0Y b * Sb a b =
          ∑ j : Fin n, ν0X (eXb a).1 * ν0Y j * S₀ (eXb a).1 j := by
        intro a
        calc ∑ b : Fin nb, μ0X a * μ0Y b * Sb a b
            = ∑ j ∈ Yb, ν0X (eXb a).1 * ν0Y j * S₀ (eXb a).1 j := by
              simp only [μ0X, μ0Y, Sb, Matrix.submatrix_apply]
              rw [Equiv.sum_comp eYb (fun y : {j // j ∈ Yb} => ν0X (eXb a).1 * ν0Y y.1 * S₀ (eXb a).1 y.1)]
              exact Finset.sum_coe_sort Yb (fun j => ν0X (eXb a).1 * ν0Y j * S₀ (eXb a).1 j)
          _ = ∑ j : Fin n, ν0X (eXb a).1 * ν0Y j * S₀ (eXb a).1 j := by
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
              have h0 : ν0Y j = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hν0Y_nn j)
              simp [h0]
      simp_rw [t₀, hinner]
      calc ∑ a : Fin mb, ∑ j : Fin n, ν0X (eXb a).1 * ν0Y j * S₀ (eXb a).1 j
          = ∑ i ∈ Xb, ∑ j : Fin n, ν0X i * ν0Y j * S₀ i j := by
            rw [Equiv.sum_comp eXb (fun x : {i // i ∈ Xb} => ∑ j : Fin n, ν0X x.1 * ν0Y j * S₀ x.1 j)]
            exact Finset.sum_coe_sort Xb (fun i => ∑ j : Fin n, ν0X i * ν0Y j * S₀ i j)
        _ = ∑ i : Fin m, ∑ j : Fin n, ν0X i * ν0Y j * S₀ i j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have h0 : ν0X i = 0 := le_antisymm (by by_contra hp; push Not at hp; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hν0X_nn i)
            simp [h0]
    linarith
  have hlog_ratio_lt : 800 * (r : ℝ) ^ ((1 / 2 : ℝ) - β) + 4 < 0.05 * (r : ℝ) ^ ex := by
    have hsplit : (r : ℝ) ^ ((1 / 2 : ℝ) - β) = T⁻¹ * (r : ℝ) ^ ex := by
      rw [hr_rpow_T, hr_rpow_T, show T⁻¹ = T ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hT_pos]
      congr 1; norm_num [β, ex]
    have hrex_ge : (100000 : ℝ) ≤ (r : ℝ) ^ ex := by
      rw [hr_rpow_T ex, show (1000000 : ℝ) * ex = 499990 by norm_num [ex]]
      exact le_trans hT_ge (by simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 499990))
    have hTinv : T⁻¹ ≤ 1 / 100000 := by
      rw [inv_le_comm₀ hT_pos (by norm_num : (0 : ℝ) < 1 / 100000)]; linarith
    rw [hsplit]
    nlinarith [Real.rpow_nonneg hr_pos.le ex]
  have hno_Sb_rect : ∀ (A : Finset (Fin mb)) (B : Finset (Fin nb)) (v : ℝ),
      (∀ a ∈ A, ∀ b ∈ B, Sb a b = v) →
      (∑ a ∈ A, μ0X a) * (∑ b ∈ B, μ0Y b) < Real.exp (-3.95 * (r : ℝ) ^ ex) := by
    intro A B v hmono
    let fXb : Fin mb ↪ Fin m := ⟨fun a => (eXb a).1, fun a₁ a₂ h => eXb.injective (Subtype.ext h)⟩
    let fYb : Fin nb ↪ Fin n := ⟨fun b => (eYb b).1, fun b₁ b₂ h => eYb.injective (Subtype.ext h)⟩
    have hM_mono : ∀ i ∈ A.map fXb, ∀ j ∈ B.map fYb, M i j = (1 - v) / 2 := by
      intro i hi j hj
      rw [Finset.mem_map] at hi hj
      rcases hi with ⟨a, ha, rfl⟩
      rcases hj with ⟨b, hb, rfl⟩
      have hs := hmono a ha b hb
      simp only [Sb, Matrix.submatrix_apply, S₀, Matrix.of_apply] at hs
      change M (eXb a).1 (eYb b).1 = (1 - v) / 2
      linarith only [hs]
    have hunif := hno_unif (A.map fXb) (B.map fYb) ((1 - v) / 2) hM_mono
    rw [Finset.card_map, Finset.card_map] at hunif
    have hbound : (∑ a ∈ A, μ0X a) * (∑ b ∈ B, μ0Y b) ≤
        Real.exp (0.05 * (r : ℝ) ^ ex) * (((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ))) := by
      have hterm : ∀ a ∈ A, ∀ b ∈ B, μ0X a * μ0Y b ≤ Real.exp (0.05 * (r : ℝ) ^ ex) * (π0X (eXb a).1 * π0Y (eYb b).1) := by
        intro a _ b _
        have hlt := lt_trans (hν0_log (eXb a).1 (eYb b).1 (hμ0X_pos a) (hμ0Y_pos b)) hlog_ratio_lt
        have hexp := Real.exp_le_exp.mpr hlt.le
        rw [Real.exp_add, Real.exp_log (div_pos (hμ0X_pos a) (hπ0X_pos (eXb a).1)),
            Real.exp_log (div_pos (hμ0Y_pos b) (hπ0Y_pos (eYb b).1))] at hexp
        have hmul := mul_le_mul_of_nonneg_right hexp (mul_pos (hπ0X_pos (eXb a).1) (hπ0Y_pos (eYb b).1)).le
        have heqL : μ0X a / π0X (eXb a).1 * (μ0Y b / π0Y (eYb b).1) * (π0X (eXb a).1 * π0Y (eYb b).1) = μ0X a * μ0Y b := by
          field_simp [(hπ0X_pos (eXb a).1).ne', (hπ0Y_pos (eYb b).1).ne']
        linarith
      have h1 : (∑ a ∈ A, μ0X a) * (∑ b ∈ B, μ0Y b) = ∑ a ∈ A, ∑ b ∈ B, μ0X a * μ0Y b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      have h2 : ∑ a ∈ A, ∑ b ∈ B, μ0X a * μ0Y b ≤
          ∑ a ∈ A, ∑ b ∈ B, Real.exp (0.05 * (r : ℝ) ^ ex) * (π0X (eXb a).1 * π0Y (eYb b).1) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
      have h3 : ∑ a ∈ A, ∑ b ∈ B, Real.exp (0.05 * (r : ℝ) ^ ex) * (π0X (eXb a).1 * π0Y (eYb b).1) =
          Real.exp (0.05 * (r : ℝ) ^ ex) * (((A.card : ℝ) * (B.card : ℝ)) / ((m : ℝ) * (n : ℝ))) := by
        simp only [π0X, π0Y, Finset.sum_const, nsmul_eq_mul]
        rw [div_eq_mul_inv, mul_inv]; ring
      linarith only [h1, h2, h3]
    have h4 := lt_of_le_of_lt hbound (mul_lt_mul_of_pos_left hunif (Real.exp_pos _))
    rw [← Real.exp_add] at h4
    have hexp_eq : 0.05 * (r : ℝ) ^ ex + -4 * (r : ℝ) ^ ex = -3.95 * (r : ℝ) ^ ex := by ring
    rwa [hexp_eq] at h4
  -- Step 2: Minimize J⁺ over the compact product simplex Δ(mb) × Δ(nb)
  clear h₁ h₂ hM_mean_le_half hS₀_mean_nn hS₀_sq hS₀_rk hν0_bias hν0_log hr_pow_β_ge100 hr_pow_half_sub_ge1 hno_rect hno_unif hlog_ratio_lt
  let B₀ : ℝ := (r : ℝ) ^ (11 / 500000 : ℝ)
  let Λs : ℝ := (r : ℝ) ^ (125003 / 250000 : ℝ)
  have hB₀_pos : 0 < B₀ := Real.rpow_pos_of_pos hr_pos _
  have hΛs_pos : 0 < Λs := Real.rpow_pos_of_pos hr_pos _
  let g : ℝ → ℝ := fun t => 2 * (1 - t) - (1 - t) ^ 2 / 4
  let opLe1b : Matrix (Fin mb) (Fin nb) ℝ → Prop := fun W =>
    ∀ (u : Fin mb → ℝ) (v : Fin nb → ℝ), (∑ a, ∑ b, u a * W a b * v b) ^ 2 ≤ (∑ a, u a ^ 2) * (∑ b, v b ^ 2)
  let Ab : (Fin mb → ℝ) → (Fin nb → ℝ) → Matrix (Fin mb) (Fin nb) ℝ := fun ρX ρY =>
    Matrix.of fun a b => Real.sqrt (max 0 (ρX a)) * Real.sqrt (max 0 (ρY b)) * Sb a b
  let Fb : (Fin mb → ℝ) → (Fin nb → ℝ) → ℝ := fun ρX ρY =>
    sSup { t : ℝ | ∃ W, opLe1b W ∧ t = ∑ a, ∑ b, W a b * Ab ρX ρY a b }
  have hW_frob_b : ∀ W : Matrix (Fin mb) (Fin nb) ℝ, opLe1b W → ∑ a, ∑ b, W a b ^ 2 ≤ (mb : ℝ) := by
    intro W hW
    have hrow : ∀ a₀ : Fin mb, ∑ b, W a₀ b ^ 2 ≤ 1 := by
      intro a₀
      let e0 : Fin mb → ℝ := Pi.single a₀ (1 : ℝ)
      have h := hW e0 (fun b => W a₀ b)
      have hL : ∑ a, ∑ b, e0 a * W a b * W a₀ b = ∑ b, W a₀ b ^ 2 := by
        have : ∀ a, ∑ b, e0 a * W a b * W a₀ b =
            if a = a₀ then ∑ b, W a₀ b ^ 2 else 0 := fun a => by
          by_cases ha : a = a₀
          · subst ha; simp [e0, Pi.single_eq_same, sq]
          · simp [e0, ha]
        simp [this]
      have hR : ∑ a, e0 a ^ 2 = 1 := by
        have : ∀ a, e0 a ^ 2 = if a = a₀ then 1 else 0 := fun a => by
          by_cases ha : a = a₀
          · subst ha; simp [e0, Pi.single_eq_same]
          · simp [e0, ha]
        simp [this]
      rw [hL, hR, one_mul] at h
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun b _ => sq_nonneg (W a₀ b))]
    calc ∑ a, ∑ b, W a b ^ 2 ≤ ∑ _a : Fin mb, (1 : ℝ) := Finset.sum_le_sum fun a _ => hrow a
      _ = (mb : ℝ) := by simp
  have hFb_ne : ∀ ρX ρY, { t : ℝ | ∃ W, opLe1b W ∧ t = ∑ a, ∑ b, W a b * Ab ρX ρY a b }.Nonempty := fun ρX ρY =>
    ⟨0, 0, fun u v => by simp; exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), by simp⟩
  have hFb_bdd : ∀ ρX ρY, BddAbove { t : ℝ | ∃ W, opLe1b W ∧ t = ∑ a, ∑ b, W a b * Ab ρX ρY a b } := by
    intro ρX ρY
    refine ⟨Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, Ab ρX ρY a b ^ 2), ?_⟩
    rintro t ⟨W, hW, rfl⟩
    have hcs : (∑ a, ∑ b, W a b * Ab ρX ρY a b) ^ 2 ≤
        (∑ a, ∑ b, W a b ^ 2) * (∑ a, ∑ b, Ab ρX ρY a b ^ 2) := by
      simpa [Fintype.sum_prod_type] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mb × Fin nb))
          (fun x => W x.1 x.2) (fun x => Ab ρX ρY x.1 x.2))
    have hAnn : 0 ≤ ∑ a, ∑ b, Ab ρX ρY a b ^ 2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hsq : (∑ a, ∑ b, W a b * Ab ρX ρY a b) ^ 2 ≤
        (Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, Ab ρX ρY a b ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg mb), Real.sq_sqrt hAnn]
      exact le_trans hcs (mul_le_mul_of_nonneg_right (hW_frob_b W hW) hAnn)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (mb : ℝ)) (Real.sqrt_nonneg (∑ a, ∑ b, Ab ρX ρY a b ^ 2))]
  have hFb_lip : ∀ p q : (Fin mb → ℝ) × (Fin nb → ℝ),
      |Fb p.1 p.2 - Fb q.1 q.2| ≤
        Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2) := by
    have honeside : ∀ p q : (Fin mb → ℝ) × (Fin nb → ℝ),
        Fb p.1 p.2 - Fb q.1 q.2 ≤
          Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2) := by
      intro p q
      rw [sub_le_iff_le_add]
      refine csSup_le (hFb_ne p.1 p.2) ?_
      rintro t ⟨W, hW, rfl⟩
      have hq_le : ∑ a, ∑ b, W a b * Ab q.1 q.2 a b ≤ Fb q.1 q.2 :=
        le_csSup (hFb_bdd q.1 q.2) ⟨W, hW, rfl⟩
      have hdiff : ∑ a, ∑ b, W a b * Ab p.1 p.2 a b - ∑ a, ∑ b, W a b * Ab q.1 q.2 a b =
          ∑ a, ∑ b, W a b * (Ab p.1 p.2 a b - Ab q.1 q.2 a b) := by
        simp_rw [← Finset.sum_sub_distrib, mul_sub]
      have hcs : (∑ a, ∑ b, W a b * (Ab p.1 p.2 a b - Ab q.1 q.2 a b)) ^ 2 ≤
          (∑ a, ∑ b, W a b ^ 2) * (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2) := by
        simpa [Fintype.sum_prod_type] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mb × Fin nb))
            (fun x => W x.1 x.2) (fun x => Ab p.1 p.2 x.1 x.2 - Ab q.1 q.2 x.1 x.2))
      have hDnn : 0 ≤ ∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hsq : (∑ a, ∑ b, W a b * (Ab p.1 p.2 a b - Ab q.1 q.2 a b)) ^ 2 ≤
          (Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg mb), Real.sq_sqrt hDnn]
        exact le_trans hcs (mul_le_mul_of_nonneg_right (hW_frob_b W hW) hDnn)
      have hbd : ∑ a, ∑ b, W a b * (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ≤
          Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2) := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg (mb : ℝ))
          (Real.sqrt_nonneg (∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2))]
      linarith
    intro p q
    rw [abs_le]
    refine ⟨?_, honeside p q⟩
    have hsym := honeside q p
    have hsq_eq : ∑ a, ∑ b, (Ab q.1 q.2 a b - Ab p.1 p.2 a b) ^ 2 =
        ∑ a, ∑ b, (Ab p.1 p.2 a b - Ab q.1 q.2 a b) ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsq_eq] at hsym
    linarith
  have h_cont_sum : ∀ {α ι : Type} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro α ι _ s f
    refine Finset.induction_on s (fun _ => by simpa using continuous_const) fun a t hat ih hf => ?_
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hFb_cont : Continuous (fun p : (Fin mb → ℝ) × (Fin nb → ℝ) => Fb p.1 p.2) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let hdiff_fn : (Fin mb → ℝ) × (Fin nb → ℝ) → ℝ := fun q =>
      Real.sqrt (mb : ℝ) * Real.sqrt (∑ a, ∑ b, (Ab q.1 q.2 a b - Ab p.1 p.2 a b) ^ 2)
    have hdiff_cont : Continuous hdiff_fn := by
      refine continuous_const.mul (Real.continuous_sqrt.comp ?_)
      refine h_cont_sum _ _ fun a _ => h_cont_sum _ _ fun b _ => ?_
      refine Continuous.pow (Continuous.sub ?_ continuous_const) 2
      exact ((Real.continuous_sqrt.comp (continuous_const.max ((continuous_apply a).comp continuous_fst))).mul
        (Real.continuous_sqrt.comp (continuous_const.max ((continuous_apply b).comp continuous_snd)))).mul continuous_const
    have hdiff_zero : hdiff_fn p = 0 := by simp [hdiff_fn]
    have hmem := Metric.continuous_iff.mp hdiff_cont p ε hε
    obtain ⟨δ, hδ, hball⟩ := hmem
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have h1 := hball q hq
    rw [Real.dist_eq, hdiff_zero, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hFb_lip q p) h1
  let Simp : (k : ℕ) → Set (Fin k → ℝ) := fun k => { ρ | (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = 1 }
  have hSimp_compact : ∀ k : ℕ, IsCompact (Simp k) := by
    intro k
    have hsub : Simp k ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
      intro ρ hρ i _
      have hnn : ∀ j, 0 ≤ ρ j := hρ.1
      have hsum : ∑ j, ρ j = 1 := hρ.2
      refine ⟨hnn i, ?_⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have hclosed : IsClosed (Simp k) := by
      have h1 : IsClosed { ρ : Fin k → ℝ | ∀ i, 0 ≤ ρ i } := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i : Fin k =>
          isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { ρ : Fin k → ℝ | ∑ i : Fin k, ρ i = 1 } :=
        isClosed_eq (h_cont_sum _ _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let Jplus : (Fin mb → ℝ) × (Fin nb → ℝ) → ℝ := fun p =>
    Fb p.1 p.2 + Λs * g (∑ a, ∑ b, p.1 a * p.2 b * Sb a b) +
      B₀ * (∑ a, p.1 a * Real.log (p.1 a / μ0X a) + ∑ b, p.2 b * Real.log (p.2 b / μ0Y b))
  have hJplus_cont : Continuous Jplus := by
    have hmul_log_div : ∀ c : ℝ, 0 < c → Continuous (fun x : ℝ => x * Real.log (x / c)) := by
      intro c hc
      have heq : (fun x : ℝ => x * Real.log (x / c)) = (fun x : ℝ => x * Real.log x - x * Real.log c) := by
        ext x
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.log_div hx hc.ne', mul_sub]
      rw [heq]
      exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
    have hE_cont : Continuous (fun p : (Fin mb → ℝ) × (Fin nb → ℝ) => ∑ a, ∑ b, p.1 a * p.2 b * Sb a b) :=
      h_cont_sum _ _ fun a _ => h_cont_sum _ _ fun b _ =>
        (((continuous_apply a).comp continuous_fst).mul ((continuous_apply b).comp continuous_snd)).mul continuous_const
    have hg_cont : Continuous g :=
      (continuous_const.mul (continuous_const.sub continuous_id)).sub
        (((continuous_const.sub continuous_id).pow 2).div_const 4)
    have hklX_cont : Continuous (fun p : (Fin mb → ℝ) × (Fin nb → ℝ) => ∑ a, p.1 a * Real.log (p.1 a / μ0X a)) :=
      h_cont_sum _ _ fun a _ => (hmul_log_div (μ0X a) (hμ0X_pos a)).comp ((continuous_apply a).comp continuous_fst)
    have hklY_cont : Continuous (fun p : (Fin mb → ℝ) × (Fin nb → ℝ) => ∑ b, p.2 b * Real.log (p.2 b / μ0Y b)) :=
      h_cont_sum _ _ fun b _ => (hmul_log_div (μ0Y b) (hμ0Y_pos b)).comp ((continuous_apply b).comp continuous_snd)
    exact (hFb_cont.add (continuous_const.mul (hg_cont.comp hE_cont))).add
      (continuous_const.mul (hklX_cont.add hklY_cont))
  have hprod_compact : IsCompact (Simp mb ×ˢ Simp nb) := (hSimp_compact mb).prod (hSimp_compact nb)
  have hμ0_mem : (μ0X, μ0Y) ∈ Simp mb ×ˢ Simp nb :=
    ⟨⟨fun a => (hμ0X_pos a).le, hμ0X_sum⟩, ⟨fun b => (hμ0Y_pos b).le, hμ0Y_sum⟩⟩
  obtain ⟨⟨μhatX, μhatY⟩, ⟨⟨hμhatX_nn, hμhatX_sum⟩, ⟨hμhatY_nn, hμhatY_sum⟩⟩, hJmin⟩ :=
    hprod_compact.exists_isMinOn ⟨(μ0X, μ0Y), hμ0_mem⟩ hJplus_cont.continuousOn
  have hJ_le_0 : Jplus (μhatX, μhatY) ≤ Jplus (μ0X, μ0Y) := hJmin hμ0_mem
  -- Bounds Fb μhat ≥ 1 and Fb μ0 ≤ sqrt (r + 2)
  have hFb_hat_ge1 : 1 ≤ Fb μhatX μhatY := by
    have hfrob1 : ∑ a, ∑ b, Ab μhatX μhatY a b ^ 2 = 1 := by
      have hterm : ∀ a b, Ab μhatX μhatY a b ^ 2 = μhatX a * μhatY b := fun a b => by
        simp only [Ab, Matrix.of_apply, max_eq_right (hμhatX_nn a), max_eq_right (hμhatY_nn b),
          mul_pow, Real.sq_sqrt (hμhatX_nn a), Real.sq_sqrt (hμhatY_nn b), hSb_sq a b, mul_one]
      simp_rw [hterm, ← Finset.mul_sum, hμhatY_sum, mul_one, hμhatX_sum]
    have hA_op : opLe1b (Ab μhatX μhatY) := by
      intro u v
      have h1 : (∑ a, ∑ b, u a * Ab μhatX μhatY a b * v b) ^ 2 ≤
          (∑ a, ∑ b, (u a * v b) ^ 2) * (∑ a, ∑ b, Ab μhatX μhatY a b ^ 2) := by
        have hrew : ∑ a, ∑ b, u a * Ab μhatX μhatY a b * v b =
            ∑ a, ∑ b, (u a * v b) * Ab μhatX μhatY a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        simpa [Fintype.sum_prod_type] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin mb × Fin nb))
            (fun x => u x.1 * v x.2) (fun x => Ab μhatX μhatY x.1 x.2))
      have h2 : ∑ a, ∑ b, (u a * v b) ^ 2 = (∑ a, u a ^ 2) * (∑ b, v b ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfrob1, mul_one, h2] at h1
      exact h1
    have hle := le_csSup (hFb_bdd μhatX μhatY) ⟨Ab μhatX μhatY, hA_op, by simp only [sq] at hfrob1; exact hfrob1.symm⟩
    exact hle
  have hFb_0_le : Fb μ0X μ0Y ≤ Real.sqrt ((r + 2 : ℕ) : ℝ) := by
    obtain ⟨_, _, _, _, hle⟩ := h_svd_dual μ0X μ0Y Sb hμ0X_pos hμ0X_sum hμ0Y_pos hμ0Y_sum hSb_sq hSb_rk
    have hA_eq : Ab μ0X μ0Y = Matrix.of fun a b => Real.sqrt (μ0X a) * Real.sqrt (μ0Y b) * Sb a b := by
      ext a b; simp [Ab, max_eq_right (hμ0X_pos a).le, max_eq_right (hμ0Y_pos b).le]
    simpa only [Fb, hA_eq] using hle
  let μ₀_hat : ℝ := ∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b * Sb a b
  have hμ₀_hat_abs : |μ₀_hat| ≤ 1 := by
    have hSb_abs : ∀ a b, |Sb a b| = 1 := fun a b => by
      have h := hSb_sq a b
      rw [← sq_abs] at h
      nlinarith [abs_nonneg (Sb a b)]
    calc |μ₀_hat| ≤ ∑ a : Fin mb, ∑ b : Fin nb, |μhatX a * μhatY b * Sb a b| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hμhatX_nn a), abs_of_nonneg (hμhatY_nn b), hSb_abs a b, mul_one]
      _ = 1 := by simp_rw [← Finset.mul_sum, hμhatY_sum, mul_one, hμhatX_sum]
  have ht₀_le1 : t₀ ≤ 1 := by
    have hSb_le1 : ∀ a b, Sb a b ≤ 1 := fun a b => by nlinarith [hSb_sq a b]
    calc t₀ ≤ ∑ a : Fin mb, ∑ b : Fin nb, μ0X a * μ0Y b :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            nlinarith [hSb_le1 a b, mul_pos (hμ0X_pos a) (hμ0Y_pos b)]
      _ = 1 := by simp_rw [← Finset.mul_sum, hμ0Y_sum, mul_one, hμ0X_sum]
  have hKL_0_zero : (∑ a, μ0X a * Real.log (μ0X a / μ0X a)) + (∑ b, μ0Y b * Real.log (μ0Y b / μ0Y b)) = 0 := by
    have h1 : ∀ a, μ0X a * Real.log (μ0X a / μ0X a) = 0 := fun a => by rw [div_self (hμ0X_pos a).ne', Real.log_one, mul_zero]
    have h2 : ∀ b, μ0Y b * Real.log (μ0Y b / μ0Y b) = 0 := fun b => by rw [div_self (hμ0Y_pos b).ne', Real.log_one, mul_zero]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
  have hKL_hat_nn : 0 ≤ (∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b)) := by
    exact add_nonneg (h_kl_nonneg μhatX μ0X hμhatX_nn hμhatX_sum hμ0X_pos hμ0X_sum)
      (h_kl_nonneg μhatY μ0Y hμhatY_nn hμhatY_sum hμ0Y_pos hμ0Y_sum)
  have hopt_ineq : 1 + Λs * g μ₀_hat +
      B₀ * ((∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b))) ≤
      Real.sqrt ((r + 2 : ℕ) : ℝ) + Λs * g t₀ := by
    have h0 : Jplus (μ0X, μ0Y) = Fb μ0X μ0Y + Λs * g t₀ := by
      simp only [Jplus, hKL_0_zero, mul_zero, add_zero, t₀]
    have h1 : Jplus (μhatX, μhatY) = Fb μhatX μhatY + Λs * g μ₀_hat +
        B₀ * ((∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b))) := rfl
    linarith only [hJ_le_0, hFb_hat_ge1, hFb_0_le, h0, h1]
  -- Step 3: Bias lower bound 3 * r^(-β) ≤ μ₀_hat and upper bound μ₀_hat ≤ 1 - 2 * r^(-2β)
  have hsqrt_r2_lt : Real.sqrt ((r + 2 : ℕ) : ℝ) < 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : ((r + 2 : ℕ) : ℝ) < 4 * (r : ℝ) := by
      push_cast; linarith only [show (1000 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1000]
    calc Real.sqrt ((r + 2 : ℕ) : ℝ) < Real.sqrt (4 * (r : ℝ)) := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h1
      _ = 2 * Real.sqrt (r : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hμ₀_ge : 3 * (r : ℝ) ^ (-β) ≤ μ₀_hat := by
    by_contra hlt; push Not at hlt
    have hg_diff : t₀ - μ₀_hat ≤ g μ₀_hat - g t₀ := by
      have h_id : g μ₀_hat - g t₀ = (t₀ - μ₀_hat) * ((6 + μ₀_hat + t₀) / 4) := by simp only [g]; ring
      rw [h_id]
      have hm1 : -1 ≤ μ₀_hat := (abs_le.mp hμ₀_hat_abs).1
      have ht0_nn : 0 ≤ t₀ := le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _)) ht₀_ge
      have hgt : μ₀_hat ≤ t₀ := by linarith only [hlt, ht₀_ge, Real.rpow_pos_of_pos hr_pos (-β)]
      nlinarith only [hm1, ht0_nn, hgt]
    have hgap : (r : ℝ) ^ (-β) < t₀ - μ₀_hat := by linarith only [hlt, ht₀_ge]
    have hprod : Λs * (r : ℝ) ^ (-β) = T * (r : ℝ) ^ (1 / 2 : ℝ) := by
      simp only [Λs, β]
      rw [hr_rpow_T, hr_rpow_T, hr_rpow_T, ← Real.rpow_add hT_pos]
      have : T * T ^ ((1000000 : ℝ) * (1 / 2 : ℝ)) = T ^ (1 + (1000000 : ℝ) * (1 / 2 : ℝ)) := by
        rw [Real.rpow_add hT_pos, Real.rpow_one]
      rw [this]; congr 1; norm_num
    have hbig : Real.sqrt ((r + 2 : ℕ) : ℝ) < Λs * (g μ₀_hat - g t₀) := by
      have h1 : Λs * (r : ℝ) ^ (-β) < Λs * (g μ₀_hat - g t₀) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hgap hg_diff) hΛs_pos
      have h2 : 2 * (r : ℝ) ^ (1 / 2 : ℝ) ≤ T * (r : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hT_ge]) (Real.rpow_nonneg hr_pos.le _)
      linarith only [hsqrt_r2_lt, hprod, h1, h2]
    have hBKL_nn : 0 ≤ B₀ * ((∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b))) :=
      mul_nonneg hB₀_pos.le hKL_hat_nn
    linarith only [hopt_ineq, hbig, hBKL_nn]
  have hKL_hat_bound : (∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b)) ≤
      1.76 * (r : ℝ) ^ ex := by
    have hg_mu_nn : 0 ≤ g μ₀_hat := by
      have h1 := (abs_le.mp hμ₀_hat_abs).1
      have h2 := (abs_le.mp hμ₀_hat_abs).2
      simp only [g]; nlinarith only [h1, h2]
    have hg_t0_le : g t₀ ≤ 7 / 4 := by
      have ht0_nn : 0 ≤ t₀ := le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _)) ht₀_ge
      simp only [g]; nlinarith only [ht0_nn, ht₀_le1]
    have hBKL : B₀ * ((∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b))) ≤
        Real.sqrt ((r + 2 : ℕ) : ℝ) + (7 / 4 : ℝ) * Λs := by
      nlinarith only [hopt_ineq, hg_mu_nn, hg_t0_le, hΛs_pos]
    have hΛ_div : Λs = B₀ * (r : ℝ) ^ ex := by
      simp only [Λs, B₀, ex]
      rw [← Real.rpow_add hr_pos]; congr 1; norm_num
    have hsqrt_div : Real.sqrt ((r + 2 : ℕ) : ℝ) ≤ 0.01 * B₀ * (r : ℝ) ^ ex := by
      have hrel : B₀ * (r : ℝ) ^ ex = T ^ (12 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hΛ_div]
        simp only [Λs]
        rw [hr_rpow_T, hr_rpow_T, ← Real.rpow_add hT_pos]; congr 1; norm_num
      have hT12 : (200 : ℝ) ≤ T ^ (12 : ℝ) := by
        have h1 : T ≤ T ^ (12 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 12)
        linarith only [hT_ge, h1]
      have h2 : 2 * (r : ℝ) ^ (1 / 2 : ℝ) ≤ 0.01 * (T ^ (12 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) := by
        have hnn : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr_pos.le _
        nlinarith only [hT12, hnn]
      linarith only [hsqrt_r2_lt, hrel, h2]
    have htot : B₀ * ((∑ a, μhatX a * Real.log (μhatX a / μ0X a)) + (∑ b, μhatY b * Real.log (μhatY b / μ0Y b))) ≤
        B₀ * (1.76 * (r : ℝ) ^ ex) := by
      rw [hΛ_div] at hBKL; linarith only [hBKL, hsqrt_div]
    exact le_of_mul_le_mul_left htot hB₀_pos
  have hμ₀_le : μ₀_hat ≤ 1 - 2 * (r : ℝ) ^ (-(11 / 500000 : ℝ)) := by
    by_contra hgt; push Not at hgt
    let M₀ : Matrix (Fin mb) (Fin nb) ℝ := Matrix.of fun a b => (1 - Sb a b) / 2
    have hM₀_bin : ∀ a b, M₀ a b = 0 ∨ M₀ a b = 1 := fun a b => by
      simp only [M₀, Matrix.of_apply]
      have h := hSb_sq a b
      have h1 : Sb a b = -1 ∨ Sb a b = 1 := by
        rcases sq_eq_one_iff.mp h with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl hneg
      rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
    have hM₀_rk : M₀.rank ≤ r + 3 := by
      have hEq : M₀ = (1 / 2 : ℝ) • (Matrix.of (fun (_ : Fin mb) (_ : Fin nb) => (1 : ℝ)) - Sb) := by
        ext a b; simp [M₀]; ring
      rw [hEq]
      have h1 := h_rank_smul_le (1 / 2 : ℝ) (Matrix.of (fun (_ : Fin mb) (_ : Fin nb) => (1 : ℝ)) - Sb)
      have h2 := h_rank_sub (Matrix.of fun (_ : Fin mb) (_ : Fin nb) => (1 : ℝ)) Sb
      have h3 := h_rank_ones mb nb
      omega
    let p₀ : ℝ := (r : ℝ) ^ (-(11 / 500000 : ℝ))
    have hp₀_pos : 0 < p₀ := Real.rpow_pos_of_pos hr_pos _
    have hp₀_le_eighth : p₀ ≤ 1 / 8 := by
      have h1 : (r : ℝ) ^ (11 / 500000 : ℝ) ≥ 8 := by
        rw [hr_rpow_T, show (1000000 : ℝ) * (11 / 500000 : ℝ) = 22 by norm_num]
        have h2 : T ≤ T ^ (22 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 22)
        linarith
      have hinv : p₀ = ((r : ℝ) ^ (11 / 500000 : ℝ))⁻¹ := by
        simp only [p₀]; rw [Real.rpow_neg hr_pos.le]
      rw [hinv, inv_le_comm₀ (Real.rpow_pos_of_pos hr_pos _) (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith
    have hM₀_mean : (∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b * M₀ a b) ≤ p₀ := by
      have heq : ∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b * M₀ a b = (1 - μ₀_hat) / 2 := by
        calc ∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b * M₀ a b
            = ∑ a : Fin mb, ∑ b : Fin nb, (μhatX a * μhatY b - μhatX a * μhatY b * Sb a b) / 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [M₀]; ring
          _ = (∑ a : Fin mb, ∑ b : Fin nb, (μhatX a * μhatY b - μhatX a * μhatY b * Sb a b)) / 2 := by
              simp_rw [← Finset.sum_div]
          _ = ((∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b) - μ₀_hat) / 2 := by
              simp_rw [Finset.sum_sub_distrib]; rfl
          _ = (1 - μ₀_hat) / 2 := by
              have hones : ∑ a : Fin mb, ∑ b : Fin nb, μhatX a * μhatY b = 1 := by
                simp_rw [← Finset.mul_sum, hμhatY_sum, mul_one, hμhatX_sum]
              rw [hones]
      linarith only [heq, hgt]
    have hD₀_nn : 0 ≤ 1.76 * (r : ℝ) ^ ex := mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _)
    obtain ⟨A, B, hAB0, hABgt⟩ :=
      h_kl_transfer hmb hnb (by omega : 1 ≤ r + 3) μ0X μ0Y hμ0X_pos hμ0X_sum hμ0Y_pos hμ0Y_sum
        μhatX μhatY hμhatX_nn hμhatX_sum hμhatY_nn hμhatY_sum (1.76 * (r : ℝ) ^ ex) hD₀_nn
        hKL_hat_bound M₀ hM₀_bin hM₀_rk p₀ hp₀_pos.le hp₀_le_eighth hM₀_mean
    have hAB_Sb1 : ∀ a ∈ A, ∀ b ∈ B, Sb a b = 1 := by
      intro a ha b hb
      have h := hAB0 a ha b hb
      simp only [M₀, Matrix.of_apply] at h; linarith only [h]
    have hlt := hno_Sb_rect A B 1 hAB_Sb1
    -- Show exp(-3.95 r^ex) ≤ (9/64) exp(-3.52 r^ex - 4 - 480 sqrt((r+3) p₀))
    have hsqrt_est : 480 * Real.sqrt (((r + 3 : ℕ) : ℝ) * p₀) ≤ 0.01 * (r : ℝ) ^ ex := by
      have hr3 : ((r + 3 : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by
        push_cast; linarith only [show (1000 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1000]
      have hprod : ((r + 3 : ℕ) : ℝ) * p₀ ≤ (2 * (r : ℝ) ^ (499989 / 1000000 : ℝ)) ^ 2 := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        have heq : (r : ℝ) * p₀ = (r : ℝ) ^ ((499989 / 1000000 : ℝ) * (2 : ℕ)) := by
          calc (r : ℝ) * p₀ = (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ (-(11 / 500000 : ℝ)) := by rw [Real.rpow_one]
            _ = (r : ℝ) ^ ((499989 / 1000000 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_add hr_pos]; congr 1; norm_num
        rw [← heq]
        exact le_trans (mul_le_mul_of_nonneg_right hr3 hp₀_pos.le) (le_of_eq (mul_assoc _ _ _))
      have hsq := Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg hr_pos.le _))] at hsq
      have hsplit : (r : ℝ) ^ (499989 / 1000000 : ℝ) = T⁻¹ * (r : ℝ) ^ ex := by
        rw [hr_rpow_T, hr_rpow_T, show T⁻¹ = T ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hT_pos]
        congr 1; norm_num [ex]
      have hTinv : T⁻¹ ≤ 1 / 100000 := by
        rw [inv_le_comm₀ hT_pos (by norm_num : (0 : ℝ) < 1 / 100000)]; linarith only [hT_ge]
      rw [hsplit] at hsq
      nlinarith only [hsq, hTinv, Real.rpow_nonneg hr_pos.le ex]
    have hrex_ge : (100000 : ℝ) ≤ (r : ℝ) ^ ex := by
      rw [hr_rpow_T ex, show (1000000 : ℝ) * ex = 499990 by norm_num [ex]]
      exact le_trans hT_ge (by simpa using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 : ℝ) ≤ 499990))
    have h964 : Real.exp (-3) ≤ 9 / 64 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2 : (7.3 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith only [he1]
      have he3 : (19 : ℝ) < Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [this]; nlinarith only [he1, he2]
      rw [Real.exp_neg]
      have hinv : (Real.exp 3)⁻¹ < 1 / 19 := by
        rw [inv_lt_comm₀ (Real.exp_pos 3) (by norm_num : (0 : ℝ) < 1 / 19)]; linarith only [he3]
      linarith only [hinv]
    have hcontra : Real.exp (-3.95 * (r : ℝ) ^ ex) ≤
        (9 / 64 : ℝ) * Real.exp (-2 * (1.76 * (r : ℝ) ^ ex) - 4 - 480 * Real.sqrt (((r + 3 : ℕ) : ℝ) * p₀)) := by
      calc Real.exp (-3.95 * (r : ℝ) ^ ex)
          ≤ Real.exp (-3 + (-2 * (1.76 * (r : ℝ) ^ ex) - 4 - 480 * Real.sqrt (((r + 3 : ℕ) : ℝ) * p₀))) := by
            apply Real.exp_le_exp.mpr; linarith only [hsqrt_est, hrex_ge]
        _ = Real.exp (-3) * Real.exp (-2 * (1.76 * (r : ℝ) ^ ex) - 4 - 480 * Real.sqrt (((r + 3 : ℕ) : ℝ) * p₀)) :=
            Real.exp_add _ _
        _ ≤ (9 / 64 : ℝ) * Real.exp (-2 * (1.76 * (r : ℝ) ^ ex) - 4 - 480 * Real.sqrt (((r + 3 : ℕ) : ℝ) * p₀)) :=
            mul_le_mul_of_nonneg_right h964 (Real.exp_pos _).le
    linarith only [hABgt, hlt, hcontra]
  -- Step 4: Restrict (μhatX, μhatY, Sb) to positive supports X* × Y* and derive variational condition for h₃
  clear h_neg_mul_log h_kl_nonneg h_rank_add h_rank_neg h_rank_sub h_rank_smul_le h_rank_ones h_kl_transfer hno_Sb_rect hFb_lip hFb_cont hSimp_compact hJplus_cont hprod_compact hμ0_mem hJ_le_0 hFb_hat_ge1 hFb_0_le hμ₀_hat_abs ht₀_le1 hKL_0_zero hKL_hat_nn hopt_ineq hsqrt_r2_lt hKL_hat_bound ht₀_ge
  let Xs : Finset (Fin mb) := Finset.univ.filter (fun a => 0 < μhatX a)
  let Ys : Finset (Fin nb) := Finset.univ.filter (fun b => 0 < μhatY b)
  have hXs_sum : ∑ a ∈ Xs, μhatX a = 1 := by
    rw [← hμhatX_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
      le_antisymm (by by_contra hp; push Not at hp; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)) (hμhatX_nn a)
  have hYs_sum : ∑ b ∈ Ys, μhatY b = 1 := by
    rw [← hμhatY_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
      le_antisymm (by by_contra hp; push Not at hp; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩)) (hμhatY_nn b)
  let ms : ℕ := Xs.card
  let ns : ℕ := Ys.card
  let eXs : Fin ms ≃ {a // a ∈ Xs} := Xs.equivFin.symm
  let eYs : Fin ns ≃ {b // b ∈ Ys} := Ys.equivFin.symm
  let μX : Fin ms → ℝ := fun i => μhatX (eXs i).1
  let μY : Fin ns → ℝ := fun j => μhatY (eYs j).1
  have hμX_pos : ∀ i, 0 < μX i := fun i => (Finset.mem_filter.mp (eXs i).2).2
  have hμY_pos : ∀ j, 0 < μY j := fun j => (Finset.mem_filter.mp (eYs j).2).2
  have hμX_sum : ∑ i : Fin ms, μX i = 1 := by
    rw [Equiv.sum_comp eXs (fun x : {a // a ∈ Xs} => μhatX x.1), Finset.sum_coe_sort Xs μhatX, hXs_sum]
  have hμY_sum : ∑ j : Fin ns, μY j = 1 := by
    rw [Equiv.sum_comp eYs (fun y : {b // b ∈ Ys} => μhatY y.1), Finset.sum_coe_sort Ys μhatY, hYs_sum]
  let S : Matrix (Fin ms) (Fin ns) ℝ := Sb.submatrix (fun i => (eXs i).1) (fun j => (eYs j).1)
  have hS_sq : ∀ i j, S i j ^ 2 = 1 := fun i j => hSb_sq (eXs i).1 (eYs j).1
  have hS_rk : S.rank ≤ r + 2 := le_trans (Matrix.rank_submatrix_le Sb _ _) hSb_rk
  -- Zero-extension maps from Fin ms → ℝ to Fin mb → ℝ and Fin ns → ℝ to Fin nb → ℝ
  let extX : (Fin ms → ℝ) → (Fin mb → ℝ) := fun ν a =>
    if ha : a ∈ Xs then ν (eXs.symm ⟨a, ha⟩) else 0
  let extY : (Fin ns → ℝ) → (Fin nb → ℝ) := fun ν b =>
    if hb : b ∈ Ys then ν (eYs.symm ⟨b, hb⟩) else 0
  have hextX_μ : extX μX = μhatX := by
    ext a
    simp only [extX, μX]
    by_cases ha : a ∈ Xs
    · simp [ha]
    · simp only [ha, dite_false]
      symm
      exact le_antisymm (by by_contra hp; push Not at hp; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)) (hμhatX_nn a)
  have hextY_μ : extY μY = μhatY := by
    ext b
    simp only [extY, μY]
    by_cases hb : b ∈ Ys
    · simp [hb]
    · simp only [hb, dite_false]
      symm
      exact le_antisymm (by by_contra hp; push Not at hp; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩)) (hμhatY_nn b)
  have hextX_sum : ∀ (ν : Fin ms → ℝ) (f : Fin mb → ℝ),
      ∑ a : Fin mb, extX ν a * f a = ∑ i : Fin ms, ν i * f (eXs i).1 := by
    intro ν f
    have h1 : ∑ a : Fin mb, extX ν a * f a = ∑ a ∈ Xs, extX ν a * f a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [extX, ha]
    rw [h1, ← Finset.sum_coe_sort Xs (fun a => extX ν a * f a), ← Equiv.sum_comp eXs]
    refine Finset.sum_congr rfl fun i _ => by simp [extX, (eXs i).2]
  have hextY_sum : ∀ (ν : Fin ns → ℝ) (f : Fin nb → ℝ),
      ∑ b : Fin nb, extY ν b * f b = ∑ j : Fin ns, ν j * f (eYs j).1 := by
    intro ν f
    have h1 : ∑ b : Fin nb, extY ν b * f b = ∑ b ∈ Ys, extY ν b * f b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by simp [extY, hb]
    rw [h1, ← Finset.sum_coe_sort Ys (fun b => extY ν b * f b), ← Equiv.sum_comp eYs]
    refine Finset.sum_congr rfl fun j _ => by simp [extY, (eYs j).2]
  have hextX_mem : ∀ ν : Fin ms → ℝ, (∀ i, 0 ≤ ν i) → (∑ i, ν i = 1) → extX ν ∈ Simp mb := by
    intro ν hnn hsum
    refine ⟨fun a => ?_, ?_⟩
    · simp only [extX]; split_ifs with ha
      · exact hnn _
      · exact le_rfl
    · have h1 := hextX_sum ν (fun _ => (1 : ℝ))
      simpa [hsum] using h1
  have hextY_mem : ∀ ν : Fin ns → ℝ, (∀ j, 0 ≤ ν j) → (∑ j, ν j = 1) → extY ν ∈ Simp nb := by
    intro ν hnn hsum
    refine ⟨fun b => ?_, ?_⟩
    · simp only [extY]; split_ifs with hb
      · exact hnn _
      · exact le_rfl
    · have h1 := hextY_sum ν (fun _ => (1 : ℝ))
      simpa [hsum] using h1
  have hext_E : ∀ (νX : Fin ms → ℝ) (νY : Fin ns → ℝ),
      ∑ a : Fin mb, ∑ b : Fin nb, extX νX a * extY νY b * Sb a b = dotProduct νX (S.mulVec νY) := by
    intro νX νY
    have hinner : ∀ a : Fin mb, ∑ b : Fin nb, extX νX a * extY νY b * Sb a b =
        extX νX a * ∑ j : Fin ns, νY j * Sb a (eYs j).1 := by
      intro a
      calc ∑ b : Fin nb, extX νX a * extY νY b * Sb a b
          = extX νX a * ∑ b : Fin nb, extY νY b * Sb a b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = extX νX a * ∑ j : Fin ns, νY j * Sb a (eYs j).1 := by rw [hextY_sum]
    simp_rw [hinner]
    rw [hextX_sum νX (fun a => ∑ j : Fin ns, νY j * Sb a (eYs j).1)]
    simp only [dotProduct, Matrix.mulVec, S, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hμ₀_eq : dotProduct μX (S.mulVec μY) = μ₀_hat := by
    rw [← hext_E μX μY, hextX_μ, hextY_μ]
  -- Obtain SVD factorization (U₀, V₀) on X* × Y* attaining Fb μhatX μhatY
  obtain ⟨U₀, V₀, hU₀V₀, hEn₀_eq_Fsub, _⟩ :=
    h_svd_dual μX μY S hμX_pos hμX_sum hμY_pos hμY_sum hS_sq hS_rk
  have hFb_ext_le_en : ∀ (νX : Fin ms → ℝ) (νY : Fin ns → ℝ),
      (∀ i, 0 ≤ νX i) → (∀ j, 0 ≤ νY j) →
      ∀ (U : Matrix (Fin ms) (Fin (r + 2)) ℝ) (V : Matrix (Fin (r + 2)) (Fin ns) ℝ),
        U * V = S →
        Fb (extX νX) (extY νY) ≤
          (dotProduct νX (U * U.transpose).diag + dotProduct νY (V.transpose * V).diag) / 2 := by
    intro νX νY hνX_nn hνY_nn U V hUV
    refine csSup_le (hFb_ne _ _) ?_
    rintro t ⟨W, hW, rfl⟩
    let Wsub : Matrix (Fin ms) (Fin ns) ℝ := W.submatrix (fun i => (eXs i).1) (fun j => (eYs j).1)
    have hWsub_op : ∀ (u : Fin ms → ℝ) (v : Fin ns → ℝ),
        (∑ i, ∑ j, u i * Wsub i j * v j) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ j, v j ^ 2) := by
      intro u v
      have hL : ∑ a : Fin mb, ∑ b : Fin nb, extX u a * W a b * extY v b =
          ∑ i, ∑ j, u i * Wsub i j * v j := by
        have h1 : ∀ a, ∑ b : Fin nb, extX u a * W a b * extY v b =
            extX u a * ∑ j : Fin ns, v j * W a (eYs j).1 := fun a => by
          calc ∑ b, extX u a * W a b * extY v b
              = extX u a * ∑ b, extY v b * W a b := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            _ = extX u a * ∑ j, v j * W a (eYs j).1 := by rw [hextY_sum]
        simp_rw [h1]
        rw [hextX_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Wsub]; ring
      have hRu : ∑ a : Fin mb, extX u a ^ 2 = ∑ i : Fin ms, u i ^ 2 := by
        have h1 : ∀ a, extX u a ^ 2 = extX (fun i => u i ^ 2) a * 1 := fun a => by
          simp only [extX]; split_ifs <;> simp
        simp_rw [h1]; rw [hextX_sum (fun i => u i ^ 2) (fun _ => (1 : ℝ))]; simp
      have hRv : ∑ b : Fin nb, extY v b ^ 2 = ∑ j : Fin ns, v j ^ 2 := by
        have h1 : ∀ b, extY v b ^ 2 = extY (fun j => v j ^ 2) b * 1 := fun b => by
          simp only [extY]; split_ifs <;> simp
        simp_rw [h1]; rw [hextY_sum (fun j => v j ^ 2) (fun _ => (1 : ℝ))]; simp
      rw [← hL, ← hRu, ← hRv]
      exact hW (extX u) (extY v)
    have hsum_sub : ∑ a : Fin mb, ∑ b : Fin nb, W a b * Ab (extX νX) (extY νY) a b =
        ∑ i : Fin ms, ∑ j : Fin ns, Wsub i j * (Real.sqrt (νX i) * Real.sqrt (νY j) * S i j) := by
      have hinner : ∀ a : Fin mb, ∑ b : Fin nb, W a b * Ab (extX νX) (extY νY) a b =
          Real.sqrt (max 0 (extX νX a)) * ∑ j : Fin ns, Real.sqrt (νY j) * (W a (eYs j).1 * Sb a (eYs j).1) := by
        intro a
        have h1 : ∑ b : Fin nb, W a b * Ab (extX νX) (extY νY) a b =
            Real.sqrt (max 0 (extX νX a)) * ∑ b : Fin nb, Real.sqrt (max 0 (extY νY b)) * (W a b * Sb a b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp [Ab]; ring
        rw [h1]; congr 1
        have h2 : ∀ b : Fin nb, Real.sqrt (max 0 (extY νY b)) = extY (fun j => Real.sqrt (νY j)) b := fun b => by
          simp only [extY]; split_ifs with hb
          · rw [max_eq_right (hνY_nn _)]
          · simp
        simp_rw [h2]; exact hextY_sum (fun j => Real.sqrt (νY j)) (fun b => W a b * Sb a b)
      simp_rw [hinner]
      have h2 : ∀ a : Fin mb, Real.sqrt (max 0 (extX νX a)) = extX (fun i => Real.sqrt (νX i)) a := fun a => by
        simp only [extX]; split_ifs with ha
        · rw [max_eq_right (hνX_nn _)]
        · simp
      simp_rw [h2]
      rw [hextX_sum (fun i => Real.sqrt (νX i)) (fun a => ∑ j : Fin ns, Real.sqrt (νY j) * (W a (eYs j).1 * Sb a (eYs j).1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Wsub, S]; ring
    rw [hsum_sub]
    have hM_fac : ∀ i j, Real.sqrt (νX i) * Real.sqrt (νY j) * S i j =
        ∑ k : Fin (r + 2), (Real.sqrt (νX i) * U i k) * (Real.sqrt (νY j) * V k j) := by
      intro i j
      have h := congrFun (congrFun hUV i) j
      rw [Matrix.mul_apply] at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∑ i : Fin ms, ∑ j : Fin ns, Wsub i j * (Real.sqrt (νX i) * Real.sqrt (νY j) * S i j) =
        ∑ k : Fin (r + 2), ∑ i : Fin ms, ∑ j : Fin ns,
          (Real.sqrt (νX i) * U i k) * Wsub i j * (Real.sqrt (νY j) * V k j) := by
      simp_rw [hM_fac, Finset.mul_sum]
      have h1 : ∀ i, ∑ j : Fin ns, ∑ k : Fin (r + 2),
          Wsub i j * (Real.sqrt (νX i) * U i k * (Real.sqrt (νY j) * V k j)) =
          ∑ k : Fin (r + 2), ∑ j : Fin ns, (Real.sqrt (νX i) * U i k) * Wsub i j * (Real.sqrt (νY j) * V k j) :=
        fun i => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
    rw [hsplit]
    have hle_k : ∀ k : Fin (r + 2),
        (∑ i : Fin ms, ∑ j : Fin ns, (Real.sqrt (νX i) * U i k) * Wsub i j * (Real.sqrt (νY j) * V k j)) ≤
        (∑ i : Fin ms, νX i * U i k ^ 2 + ∑ j : Fin ns, νY j * V k j ^ 2) / 2 := by
      intro k
      have h := hWsub_op (fun i => Real.sqrt (νX i) * U i k) (fun j => Real.sqrt (νY j) * V k j)
      have hA : ∑ i : Fin ms, (Real.sqrt (νX i) * U i k) ^ 2 = ∑ i : Fin ms, νX i * U i k ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hνX_nn i)]
      have hB : ∑ j : Fin ns, (Real.sqrt (νY j) * V k j) ^ 2 = ∑ j : Fin ns, νY j * V k j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hνY_nn j)]
      rw [hA, hB] at h
      have hAnn : 0 ≤ ∑ i : Fin ms, νX i * U i k ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hνX_nn i) (sq_nonneg _)
      have hBnn : 0 ≤ ∑ j : Fin ns, νY j * V k j ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (hνY_nn j) (sq_nonneg _)
      nlinarith [sq_nonneg ((∑ i : Fin ms, νX i * U i k ^ 2) - (∑ j : Fin ns, νY j * V k j ^ 2)),
        sq_nonneg ((∑ i : Fin ms, ∑ j : Fin ns, (Real.sqrt (νX i) * U i k) * Wsub i j * (Real.sqrt (νY j) * V k j)) -
          (∑ i : Fin ms, νX i * U i k ^ 2 + ∑ j : Fin ns, νY j * V k j ^ 2) / 2)]
    have hsum_k := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hle_k k)
    have hRHS : (∑ k : Fin (r + 2), (∑ i : Fin ms, νX i * U i k ^ 2 + ∑ j : Fin ns, νY j * V k j ^ 2) / 2) =
        (dotProduct νX (U * U.transpose).diag + dotProduct νY (V.transpose * V).diag) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      congr 1; congr 1
      · simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · simp only [dotProduct, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    linarith
  have hFb_hat_eq_en₀ : Fb μhatX μhatY =
      (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 := by
    have hle : Fb μhatX μhatY ≤
        (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 := by
      rw [← hextX_μ, ← hextY_μ]
      exact hFb_ext_le_en μX μY (fun i => (hμX_pos i).le) (fun j => (hμY_pos j).le) U₀ V₀ hU₀V₀
    have hge : (dotProduct μX (U₀ * U₀.transpose).diag + dotProduct μY (V₀.transpose * V₀).diag) / 2 ≤
        Fb μhatX μhatY := by
      rw [hEn₀_eq_Fsub]
      refine csSup_le ⟨0, 0, fun u v => by simp; exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), by simp⟩ ?_
      rintro t ⟨W, hW, rfl⟩
      let Wext : Matrix (Fin mb) (Fin nb) ℝ := Matrix.of fun a b =>
        if ha : a ∈ Xs then if hb : b ∈ Ys then W (eXs.symm ⟨a, ha⟩) (eYs.symm ⟨b, hb⟩) else 0 else 0
      have hWext_op : opLe1b Wext := by
        intro u v
        have hL : ∑ a : Fin mb, ∑ b : Fin nb, u a * Wext a b * v b =
            ∑ i : Fin ms, ∑ j : Fin ns, u (eXs i).1 * W i j * v (eYs j).1 := by
          have h1 : ∑ a : Fin mb, ∑ b : Fin nb, u a * Wext a b * v b =
              ∑ a ∈ Xs, ∑ b ∈ Ys, u a * Wext a b * v b := by
            have hinner : ∀ a ∈ Xs, ∑ b : Fin nb, u a * Wext a b * v b = ∑ b ∈ Ys, u a * Wext a b * v b := by
              intro a ha; symm
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by simp [Wext, ha, hb]
            calc ∑ a : Fin mb, ∑ b : Fin nb, u a * Wext a b * v b
                = ∑ a ∈ Xs, ∑ b : Fin nb, u a * Wext a b * v b := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [Wext, ha]
              _ = ∑ a ∈ Xs, ∑ b ∈ Ys, u a * Wext a b * v b := Finset.sum_congr rfl hinner
          rw [h1, ← Finset.sum_coe_sort Xs (fun a => ∑ b ∈ Ys, u a * Wext a b * v b), ← Equiv.sum_comp eXs]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_coe_sort Ys (fun b => u (eXs i).1 * Wext (eXs i).1 b * v b), ← Equiv.sum_comp eYs]
          refine Finset.sum_congr rfl fun j _ => by simp [Wext, (eXs i).2, (eYs j).2]
        rw [hL]
        have hu : ∑ i : Fin ms, u (eXs i).1 ^ 2 ≤ ∑ a : Fin mb, u a ^ 2 := by
          rw [Equiv.sum_comp eXs (fun x : {a // a ∈ Xs} => u x.1 ^ 2), Finset.sum_coe_sort Xs (fun a => u a ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
        have hv : ∑ j : Fin ns, v (eYs j).1 ^ 2 ≤ ∑ b : Fin nb, v b ^ 2 := by
          rw [Equiv.sum_comp eYs (fun y : {b // b ∈ Ys} => v y.1 ^ 2), Finset.sum_coe_sort Ys (fun b => v b ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun b => sq_nonneg _
        exact le_trans (hW (fun i => u (eXs i).1) (fun j => v (eYs j).1))
          (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hWext_val : ∑ a : Fin mb, ∑ b : Fin nb, Wext a b * Ab μhatX μhatY a b =
          ∑ i : Fin ms, ∑ j : Fin ns, W i j * (Real.sqrt (μX i) * Real.sqrt (μY j) * S i j) := by
        have h1 : ∑ a : Fin mb, ∑ b : Fin nb, Wext a b * Ab μhatX μhatY a b =
            ∑ a ∈ Xs, ∑ b ∈ Ys, Wext a b * Ab μhatX μhatY a b := by
          have hinner : ∀ a ∈ Xs, ∑ b : Fin nb, Wext a b * Ab μhatX μhatY a b = ∑ b ∈ Ys, Wext a b * Ab μhatX μhatY a b := by
            intro a ha; symm
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by simp [Wext, ha, hb]
          calc ∑ a : Fin mb, ∑ b : Fin nb, Wext a b * Ab μhatX μhatY a b
              = ∑ a ∈ Xs, ∑ b : Fin nb, Wext a b * Ab μhatX μhatY a b := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [Wext, ha]
            _ = ∑ a ∈ Xs, ∑ b ∈ Ys, Wext a b * Ab μhatX μhatY a b := Finset.sum_congr rfl hinner
        rw [h1, ← Finset.sum_coe_sort Xs (fun a => ∑ b ∈ Ys, Wext a b * Ab μhatX μhatY a b), ← Equiv.sum_comp eXs]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort Ys (fun b => Wext (eXs i).1 b * Ab μhatX μhatY (eXs i).1 b), ← Equiv.sum_comp eYs]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Wext, Ab, Matrix.of_apply, (eXs i).2, (eYs j).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [max_eq_right (hμX_pos i).le, max_eq_right (hμY_pos j).le]; rfl
      exact le_csSup (hFb_bdd μhatX μhatY) ⟨Wext, hWext_op, hWext_val.symm⟩
    exact le_antisymm hle hge
  -- First-order stationarity on X* and Y* via 1D scalar differentiation of the linear-energy upper bound
  clear h_svd_dual
  let ℓX : Fin ms → ℝ := (U₀ * U₀.transpose).diag
  let ℓY : Fin ns → ℝ := (V₀.transpose * V₀).diag
  let μ0X' : Fin ms → ℝ := fun i => μ0X (eXs i).1
  let μ0Y' : Fin ns → ℝ := fun j => μ0Y (eYs j).1
  have hμ0X'_pos : ∀ i, 0 < μ0X' i := fun i => hμ0X_pos _
  have hμ0Y'_pos : ∀ j, 0 < μ0Y' j := fun j => hμ0Y_pos _
  have hK_ext : ∀ (p : Fin ms → ℝ),
      ∑ a, extX p a * Real.log (extX p a / μ0X a) = ∑ i, p i * Real.log (p i / μ0X' i) := by
    intro p
    have h2 : ∑ a, extX p a * Real.log (extX p a / μ0X a) = ∑ a ∈ Xs, extX p a * Real.log (extX p a / μ0X a) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [extX, ha]
    rw [h2, ← Finset.sum_coe_sort Xs (fun a => extX p a * Real.log (extX p a / μ0X a)), ← Equiv.sum_comp eXs]
    refine Finset.sum_congr rfl fun i _ => by simp [extX, μ0X', (eXs i).2]
  have hK_extY : ∀ (q : Fin ns → ℝ),
      ∑ b, extY q b * Real.log (extY q b / μ0Y b) = ∑ j, q j * Real.log (q j / μ0Y' j) := by
    intro q
    have h2 : ∑ b, extY q b * Real.log (extY q b / μ0Y b) = ∑ b ∈ Ys, extY q b * Real.log (extY q b / μ0Y b) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by simp [extY, hb]
    rw [h2, ← Finset.sum_coe_sort Ys (fun b => extY q b * Real.log (extY q b / μ0Y b)), ← Equiv.sum_comp eYs]
    refine Finset.sum_congr rfl fun j _ => by simp [extY, μ0Y', (eYs j).2]
  have hstatX : ∀ (νX : Fin ms → ℝ), (∀ i, 0 ≤ νX i) → (∑ i, νX i = 1) →
      B₀ * (∑ i, νX i * Real.log (νX i / μ0X' i) - ∑ i, μX i * Real.log (μX i / μ0X' i)) =
        B₀ * (∑ i, νX i * Real.log (νX i / μX i)) -
        (dotProduct νX ℓX - dotProduct μX ℓX) / 2 +
        Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) * (dotProduct νX (S.mulVec μY) - dotProduct μX (S.mulVec μY)) := by
    intro νX hνX_nn hνX_sum
    let rX : Fin ms → ℝ := S.mulVec μY
    let μ₀ : ℝ := dotProduct μX rX
    let φ : ℝ → ℝ := fun t =>
      (∑ i, ((1 - t) * μX i + t * νX i) * ℓX i + dotProduct μY ℓY) / 2 +
      Λs * g (∑ i, ((1 - t) * μX i + t * νX i) * rX i) +
      B₀ * (∑ i, ((1 - t) * μX i + t * νX i) * Real.log (((1 - t) * μX i + t * νX i) / μ0X' i) +
        ∑ j, μY j * Real.log (μY j / μ0Y' j))
    have hlocal_min : IsLocalMin φ 0 := by
      have hopen : ∀ i : Fin ms, ∀ᶠ t : ℝ in nhds (0 : ℝ), 0 ≤ (1 - t) * μX i + t * νX i := by
        intro i
        have hcont : Continuous (fun t : ℝ => (1 - t) * μX i + t * νX i) :=
          ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
        have hpos0 : (0 : ℝ) < (1 - 0) * μX i + 0 * νX i := by simpa using hμX_pos i
        exact (hcont.continuousAt.eventually (Ioi_mem_nhds hpos0)).mono fun t ht => ht.le
      have hall : ∀ᶠ t : ℝ in nhds (0 : ℝ), ∀ i : Fin ms, 0 ≤ (1 - t) * μX i + t * νX i :=
        Filter.eventually_all.mpr hopen
      refine hall.mono fun t ht => ?_
      let ρt : Fin ms → ℝ := fun i => (1 - t) * μX i + t * νX i
      have hρt_sum : ∑ i : Fin ms, ρt i = 1 := by
        simp only [ρt, Finset.sum_add_distrib, ← Finset.mul_sum, hμX_sum, hνX_sum]; ring
      have hJle : Jplus (μhatX, μhatY) ≤ Jplus (extX ρt, extY μY) :=
        hJmin ⟨hextX_mem ρt ht hρt_sum, hextY_mem μY (fun j => (hμY_pos j).le) hμY_sum⟩
      have hφ0 : φ 0 = Jplus (μhatX, μhatY) := by
        simp only [φ, Jplus, sub_zero, one_mul, zero_mul, add_zero, hFb_hat_eq_en₀]
        have hE0 : ∑ a, ∑ b, μhatX a * μhatY b * Sb a b = ∑ i, μX i * rX i := by
          rw [← hextX_μ, ← hextY_μ, hext_E]; rfl
        have hK0X : ∑ a, μhatX a * Real.log (μhatX a / μ0X a) = ∑ i, μX i * Real.log (μX i / μ0X' i) := by
          rw [← hextX_μ]; exact hK_ext μX
        have hK0Y : ∑ b, μhatY b * Real.log (μhatY b / μ0Y b) = ∑ j, μY j * Real.log (μY j / μ0Y' j) := by
          rw [← hextY_μ]; exact hK_extY μY
        rw [hE0, hK0X, hK0Y]; rfl
      have hJt_le : Jplus (extX ρt, extY μY) ≤ φ t := by
        have hF_le : Fb (extX ρt) (extY μY) ≤ (∑ i, ρt i * ℓX i + dotProduct μY ℓY) / 2 :=
          hFb_ext_le_en ρt μY ht (fun j => (hμY_pos j).le) U₀ V₀ hU₀V₀
        have hEt : ∑ a, ∑ b, extX ρt a * extY μY b * Sb a b = ∑ i, ρt i * rX i := by
          rw [hext_E]; rfl
        have hKtX := hK_ext ρt
        have hKtY := hK_extY μY
        simp only [Jplus, φ, hEt, hKtX, hKtY, ρt] at hF_le ⊢
        linarith only [hF_le]
      linarith only [hφ0, hJle, hJt_le]
    have hderiv : HasDerivAt φ
        ((∑ i, (νX i - μX i) * ℓX i) / 2 +
          Λs * (-(3 + μ₀) / 2 * (∑ i, (νX i - μX i) * rX i)) +
          B₀ * (∑ i, (νX i - μX i) * (Real.log (μX i / μ0X' i) + 1))) 0 := by
      have ha_deriv : ∀ i : Fin ms, HasDerivAt (fun t : ℝ => (1 - t) * μX i + t * νX i) (νX i - μX i) 0 := by
        intro i
        have h1 : (fun t : ℝ => (1 - t) * μX i + t * νX i) = fun t => μX i + t * (νX i - μX i) := by ext t; ring
        rw [h1]
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (νX i - μX i)).const_add (μX i)
      have hd1 : HasDerivAt (fun t : ℝ => (∑ i, ((1 - t) * μX i + t * νX i) * ℓX i + dotProduct μY ℓY) / 2)
          ((∑ i, (νX i - μX i) * ℓX i) / 2) 0 := by
        have hs : HasDerivAt (fun t : ℝ => ∑ i : Fin ms, ((1 - t) * μX i + t * νX i) * ℓX i)
            (∑ i : Fin ms, (νX i - μX i) * ℓX i) 0 :=
          HasDerivAt.fun_sum fun i _ => (ha_deriv i).mul_const (ℓX i)
        simpa using (hs.add_const (dotProduct μY ℓY)).div_const 2
      have hd2 : HasDerivAt (fun t : ℝ => Λs * g (∑ i, ((1 - t) * μX i + t * νX i) * rX i))
          (Λs * (-(3 + μ₀) / 2 * (∑ i, (νX i - μX i) * rX i))) 0 := by
        have hs : HasDerivAt (fun t : ℝ => ∑ i : Fin ms, ((1 - t) * μX i + t * νX i) * rX i)
            (∑ i : Fin ms, (νX i - μX i) * rX i) 0 :=
          HasDerivAt.fun_sum fun i _ => (ha_deriv i).mul_const (rX i)
        have hs0 : (∑ i : Fin ms, ((1 - (0 : ℝ)) * μX i + 0 * νX i) * rX i) = μ₀ := by
          simp [μ₀, dotProduct]
        have h1 := (hs.const_sub (1 : ℝ)).const_mul (2 : ℝ)
        have h2 := ((hs.const_sub (1 : ℝ)).fun_pow 2).div_const (4 : ℝ)
        have hsub := (h1.fun_sub h2).const_mul Λs
        convert hsub using 1
        rw [hs0]; push_cast; ring
      have hd3 : HasDerivAt (fun t : ℝ => B₀ * (∑ i, ((1 - t) * μX i + t * νX i) *
            Real.log (((1 - t) * μX i + t * νX i) / μ0X' i) + ∑ j, μY j * Real.log (μY j / μ0Y' j)))
          (B₀ * (∑ i, (νX i - μX i) * (Real.log (μX i / μ0X' i) + 1))) 0 := by
        have hterm : ∀ i : Fin ms, HasDerivAt
            (fun t : ℝ => ((1 - t) * μX i + t * νX i) * Real.log (((1 - t) * μX i + t * νX i) / μ0X' i))
            ((νX i - μX i) * (Real.log (μX i / μ0X' i) + 1)) 0 := by
          intro i
          have hdiv : HasDerivAt (fun t : ℝ => ((1 - t) * μX i + t * νX i) / μ0X' i) ((νX i - μX i) / μ0X' i) 0 :=
            (ha_deriv i).div_const (μ0X' i)
          have hne0 : ((1 - (0 : ℝ)) * μX i + 0 * νX i) / μ0X' i ≠ 0 := by
            simpa using (div_pos (hμX_pos i) (hμ0X'_pos i)).ne'
          have hlog := hdiv.log hne0
          have hmul := (ha_deriv i).fun_mul hlog
          convert hmul using 1
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          have hμne : μX i ≠ 0 := (hμX_pos i).ne'
          have h0ne : μ0X' i ≠ 0 := (hμ0X'_pos i).ne'
          rw [div_div_div_cancel_right₀ h0ne, mul_div_cancel₀ _ hμne]
          ring
        have hs := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
        simpa using (hs.add_const (∑ j, μY j * Real.log (μY j / μ0Y' j))).const_mul B₀
      exact (hd1.fun_add hd2).fun_add hd3
    have hzero := hlocal_min.hasDerivAt_eq_zero hderiv
    have hsum_diff0 : ∑ i : Fin ms, (νX i - μX i) = 0 := by
      rw [Finset.sum_sub_distrib, hνX_sum, hμX_sum, sub_self]
    have hlog_split : ∑ i : Fin ms, (νX i - μX i) * (Real.log (μX i / μ0X' i) + 1) =
        ∑ i : Fin ms, (νX i - μX i) * Real.log (μX i / μ0X' i) := by
      have : ∀ i, (νX i - μX i) * (Real.log (μX i / μ0X' i) + 1) =
          (νX i - μX i) * Real.log (μX i / μ0X' i) + (νX i - μX i) := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, hsum_diff0, add_zero]
    have hkl_id : ∑ i : Fin ms, νX i * Real.log (νX i / μ0X' i) - ∑ i : Fin ms, μX i * Real.log (μX i / μ0X' i) =
        ∑ i : Fin ms, νX i * Real.log (νX i / μX i) + ∑ i : Fin ms, (νX i - μX i) * Real.log (μX i / μ0X' i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_lt_of_le (hνX_nn i) with h0 | hpos
      · rw [← h0]; simp
      · have hlg : Real.log (νX i / μ0X' i) = Real.log (νX i / μX i) + Real.log (μX i / μ0X' i) := by
          rw [← Real.log_mul (div_pos hpos (hμX_pos i)).ne' (div_pos (hμX_pos i) (hμ0X'_pos i)).ne']
          congr 1; rw [div_mul_div_cancel₀ (hμX_pos i).ne']
        rw [hlg]; ring
    have hdot_ℓ : ∑ i : Fin ms, (νX i - μX i) * ℓX i = dotProduct νX ℓX - dotProduct μX ℓX := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdot_r : ∑ i : Fin ms, (νX i - μX i) * rX i = dotProduct νX rX - μ₀ := by
      simp only [μ₀, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlog_split, hdot_ℓ, hdot_r] at hzero
    have hzero' : (dotProduct νX ℓX - dotProduct μX ℓX) / 2 -
        Λs * ((3 + μ₀) / 2) * (dotProduct νX rX - μ₀) +
        B₀ * ∑ i, (νX i - μX i) * Real.log (μX i / μ0X' i) = 0 := by
      rw [← hzero]; ring
    rw [hkl_id, mul_add]
    linarith only [hzero']
  have hstatY : ∀ (νY : Fin ns → ℝ), (∀ j, 0 ≤ νY j) → (∑ j, νY j = 1) →
      B₀ * (∑ j, νY j * Real.log (νY j / μ0Y' j) - ∑ j, μY j * Real.log (μY j / μ0Y' j)) =
        B₀ * (∑ j, νY j * Real.log (νY j / μY j)) -
        (dotProduct νY ℓY - dotProduct μY ℓY) / 2 +
        Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) * (dotProduct (S.vecMul μX) νY - dotProduct μX (S.mulVec μY)) := by
    intro νY hνY_nn hνY_sum
    let cY : Fin ns → ℝ := S.vecMul μX
    have hμ₀_cY : dotProduct cY μY = dotProduct μX (S.mulVec μY) := by
      simp only [cY, dotProduct, Matrix.vecMul, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    let μ₀ : ℝ := dotProduct μX (S.mulVec μY)
    let φ : ℝ → ℝ := fun t =>
      (dotProduct μX ℓX + ∑ j, ((1 - t) * μY j + t * νY j) * ℓY j) / 2 +
      Λs * g (∑ j, ((1 - t) * μY j + t * νY j) * cY j) +
      B₀ * (∑ i, μX i * Real.log (μX i / μ0X' i) +
        ∑ j, ((1 - t) * μY j + t * νY j) * Real.log (((1 - t) * μY j + t * νY j) / μ0Y' j))
    have hlocal_min : IsLocalMin φ 0 := by
      have hopen : ∀ j : Fin ns, ∀ᶠ t : ℝ in nhds (0 : ℝ), 0 ≤ (1 - t) * μY j + t * νY j := by
        intro j
        have hcont : Continuous (fun t : ℝ => (1 - t) * μY j + t * νY j) :=
          ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
        have hpos0 : (0 : ℝ) < (1 - 0) * μY j + 0 * νY j := by simpa using hμY_pos j
        exact (hcont.continuousAt.eventually (Ioi_mem_nhds hpos0)).mono fun t ht => ht.le
      have hall : ∀ᶠ t : ℝ in nhds (0 : ℝ), ∀ j : Fin ns, 0 ≤ (1 - t) * μY j + t * νY j :=
        Filter.eventually_all.mpr hopen
      refine hall.mono fun t ht => ?_
      let ρt : Fin ns → ℝ := fun j => (1 - t) * μY j + t * νY j
      have hρt_sum : ∑ j : Fin ns, ρt j = 1 := by
        simp only [ρt, Finset.sum_add_distrib, ← Finset.mul_sum, hμY_sum, hνY_sum]; ring
      have hJle : Jplus (μhatX, μhatY) ≤ Jplus (extX μX, extY ρt) :=
        hJmin ⟨hextX_mem μX (fun i => (hμX_pos i).le) hμX_sum, hextY_mem ρt ht hρt_sum⟩
      have hE_cY : ∀ ν : Fin ns → ℝ, dotProduct μX (S.mulVec ν) = ∑ j, ν j * cY j := by
        intro ν
        simp only [cY, dotProduct, Matrix.vecMul, Matrix.mulVec]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hφ0 : φ 0 = Jplus (μhatX, μhatY) := by
        simp only [φ, Jplus, sub_zero, one_mul, zero_mul, add_zero, hFb_hat_eq_en₀]
        have hE0 : ∑ a, ∑ b, μhatX a * μhatY b * Sb a b = ∑ j, μY j * cY j := by
          rw [← hextX_μ, ← hextY_μ, hext_E, hE_cY]
        have hK0X : ∑ a, μhatX a * Real.log (μhatX a / μ0X a) = ∑ i, μX i * Real.log (μX i / μ0X' i) := by
          rw [← hextX_μ]; exact hK_ext μX
        have hK0Y : ∑ b, μhatY b * Real.log (μhatY b / μ0Y b) = ∑ j, μY j * Real.log (μY j / μ0Y' j) := by
          rw [← hextY_μ]; exact hK_extY μY
        rw [hE0, hK0X, hK0Y]; rfl
      have hJt_le : Jplus (extX μX, extY ρt) ≤ φ t := by
        have hF_le : Fb (extX μX) (extY ρt) ≤ (dotProduct μX ℓX + ∑ j, ρt j * ℓY j) / 2 :=
          hFb_ext_le_en μX ρt (fun i => (hμX_pos i).le) ht U₀ V₀ hU₀V₀
        have hEt : ∑ a, ∑ b, extX μX a * extY ρt b * Sb a b = ∑ j, ρt j * cY j := by
          rw [hext_E, hE_cY]
        have hKtX := hK_ext μX
        have hKtY := hK_extY ρt
        simp only [Jplus, φ, hEt, hKtX, hKtY, ρt] at hF_le ⊢
        linarith only [hF_le]
      linarith only [hφ0, hJle, hJt_le]
    have hderiv : HasDerivAt φ
        ((∑ j, (νY j - μY j) * ℓY j) / 2 +
          Λs * (-(3 + μ₀) / 2 * (∑ j, (νY j - μY j) * cY j)) +
          B₀ * (∑ j, (νY j - μY j) * (Real.log (μY j / μ0Y' j) + 1))) 0 := by
      have ha_deriv : ∀ j : Fin ns, HasDerivAt (fun t : ℝ => (1 - t) * μY j + t * νY j) (νY j - μY j) 0 := by
        intro j
        have h1 : (fun t : ℝ => (1 - t) * μY j + t * νY j) = fun t => μY j + t * (νY j - μY j) := by ext t; ring
        rw [h1]
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (νY j - μY j)).const_add (μY j)
      have hd1 : HasDerivAt (fun t : ℝ => (dotProduct μX ℓX + ∑ j, ((1 - t) * μY j + t * νY j) * ℓY j) / 2)
          ((∑ j, (νY j - μY j) * ℓY j) / 2) 0 := by
        have hs : HasDerivAt (fun t : ℝ => ∑ j : Fin ns, ((1 - t) * μY j + t * νY j) * ℓY j)
            (∑ j : Fin ns, (νY j - μY j) * ℓY j) 0 :=
          HasDerivAt.fun_sum fun j _ => (ha_deriv j).mul_const (ℓY j)
        simpa using (hs.const_add (dotProduct μX ℓX)).div_const 2
      have hd2 : HasDerivAt (fun t : ℝ => Λs * g (∑ j, ((1 - t) * μY j + t * νY j) * cY j))
          (Λs * (-(3 + μ₀) / 2 * (∑ j, (νY j - μY j) * cY j))) 0 := by
        have hs : HasDerivAt (fun t : ℝ => ∑ j : Fin ns, ((1 - t) * μY j + t * νY j) * cY j)
            (∑ j : Fin ns, (νY j - μY j) * cY j) 0 :=
          HasDerivAt.fun_sum fun j _ => (ha_deriv j).mul_const (cY j)
        have hs0 : (∑ j : Fin ns, ((1 - (0 : ℝ)) * μY j + 0 * νY j) * cY j) = μ₀ := by
          have : ∑ j : Fin ns, μY j * cY j = dotProduct cY μY := by
            simp only [dotProduct]; refine Finset.sum_congr rfl fun j _ => by ring
          simpa [μ₀, hμ₀_cY] using this
        have h1 := (hs.const_sub (1 : ℝ)).const_mul (2 : ℝ)
        have h2 := ((hs.const_sub (1 : ℝ)).fun_pow 2).div_const (4 : ℝ)
        have hsub := (h1.fun_sub h2).const_mul Λs
        convert hsub using 1
        rw [hs0]; push_cast; ring
      have hd3 : HasDerivAt (fun t : ℝ => B₀ * (∑ i, μX i * Real.log (μX i / μ0X' i) +
            ∑ j, ((1 - t) * μY j + t * νY j) * Real.log (((1 - t) * μY j + t * νY j) / μ0Y' j)))
          (B₀ * (∑ j, (νY j - μY j) * (Real.log (μY j / μ0Y' j) + 1))) 0 := by
        have hterm : ∀ j : Fin ns, HasDerivAt
            (fun t : ℝ => ((1 - t) * μY j + t * νY j) * Real.log (((1 - t) * μY j + t * νY j) / μ0Y' j))
            ((νY j - μY j) * (Real.log (μY j / μ0Y' j) + 1)) 0 := by
          intro j
          have hdiv : HasDerivAt (fun t : ℝ => ((1 - t) * μY j + t * νY j) / μ0Y' j) ((νY j - μY j) / μ0Y' j) 0 :=
            (ha_deriv j).div_const (μ0Y' j)
          have hne0 : ((1 - (0 : ℝ)) * μY j + 0 * νY j) / μ0Y' j ≠ 0 := by
            simpa using (div_pos (hμY_pos j) (hμ0Y'_pos j)).ne'
          have hlog := hdiv.log hne0
          have hmul := (ha_deriv j).fun_mul hlog
          convert hmul using 1
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          have hμne : μY j ≠ 0 := (hμY_pos j).ne'
          have h0ne : μ0Y' j ≠ 0 := (hμ0Y'_pos j).ne'
          rw [div_div_div_cancel_right₀ h0ne, mul_div_cancel₀ _ hμne]
          ring
        have hs := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm j
        simpa using (hs.const_add (∑ i, μX i * Real.log (μX i / μ0X' i))).const_mul B₀
      exact (hd1.fun_add hd2).fun_add hd3
    have hzero := hlocal_min.hasDerivAt_eq_zero hderiv
    have hsum_diff0 : ∑ j : Fin ns, (νY j - μY j) = 0 := by
      rw [Finset.sum_sub_distrib, hνY_sum, hμY_sum, sub_self]
    have hlog_split : ∑ j : Fin ns, (νY j - μY j) * (Real.log (μY j / μ0Y' j) + 1) =
        ∑ j : Fin ns, (νY j - μY j) * Real.log (μY j / μ0Y' j) := by
      have : ∀ j, (νY j - μY j) * (Real.log (μY j / μ0Y' j) + 1) =
          (νY j - μY j) * Real.log (μY j / μ0Y' j) + (νY j - μY j) := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, hsum_diff0, add_zero]
    have hkl_id : ∑ j : Fin ns, νY j * Real.log (νY j / μ0Y' j) - ∑ j : Fin ns, μY j * Real.log (μY j / μ0Y' j) =
        ∑ j : Fin ns, νY j * Real.log (νY j / μY j) + ∑ j : Fin ns, (νY j - μY j) * Real.log (μY j / μ0Y' j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_lt_of_le (hνY_nn j) with h0 | hpos
      · rw [← h0]; simp
      · have hlg : Real.log (νY j / μ0Y' j) = Real.log (νY j / μY j) + Real.log (μY j / μ0Y' j) := by
          rw [← Real.log_mul (div_pos hpos (hμY_pos j)).ne' (div_pos (hμY_pos j) (hμ0Y'_pos j)).ne']
          congr 1; rw [div_mul_div_cancel₀ (hμY_pos j).ne']
        rw [hlg]; ring
    have hdot_ℓ : ∑ j : Fin ns, (νY j - μY j) * ℓY j = dotProduct νY ℓY - dotProduct μY ℓY := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdot_c : ∑ j : Fin ns, (νY j - μY j) * cY j = dotProduct cY νY - μ₀ := by
      simp only [μ₀]
      rw [← hμ₀_cY]
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlog_split, hdot_ℓ, hdot_c] at hzero
    have hzero' : (dotProduct νY ℓY - dotProduct μY ℓY) / 2 -
        Λs * ((3 + μ₀) / 2) * (dotProduct cY νY - μ₀) +
        B₀ * ∑ j, (νY j - μY j) * Real.log (μY j / μ0Y' j) = 0 := by
      rw [← hzero]; ring
    rw [hkl_id, mul_add]
    linarith only [hzero']
  -- Step 5: Assemble all hypotheses of h₃R and derive contradiction
  apply h₃R r ms ns hr_ge_R0
  refine ⟨μX, μY, S, U₀, V₀, hμX_pos, hμX_sum, hμY_pos, hμY_sum, hS_sq, hU₀V₀, ?_, ?_, ?_⟩
  · rw [hμ₀_eq]; exact hμ₀_ge
  · rw [hμ₀_eq]; exact hμ₀_le
  · intro νX νY hνX_nn hνX_sum hνY_nn hνY_sum U V hUV
    have hJle : Jplus (μhatX, μhatY) ≤ Jplus (extX νX, extY νY) :=
      hJmin ⟨hextX_mem νX hνX_nn hνX_sum, hextY_mem νY hνY_nn hνY_sum⟩
    have hF_le := hFb_ext_le_en νX νY hνX_nn hνY_nn U V hUV
    have hJ0_rew : Jplus (μhatX, μhatY) =
        (dotProduct μX ℓX + dotProduct μY ℓY) / 2 + Λs * g (dotProduct μX (S.mulVec μY)) +
          B₀ * (∑ i, μX i * Real.log (μX i / μ0X' i) + ∑ j, μY j * Real.log (μY j / μ0Y' j)) := by
      simp only [Jplus, hFb_hat_eq_en₀]
      rw [← hextX_μ, ← hextY_μ, hext_E, hK_ext, hK_extY]
    have hJ1_rew : Jplus (extX νX, extY νY) ≤
        (dotProduct νX (U * U.transpose).diag + dotProduct νY (V.transpose * V).diag) / 2 +
          Λs * g (dotProduct νX (S.mulVec νY)) +
          B₀ * (∑ i, νX i * Real.log (νX i / μ0X' i) + ∑ j, νY j * Real.log (νY j / μ0Y' j)) := by
      simp only [Jplus, hext_E, hK_ext, hK_extY]
      linarith only [hF_le]
    have hΛg : Λs * g (dotProduct νX (S.mulVec νY)) - Λs * g (dotProduct μX (S.mulVec μY)) =
        -(Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) * (dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY))) -
        Λs * ((dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) ^ 2 / 4) := by
      simp only [g]; ring
    have hdiagX : dotProduct νX (U₀ * U₀.transpose - U * U.transpose).diag =
        dotProduct νX ℓX - dotProduct νX (U * U.transpose).diag := by
      simp only [ℓX, dotProduct, Matrix.diag_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hdiagY : dotProduct νY (V₀.transpose * V₀ - V.transpose * V).diag =
        dotProduct νY ℓY - dotProduct νY (V.transpose * V).diag := by
      simp only [ℓY, dotProduct, Matrix.diag_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hsX := hstatX νX hνX_nn hνX_sum
    have hsY := hstatY νY hνY_nn hνY_sum
    rw [hdiagX, hdiagY]
    have hlin : (dotProduct νX ℓX - dotProduct νX (U * U.transpose).diag +
        (dotProduct νY ℓY - dotProduct νY (V.transpose * V).diag)) / 2 +
      (Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) -
       Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct νX (S.mulVec μY) - dotProduct μX (S.mulVec μY)) -
       Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct (S.vecMul μX) νY - dotProduct μX (S.mulVec μY)) +
       Λs * ((dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) ^ 2 / 4)) ≤
      B₀ * (∑ i, νX i * Real.log (νX i / μX i) + ∑ j, νY j * Real.log (νY j / μY j)) := by
      rw [mul_add] at hJ0_rew hJ1_rew
      rw [mul_sub] at hsX hsY
      rw [mul_add]
      linarith only [hJle, hJ0_rew, hJ1_rew, hΛg, hsX, hsY]
    have hEqL : (dotProduct νX ℓX - dotProduct νX (U * U.transpose).diag +
        (dotProduct νY ℓY - dotProduct νY (V.transpose * V).diag)) / 2 +
      Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2 *
        (dotProduct νX (S.mulVec νY) - dotProduct νX (S.mulVec μY) -
          dotProduct (S.vecMul μX) νY + dotProduct μX (S.mulVec μY)) +
        (dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) ^ 2 / 4) =
      (dotProduct νX ℓX - dotProduct νX (U * U.transpose).diag +
        (dotProduct νY ℓY - dotProduct νY (V.transpose * V).diag)) / 2 +
      (Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) -
       Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct νX (S.mulVec μY) - dotProduct μX (S.mulVec μY)) -
       Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2) *
        (dotProduct (S.vecMul μX) νY - dotProduct μX (S.mulVec μY)) +
       Λs * ((dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) ^ 2 / 4)) := by ring
    change (dotProduct νX ℓX - dotProduct νX (U * U.transpose).diag +
        (dotProduct νY ℓY - dotProduct νY (V.transpose * V).diag)) / 2 +
      Λs * ((3 + dotProduct μX (S.mulVec μY)) / 2 *
        (dotProduct νX (S.mulVec νY) - dotProduct νX (S.mulVec μY) -
          dotProduct (S.vecMul μX) νY + dotProduct μX (S.mulVec μY)) +
        (dotProduct νX (S.mulVec νY) - dotProduct μX (S.mulVec μY)) ^ 2 / 4) ≤
      B₀ * (∑ i, νX i * Real.log (νX i / μX i) + ∑ j, νY j * Real.log (νY j / μY j))
    rw [hEqL]
    exact hlin

