import Mathlib

-- child 1 zh: 两个非零偶移位均为 3 的倍数且绝对值至多为对数幂时，对任意小筛阈值指数，充分大二进区间内每个偶数都可表为两个双粗移位整数之和（对应 Grimmelt-Teravainen 论文第 6 节基本引理筛下界）。
-- child 1 en: For nonzero even shifts divisible by 3 up to a polylogarithmic bound and any small sifting exponent, every even target in a sufficiently large dyadic interval is a sum of two doubly rough shifted integers (Grimmelt-Teravainen Section 6 fundamental-lemma lower bound).
-- child 2 zh: 对任意非零 6 的倍数移位，在固定正密度比例下，预筛后的移位陈素数指示函数存在一个逐点下界筛权，其与对应粗数模型的卷积差在任意有界粗测试函数下对几乎所有二进偶目标都有任意小相对误差（对应 Grimmelt-Teravainen 论文引理 8.2 的物理空间非负模型逼近）。
-- child 2 en: For any nonzero shift divisible by 6 up to a polylogarithmic bound, the pre-sieved shifted Chen prime indicator admits a pointwise minorant approximated in physical-space convolution by a fixed positive multiple of the doubly rough model against every bounded rough test function, with power-saving exceptions (Grimmelt-Teravainen Lemma 8.2).

theorem Conjectures.Cuts.Cut1cec70eadb3c99d586bd595a
    (h₁ :
      ∀ (H : ℕ) (θ : ℝ), 0 < θ → θ < 1 / 100 →
        ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
          ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
            (h.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H →
            (k.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H →
            (3 : ℤ) ∣ h → (3 : ℤ) ∣ k →
            ∀ n ∈ Finset.Icc M (2 * M), Even n →
              let P : ℕ := Nat.floor ((M : ℝ) ^ θ)
              let rough : ℤ → ℕ → Prop := fun s p =>
                M / 4 < p ∧ p ≤ 7 * M / 4 ∧ P ≤ p.minFac ∧
                1 < (p : ℤ) + s ∧ P ≤ ((p : ℤ) + s).toNat.minFac
              ∃ p ∈ Finset.range (n + 1), rough h p ∧ rough k (n - p))
    (h₂ :
      ∀ (H : ℕ), ∃ c : ℝ, 0 < c ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < 1 ∧
            ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
              let P : ℕ := Nat.floor ((M : ℝ) ^ θ)
              let ok : ℤ → Prop := fun s => s ≠ 0 ∧ (6 : ℤ) ∣ s ∧ (s.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H
              let r : ℤ → ℕ → ℝ := fun s p =>
                if M / 4 < p ∧ p ≤ 7 * M / 4 ∧ P ≤ p.minFac ∧ 1 < (p : ℤ) + s ∧ P ≤ ((p : ℤ) + s).toNat.minFac then 1 else 0
              let conv : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun a b n => ∑ p ∈ Finset.range (n + 1), a p * b (n - p)
              ∀ h : ℤ, ok h →
                ∃ ω : ℕ → ℝ,
                  (∀ p ≤ 2 * M, ω p ≤ if Nat.Prime p ∧ ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 then r h p else 0) ∧
                  ∀ k : ℤ, ok k →
                    ∀ g : ℕ → ℝ, (∀ q ≤ 2 * M, |g q| ≤ r k q) →
                      ({n ∈ Finset.Icc M (2 * M) |
                        Even n ∧ ε * (θ ^ 4 * conv (r h) (r k) n) < |conv (fun p => ω p - c * θ ^ 2 * r h p) g n|}.card : ℝ) ≤
                        (M : ℝ) ^ (1 - δ)) :
    (have x1 : ℕ → ℤ → ℤ → Finset ℕ := fun (x1 : ℕ) (x2 x3 : ℤ) => {x4 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime (x1 - x4) ∧ (1 : ℤ) < (↑x4 : ℤ) + x2 ∧ (1 : ℤ) < (↑(x1 - x4) : ℤ) + x3 ∧ ((↑x4 : ℤ) + x2).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x1 - x4) : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x2 : ℕ),   ∃ (x3 : ℝ),     (0 : ℝ) < x3 ∧       x3 < (1 : ℝ) ∧         ∃ (x4 : ℕ),           ∀ (x5 : ℕ),             x4 ≤ x5 →               ∀ (x7 x8 : ℤ),                 x7 ≠ (0 : ℤ) →                   x8 ≠ (0 : ℤ) →                     Even x7 →                       Even x8 →                         (↑x7.natAbs : ℝ) ≤ Real.log (↑x5 : ℝ) ^ x2 →                           (↑x8.natAbs : ℝ) ≤ Real.log (↑x5 : ℝ) ^ x2 →                             (3 : ℤ) ∣ x7 →                               (3 : ℤ) ∣ x8 →                                 let x17 : ℕ → Prop := fun (x17 : ℕ) => Even x17 ∧ (x1 x17 x7 x8).card = (0 : ℕ);                                 (↑(Finset.filter x17 (Finset.Icc (4 : ℕ) x5)).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  dsimp only
  intro H
  let H' : ℕ := H + 1
  obtain ⟨c, hc, h₂c⟩ := h₂ H'
  let ε : ℝ := min (c ^ 2 / 4) (c / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε₁ : ε ≤ c ^ 2 / 4 := min_le_left _ _
  have hε₂ : ε ≤ c / 4 := min_le_right _ _
  obtain ⟨θ, δ, hθ₀, hθ₁, hδ₀, hδ₁, M₂, h₂M⟩ := h₂c ε hε
  obtain ⟨M₁, h₁M⟩ := h₁ H' θ hθ₀ hθ₁
  have hθ_lt_one : θ < 1 := by linarith
  have hθ_sq_le_one : θ ^ 2 ≤ 1 := by nlinarith
  have hθ_pow4_pos : 0 < θ ^ 4 := by positivity
  let B : ℕ := max 16 (max M₁ M₂)
  have hM₁_le_B : M₁ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂_le_B : M₂ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_dyadic : ∀ M : ℕ, B ≤ M →
      ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
        (h.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H' →
        (k.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H' →
        (3 : ℤ) ∣ h → (3 : ℤ) ∣ k →
        let reps := fun (n : ℕ) =>
          {p ∈ Finset.range (n + 1) |
            Nat.Prime p ∧ Nat.Prime (n - p) ∧
            (1 : ℤ) < (↑p : ℤ) + h ∧ (1 : ℤ) < (↑(n - p) : ℤ) + k ∧
            ((↑p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
            ((↑(n - p) : ℤ) + k).toNat.primeFactorsList.length ≤ 2}
        let bad : ℕ → Prop := fun n => Even n ∧ (reps n).card = 0
        (((Finset.Icc M (2 * M)).filter bad).card : ℝ) ≤ 2 * (M : ℝ) ^ (1 - δ) := by
    intro M hBM h k hh hk eh ek hsz ksz h3 k3 reps bad
    have hM₁ : M₁ ≤ M := le_trans hM₁_le_B hBM
    have hM₂ : M₂ ≤ M := le_trans hM₂_le_B hBM
    let P : ℕ := Nat.floor ((M : ℝ) ^ θ)
    let r : ℤ → ℕ → ℝ := fun s p =>
      if M / 4 < p ∧ p ≤ 7 * M / 4 ∧ P ≤ p.minFac ∧
        1 < (p : ℤ) + s ∧ P ≤ ((p : ℤ) + s).toNat.minFac then 1 else 0
    let f : ℤ → ℕ → ℝ := fun s p =>
      if Nat.Prime p ∧ ((p : ℤ) + s).toNat.primeFactorsList.length ≤ 2 then r s p else 0
    have hr_nonneg : ∀ s p, 0 ≤ r s p := by
      intro s p
      dsimp only [r]
      split_ifs <;> norm_num
    have hf_nonneg : ∀ s p, 0 ≤ f s p := by
      intro s p
      dsimp only [f]
      split_ifs
      · exact hr_nonneg s p
      · norm_num
    have hf_le_r : ∀ s p, f s p ≤ r s p := by
      intro s p
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · exact hr_nonneg s p
    have h6 : (6 : ℤ) ∣ h := by
      rcases eh with ⟨a, ha⟩
      rcases h3 with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    have k6 : (6 : ℤ) ∣ k := by
      rcases ek with ⟨a, ha⟩
      rcases k3 with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    obtain ⟨ω₁, hω₁_le, hω₁_err⟩ := h₂M M hM₂ h ⟨hh, h6, hsz⟩
    obtain ⟨ω₂, hω₂_le, hω₂_err⟩ := h₂M M hM₂ k ⟨hk, k6, ksz⟩
    have hg₁_bound : ∀ q ≤ 2 * M, |f k q| ≤ r k q := by
      intro q _
      rw [abs_of_nonneg (hf_nonneg k q)]
      exact hf_le_r k q
    have hg₂_bound : ∀ q ≤ 2 * M, |θ ^ 2 * r h q| ≤ r h q := by
      intro q _
      have h0 : 0 ≤ θ ^ 2 * r h q := mul_nonneg (by positivity) (hr_nonneg h q)
      rw [abs_of_nonneg h0]
      calc
        θ ^ 2 * r h q ≤ 1 * r h q := mul_le_mul_of_nonneg_right hθ_sq_le_one (hr_nonneg h q)
        _ = r h q := one_mul _
    have herr₁ := hω₁_err k ⟨hk, k6, ksz⟩ (f k) hg₁_bound
    have herr₂ := hω₂_err h ⟨hh, h6, hsz⟩ (fun q => θ ^ 2 * r h q) hg₂_bound
    let err₁ : ℕ → Prop := fun n =>
      Even n ∧
      ε * (θ ^ 4 * ∑ p ∈ Finset.range (n + 1), r h p * r k (n - p)) <
        |∑ p ∈ Finset.range (n + 1), (ω₁ p - c * θ ^ 2 * r h p) * f k (n - p)|
    let err₂ : ℕ → Prop := fun n =>
      Even n ∧
      ε * (θ ^ 4 * ∑ p ∈ Finset.range (n + 1), r k p * r h (n - p)) <
        |∑ p ∈ Finset.range (n + 1), (ω₂ p - c * θ ^ 2 * r k p) * (θ ^ 2 * r h (n - p))|
    have hsub : (Finset.Icc M (2 * M)).filter bad ⊆
        (Finset.Icc M (2 * M)).filter err₁ ∪ (Finset.Icc M (2 * M)).filter err₂ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hnIcc, hnEven, hnEmpty⟩
      by_contra hnot
      rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hnot
      have hne₁ : ¬ err₁ n := fun he => hnot.1 ⟨hnIcc, he⟩
      have hne₂ : ¬ err₂ n := fun he => hnot.2 ⟨hnIcc, he⟩
      have hle₁ : |∑ p ∈ Finset.range (n + 1), (ω₁ p - c * θ ^ 2 * r h p) * f k (n - p)| ≤
          ε * (θ ^ 4 * ∑ p ∈ Finset.range (n + 1), r h p * r k (n - p)) := by
        by_contra hgt
        exact hne₁ ⟨hnEven, lt_of_not_ge hgt⟩
      have hle₂ : |∑ p ∈ Finset.range (n + 1), (ω₂ p - c * θ ^ 2 * r k p) * (θ ^ 2 * r h (n - p))| ≤
          ε * (θ ^ 4 * ∑ p ∈ Finset.range (n + 1), r k p * r h (n - p)) := by
        by_contra hgt
        exact hne₂ ⟨hnEven, lt_of_not_ge hgt⟩
      have hsymm_r : (∑ p ∈ Finset.range (n + 1), r k p * r h (n - p)) =
          ∑ p ∈ Finset.range (n + 1), r h p * r k (n - p) := by
        rw [← Finset.sum_range_reflect (fun p => r h p * r k (n - p)) (n + 1)]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub1 : n + 1 - 1 - p = n - p := by omega
        have hsub2 : n - (n - p) = p := by omega
        rw [hsub1, hsub2, mul_comm]
      have hsymm_e₂ : (∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * (ω₂ (n - p) - c * θ ^ 2 * r k (n - p))) =
          c * ∑ p ∈ Finset.range (n + 1), (ω₂ p - c * θ ^ 2 * r k p) * (θ ^ 2 * r h (n - p)) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_range_reflect (fun p => c * ((ω₂ p - c * θ ^ 2 * r k p) * (θ ^ 2 * r h (n - p)))) (n + 1)]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub1 : n + 1 - 1 - p = n - p := by omega
        have hsub2 : n - (n - p) = p := by omega
        rw [hsub1, hsub2]
        ring
      have hn_le_2M : n ≤ 2 * M := (Finset.mem_Icc.mp hnIcc).2
      have hstep₁ : (∑ p ∈ Finset.range (n + 1), ω₁ p * f k (n - p)) ≤
          ∑ p ∈ Finset.range (n + 1), f h p * f k (n - p) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hp2M : p ≤ 2 * M := by
          rw [Finset.mem_range] at hp
          omega
        exact mul_le_mul_of_nonneg_right (hω₁_le p hp2M) (hf_nonneg k (n - p))
      have hstep₂ : (∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * ω₂ (n - p)) ≤
          ∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * f k (n - p) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        have hnp2M : n - p ≤ 2 * M := by
          rw [Finset.mem_range] at hp
          omega
        have hcoef : 0 ≤ c * θ ^ 2 * r h p :=
          mul_nonneg (mul_nonneg hc.le (by positivity)) (hr_nonneg h p)
        exact mul_le_mul_of_nonneg_left (hω₂_le (n - p) hnp2M) hcoef
      have hsplit₁ : (∑ p ∈ Finset.range (n + 1), ω₁ p * f k (n - p)) =
          (∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * f k (n - p)) +
          (∑ p ∈ Finset.range (n + 1), (ω₁ p - c * θ ^ 2 * r h p) * f k (n - p)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro p _
        ring
      have hsplit₂ : (∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * ω₂ (n - p)) =
          c ^ 2 * θ ^ 4 * (∑ p ∈ Finset.range (n + 1), r h p * r k (n - p)) +
          (∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * (ω₂ (n - p) - c * θ ^ 2 * r k (n - p))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro p _
        ring
      let R : ℝ := ∑ p ∈ Finset.range (n + 1), r h p * r k (n - p)
      have hR_pos : 0 < R := by
        obtain ⟨p₀, hp₀_mem, hp₀_h, hp₀_k⟩ :=
          h₁M M hM₁ h k hh hk eh ek hsz ksz h3 k3 n hnIcc hnEven
        have hterm : r h p₀ * r k (n - p₀) = 1 := by
          simp [r, P, hp₀_h, hp₀_k]
        have hsingle : r h p₀ * r k (n - p₀) ≤ R := by
          refine Finset.single_le_sum (f := fun p => r h p * r k (n - p)) ?_ hp₀_mem
          intro p _
          exact mul_nonneg (hr_nonneg h p) (hr_nonneg k (n - p))
        linarith
      have hθ4R_pos : 0 < θ ^ 4 * R := mul_pos hθ_pow4_pos hR_pos
      have hneg₁ : -(ε * (θ ^ 4 * R)) ≤
          ∑ p ∈ Finset.range (n + 1), (ω₁ p - c * θ ^ 2 * r h p) * f k (n - p) :=
        (abs_le.mp hle₁).1
      have hneg₂_raw : -(ε * (θ ^ 4 * R)) ≤
          ∑ p ∈ Finset.range (n + 1), (ω₂ p - c * θ ^ 2 * r k p) * (θ ^ 2 * r h (n - p)) := by
        rw [hsymm_r] at hle₂
        exact (abs_le.mp hle₂).1
      have hneg₂ : -(c * ε * (θ ^ 4 * R)) ≤
          ∑ p ∈ Finset.range (n + 1), (c * θ ^ 2 * r h p) * (ω₂ (n - p) - c * θ ^ 2 * r k (n - p)) := by
        rw [hsymm_e₂]
        have := mul_le_mul_of_nonneg_left hneg₂_raw hc.le
        linarith
      have hbound₁ : ε * (θ ^ 4 * R) ≤ (c ^ 2 / 4) * (θ ^ 4 * R) :=
        mul_le_mul_of_nonneg_right hε₁ hθ4R_pos.le
      have hbound₂ : c * ε * (θ ^ 4 * R) ≤ (c ^ 2 / 4) * (θ ^ 4 * R) := by
        have hce : c * ε ≤ c ^ 2 / 4 := by
          have := mul_le_mul_of_nonneg_left hε₂ hc.le
          linarith
        exact mul_le_mul_of_nonneg_right hce hθ4R_pos.le
      have hconv_pos : 0 < ∑ p ∈ Finset.range (n + 1), f h p * f k (n - p) := by
        have hc2_pos : 0 < c ^ 2 / 2 * (θ ^ 4 * R) := by positivity
        linarith
      have hconv_ne : (∑ p ∈ Finset.range (n + 1), f h p * f k (n - p)) ≠ 0 := ne_of_gt hconv_pos
      obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hconv_ne
      have hfh_ne : f h p ≠ 0 := left_ne_zero_of_mul hp_ne
      have hfk_ne : f k (n - p) ≠ 0 := right_ne_zero_of_mul hp_ne
      have hfh_prop : Nat.Prime p ∧ ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
          1 < (p : ℤ) + h := by
        dsimp only [f, r] at hfh_ne
        split_ifs at hfh_ne with h1 h2
        · exact ⟨h1.1, h1.2, h2.2.2.2.1⟩
        · exact absurd rfl hfh_ne
        · exact absurd rfl hfh_ne
      have hfk_prop : Nat.Prime (n - p) ∧ (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2 ∧
          1 < ((n - p : ℕ) : ℤ) + k := by
        dsimp only [f, r] at hfk_ne
        split_ifs at hfk_ne with h1 h2
        · exact ⟨h1.1, h1.2, h2.2.2.2.1⟩
        · exact absurd rfl hfk_ne
        · exact absurd rfl hfk_ne
      have hp_in_reps : p ∈ reps n := by
        dsimp only [reps]
        rw [Finset.mem_filter]
        exact ⟨hp_mem, hfh_prop.1, hfk_prop.1, hfh_prop.2.2, hfk_prop.2.2, hfh_prop.2.1, hfk_prop.2.1⟩
      have hcard_pos : 0 < (reps n).card := Finset.card_pos.mpr ⟨p, hp_in_reps⟩
      omega
    have hcard_le : ((Finset.Icc M (2 * M)).filter bad).card ≤
        ((Finset.Icc M (2 * M)).filter err₁).card + ((Finset.Icc M (2 * M)).filter err₂).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcast : (((Finset.Icc M (2 * M)).filter bad).card : ℝ) ≤
        (((Finset.Icc M (2 * M)).filter err₁).card : ℝ) +
        (((Finset.Icc M (2 * M)).filter err₂).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  refine ⟨δ / 4, by linarith, by linarith, ?_⟩
  have h_half_exp : 0 < (1 - δ) / 2 := by linarith
  have h_q1 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ (X : ℝ) ^ ((1 - δ) / 2) :=
    (Filter.Tendsto.comp (tendsto_rpow_atTop h_half_exp) tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have h_q2 : ∀ᶠ X : ℕ in Filter.atTop, (B : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    (Filter.Tendsto.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (B : ℝ))
  have h_q3 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ (X : ℝ) ^ (δ / 4) :=
    (Filter.Tendsto.comp (tendsto_rpow_atTop (by linarith : (0 : ℝ) < δ / 4))
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 2)
  have h_q4 : ∀ᶠ X : ℕ in Filter.atTop, Real.exp ((2 : ℝ) ^ (H + 1)) ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.exp ((2 : ℝ) ^ (H + 1))))
  have h_q5 : ∀ᶠ X : ℕ in Filter.atTop, 4 * (2 * Real.log (X : ℝ) + 1) ≤ (X : ℝ) ^ (3 * δ / 4) := by
    have hlo := isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 3 * δ / 4)
    have hbound := hlo.bound (by norm_num : (0 : ℝ) < 1 / 16)
    have h_ev1 : ∀ᶠ X : ℕ in Filter.atTop, ‖Real.log (X : ℝ)‖ ≤ (1 / 16) * ‖(X : ℝ) ^ (3 * δ / 4)‖ :=
      tendsto_natCast_atTop_atTop.eventually hbound
    have h_ev2 : ∀ᶠ X : ℕ in Filter.atTop, 8 ≤ (X : ℝ) ^ (3 * δ / 4) :=
      (Filter.Tendsto.comp (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 * δ / 4))
        tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 8)
    have h_ev3 : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℝ) ≤ (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [h_ev1, h_ev2, h_ev3] with X h1 h2 h3
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg h3
    have hrpow_nn : 0 ≤ (X : ℝ) ^ (3 * δ / 4) := by positivity
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at h1
    linarith
  have h_all : ∀ᶠ X : ℕ in Filter.atTop,
      4 ≤ X ∧
      2 ≤ (X : ℝ) ^ ((1 - δ) / 2) ∧
      (B : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧
      2 ≤ (X : ℝ) ^ (δ / 4) ∧
      Real.exp ((2 : ℝ) ^ (H + 1)) ≤ (X : ℝ) ∧
      4 * (2 * Real.log (X : ℝ) + 1) ≤ (X : ℝ) ^ (3 * δ / 4) := by
    filter_upwards [Filter.eventually_ge_atTop 4, h_q1, h_q2, h_q3, h_q4, h_q5] with X a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  rw [Filter.eventually_atTop] at h_all
  obtain ⟨X₀, hX₀⟩ := h_all
  refine ⟨X₀, ?_⟩
  intro X hXX₀ h k hh hk eh ek hszX kszX h3 k3
  obtain ⟨hX4, hXq1, hXq2, hXq3, hXq4, hXq5⟩ := hX₀ X hXX₀
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let bad : ℕ → Prop := fun n =>
    Even n ∧
    {p ∈ Finset.range (n + 1) |
      Nat.Prime p ∧ Nat.Prime (n - p) ∧
      (1 : ℤ) < (↑p : ℤ) + h ∧ (1 : ℤ) < (↑(n - p) : ℤ) + k ∧
      ((↑p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
      ((↑(n - p) : ℤ) + k).toNat.primeFactorsList.length ≤ 2}.card = 0
  let Y : ℕ := Nat.floor ((X : ℝ) ^ (1 - δ / 2))
  let j₀ : ℕ := Nat.log 2 (Y + 1)
  let j₁ : ℕ := Nat.log 2 X
  have hcover : (Finset.Icc 4 X).filter bad ⊆
      Finset.Icc 4 Y ∪ (Finset.Icc j₀ j₁).biUnion (fun j => (Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn4, hnX⟩, hnbad⟩
    rw [Finset.mem_union]
    by_cases hnY : n ≤ Y
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hn4, hnY⟩)
    · right
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 n, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right hnX⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.pow_log_le_self 2 (by omega), ?_⟩, hnbad⟩
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        rw [pow_succ'] at hlt
        omega
  have hcard_total : (((Finset.Icc 4 X).filter bad).card : ℝ) ≤
      ((Finset.Icc 4 Y).card : ℝ) +
      ∑ j ∈ Finset.Icc j₀ j₁, (((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card : ℝ) := by
    have h1 : ((Finset.Icc 4 X).filter bad).card ≤
        (Finset.Icc 4 Y).card +
        ((Finset.Icc j₀ j₁).biUnion (fun j => (Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad)).card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    have h2 : ((Finset.Icc j₀ j₁).biUnion (fun j => (Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad)).card ≤
        ∑ j ∈ Finset.Icc j₀ j₁, ((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card :=
      Finset.card_biUnion_le
    have h3c : ((Finset.Icc 4 X).filter bad).card ≤
        (Finset.Icc 4 Y).card + ∑ j ∈ Finset.Icc j₀ j₁, ((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card :=
      le_trans h1 (Nat.add_le_add_left h2 _)
    exact_mod_cast h3c
  have hsmall_bound : ((Finset.Icc 4 Y).card : ℝ) ≤ (X : ℝ) ^ (1 - δ / 2) := by
    have hYcard : (Finset.Icc 4 Y).card ≤ Y := by
      rw [Nat.card_Icc]
      omega
    have hYle : (Y : ℝ) ≤ (X : ℝ) ^ (1 - δ / 2) := Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast hYcard) hYle
  have hblock_bound : ∀ j ∈ Finset.Icc j₀ j₁,
      (((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card : ℝ) ≤ 2 * (X : ℝ) ^ (1 - δ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let M : ℕ := 2 ^ j
    have hM_le_X : M ≤ X := le_trans (Nat.pow_le_pow_right (by decide) hj.2) (Nat.pow_log_le_self 2 (by omega))
    have hY_lt_2M : (X : ℝ) ^ (1 - δ / 2) < (2 * M : ℝ) := by
      have hlt1 : (X : ℝ) ^ (1 - δ / 2) < ((Y + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hlt2 : Y + 1 < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by decide) (Y + 1)
      have hle3 : 2 ^ (j₀ + 1) ≤ 2 * M := by
        have : 2 ^ j₀ ≤ M := Nat.pow_le_pow_right (by decide) hj.1
        rw [pow_succ']
        omega
      exact lt_of_lt_of_le hlt1 (by exact_mod_cast (le_of_lt (lt_of_lt_of_le hlt2 hle3)))
    have hX_half_le_M : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
      have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * 2 ≤ (X : ℝ) ^ (1 - δ / 2) := by
        calc
          (X : ℝ) ^ (1 / 2 : ℝ) * 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ ((1 - δ) / 2) :=
            mul_le_mul_of_nonneg_left hXq1 (by positivity)
          _ = (X : ℝ) ^ ((1 / 2 : ℝ) + (1 - δ) / 2) := (Real.rpow_add hXpos _ _).symm
          _ = (X : ℝ) ^ (1 - δ / 2) := by ring_nf
      linarith
    have hBM : B ≤ M := by
      have : (B : ℝ) ≤ (M : ℝ) := le_trans hXq2 hX_half_le_M
      exact_mod_cast this
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : 0 < M := Nat.pow_pos (by decide)
      exact_mod_cast this
    have hlog_half : Real.log (X : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) hX_half_le_M
      rw [Real.log_rpow hXpos] at h1
      linarith
    have h2H_le_logM : (2 : ℝ) ^ H ≤ Real.log (M : ℝ) := by
      have hlogX : (2 : ℝ) ^ (H + 1) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hXq4
        rwa [Real.log_exp] at this
      rw [pow_succ] at hlogX
      linarith
    have hlogX_pow_le : Real.log (X : ℝ) ^ H ≤ Real.log (M : ℝ) ^ H' := by
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXge1
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ H by positivity]
      calc
        Real.log (X : ℝ) ^ H ≤ (2 * Real.log (M : ℝ)) ^ H := pow_le_pow_left₀ hlogX_nn hlog_half H
        _ = (2 : ℝ) ^ H * Real.log (M : ℝ) ^ H := mul_pow _ _ _
        _ ≤ Real.log (M : ℝ) * Real.log (M : ℝ) ^ H :=
          mul_le_mul_of_nonneg_right h2H_le_logM (pow_nonneg hlogM_nn H)
        _ = Real.log (M : ℝ) ^ H' := by rw [pow_succ']
    have hszM : (h.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H' := le_trans hszX hlogX_pow_le
    have kszM : (k.natAbs : ℝ) ≤ Real.log (M : ℝ) ^ H' := le_trans kszX hlogX_pow_le
    have hdy := h_dyadic M hBM h k hh hk eh ek hszM kszM h3 k3
    have hMX_rpow : (M : ℝ) ^ (1 - δ) ≤ (X : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_le_X) (by linarith)
    exact le_trans hdy (by linarith)
  have hsum_blocks : (∑ j ∈ Finset.Icc j₀ j₁, (((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card : ℝ)) ≤
      ((j₁ + 1 : ℕ) : ℝ) * (2 * (X : ℝ) ^ (1 - δ)) := by
    calc
      (∑ j ∈ Finset.Icc j₀ j₁, (((Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter bad).card : ℝ))
          ≤ ∑ _j ∈ Finset.Icc j₀ j₁, (2 * (X : ℝ) ^ (1 - δ)) := Finset.sum_le_sum hblock_bound
      _ = ((Finset.Icc j₀ j₁).card : ℝ) * (2 * (X : ℝ) ^ (1 - δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((j₁ + 1 : ℕ) : ℝ) * (2 * (X : ℝ) ^ (1 - δ)) := by
        have hcj : (Finset.Icc j₀ j₁).card ≤ j₁ + 1 := by
          rw [Nat.card_Icc]
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcj) (by positivity)
  have hj₁_le : ((j₁ + 1 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ j₁ ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog : (j₁ : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    push_cast
    nlinarith
  have hterm1 : (X : ℝ) ^ (1 - δ / 2) ≤ (1 / 2) * (X : ℝ) ^ (1 - δ / 4) := by
    have hmul : (X : ℝ) ^ (1 - δ / 2) * 2 ≤ (X : ℝ) ^ (1 - δ / 4) := by
      calc
        (X : ℝ) ^ (1 - δ / 2) * 2 ≤ (X : ℝ) ^ (1 - δ / 2) * (X : ℝ) ^ (δ / 4) :=
          mul_le_mul_of_nonneg_left hXq3 (by positivity)
        _ = (X : ℝ) ^ ((1 - δ / 2) + δ / 4) := (Real.rpow_add hXpos _ _).symm
        _ = (X : ℝ) ^ (1 - δ / 4) := by ring_nf
    linarith
  have hterm2 : ((j₁ + 1 : ℕ) : ℝ) * (2 * (X : ℝ) ^ (1 - δ)) ≤ (1 / 2) * (X : ℝ) ^ (1 - δ / 4) := by
    have hmul : (2 * (2 * Real.log (X : ℝ) + 1)) * (X : ℝ) ^ (1 - δ) ≤ (1 / 2) * (X : ℝ) ^ (1 - δ / 4) := by
      have hprod : (X : ℝ) ^ (3 * δ / 4) * (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ (1 - δ / 4) := by
        rw [← Real.rpow_add hXpos]
        ring_nf
      have hle := mul_le_mul_of_nonneg_right hXq5 (show (0 : ℝ) ≤ (X : ℝ) ^ (1 - δ) by positivity)
      linarith
    have hle2 := mul_le_mul_of_nonneg_right hj₁_le (show (0 : ℝ) ≤ 2 * (X : ℝ) ^ (1 - δ) by positivity)
    linarith
  exact le_trans hcard_total (by linarith)
