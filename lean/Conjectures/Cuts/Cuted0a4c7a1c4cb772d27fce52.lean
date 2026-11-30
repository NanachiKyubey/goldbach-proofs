import Mathlib

open MeasureTheory

-- child 1 zh: 对每个正参数独立抽样，在素数 p 处以截断到单位区间的 K log p log log p / p 为入选概率；几乎必然最终满足稀疏计数预算。
-- child 1 en: For each positive intensity, independently retain primes with clipped probabilities K log p log log p / p. Almost surely their counts up to X eventually meet the sparsity budget.
-- child 2 zh: 对某个固定正参数，几乎必然在每个充分大的容许短窗内，使偶数目标的指数权 exp(-r) 总和至多为常数倍的 H / log³ X，其中 r 为不同入选素数加数的个数。
-- child 2 en: At some fixed positive intensity, almost surely every sufficiently large admissible window has total exp(-r) over even targets at most a constant times H divided by log cubed X, where r counts distinct selected prime summands.

theorem Conjectures.Cuts.Cuted0a4c7a1c4cb772d27fce52
    (budget : ∀ K : ℝ, 0 < K → ∀ᵐ u ∂(MeasureTheory.Measure.infinitePi
        (fun p : ℕ => ProbabilityTheory.bernoulliMeasure true false
          (Set.projIcc 0 1 zero_le_one
            (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))))),
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        (((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ u p = true)).card : ℝ)
          ≤ C * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
    (decay : ∃ K : ℝ, 0 < K ∧ ∀ᵐ u ∂(MeasureTheory.Measure.infinitePi
        (fun p : ℕ => ProbabilityTheory.bernoulliMeasure true false
          (Set.projIcc 0 1 zero_le_one
            (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))))),
      ∃ A : ℝ, 0 < A ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ H : ℕ, X ≤ H^2 → H ≤ X →
        let r := fun n : ℕ => ((Finset.Icc 1 n).filter
          (fun p => (Nat.Prime p ∧ u p = true) ∧ Nat.Prime (n-p))).card
        (∑ n ∈ (Finset.Ioc X (X+H)).filter Even, Real.exp (-(r n : ℝ)))
          ≤ A * (H : ℝ) / (Real.log (X : ℝ))^3) : (by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    (((Finset.Icc 1 X).filter (fun p => p ∈ B)).card : ℝ) ≤ C*Real.log (X : ℝ)*Real.log (Real.log (X : ℝ)) ∧
    ∀ H : ℕ, X ≤ H^2 → H ≤ X →
      let small := fun n : ℕ => (((Finset.Icc 1 n).filter (fun p => p ∈ B ∧ Nat.Prime (n-p))).card : ℝ) < c*Real.log (Real.log (X : ℝ))
      (((Finset.Ioc X (X+H)).filter (fun n => Even n ∧ small n)).card : ℝ) ≤ C*(H : ℝ)/(Real.log (X : ℝ))^2) := by
  classical
  obtain ⟨K, hK, hmoment⟩ := decay
  obtain ⟨u, ⟨C, hC, T, hcost⟩, ⟨A, hA, U, hsum⟩⟩ :=
    ((budget K hK).and hmoment).exists
  let B : Set ℕ := {p | Nat.Prime p ∧ u p = true}
  refine ⟨B, fun p hp => hp.1, max C A, 1, lt_of_lt_of_le hC (le_max_left ..),
    zero_lt_one, max 2 (max T U), ?_⟩
  intro X hX
  have h2 : 2 ≤ X := le_trans (le_max_left ..) hX
  have hTU : max T U ≤ X := le_trans (le_max_right ..) hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  constructor
  · have hc := hcost X (le_trans (le_max_left ..) hTU)
    have hprod : 0 ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) := by
      by_contra! hn
      have := mul_neg_of_pos_of_neg hC hn
      rw [← mul_assoc] at this
      exact (not_lt_of_ge (le_trans (by positivity) hc)) this
    rw [mul_assoc] at hc ⊢
    convert hc.trans (mul_le_mul_of_nonneg_right (le_max_left C A) hprod) using 1
    congr!
  · intro H hlow hhigh
    let r := fun n : ℕ => ((Finset.Icc 1 n).filter
      (fun p => (Nat.Prime p ∧ u p = true) ∧ Nat.Prime (n-p))).card
    let evenWindow := (Finset.Ioc X (X+H)).filter Even
    let bad := (Finset.Ioc X (X+H)).filter
      (fun n => Even n ∧ (r n : ℝ) < Real.log (Real.log (X : ℝ)))
    have hsub : bad ⊆ evenWindow := by
      intro n hn
      obtain ⟨hw, he, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hw, he⟩
    have hone (n : ℕ) (hn : n ∈ bad) : 1 ≤ Real.log (X : ℝ) * Real.exp (-(r n : ℝ)) := by
      have ht := (Finset.mem_filter.mp hn).2.2
      have he := Real.exp_le_exp.mpr (le_of_lt ht)
      rw [Real.exp_log hL] at he
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
      exact he
    have hcount : (bad.card : ℝ) ≤ Real.log (X : ℝ) *
        ∑ n ∈ evenWindow, Real.exp (-(r n : ℝ)) := calc
      (bad.card : ℝ) = ∑ _n ∈ bad, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ bad, Real.log (X : ℝ) * Real.exp (-(r n : ℝ)) :=
        Finset.sum_le_sum hone
      _ = Real.log (X : ℝ) * ∑ n ∈ bad, Real.exp (-(r n : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)) hL.le
    have hdec := hsum X (le_trans (le_max_right ..) hTU) H hlow hhigh
    have ht : (bad.card : ℝ) ≤ max C A * (H : ℝ) / (Real.log (X : ℝ))^2 := calc
      (bad.card : ℝ) ≤ _ := hcount
      _ ≤ Real.log (X : ℝ) * (A * (H : ℝ) / (Real.log (X : ℝ))^3) :=
        mul_le_mul_of_nonneg_left hdec hL.le
      _ = A * (H : ℝ) / (Real.log (X : ℝ))^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) (sq_nonneg _)
    simp only [one_mul]
    convert ht using 1
    unfold bad r B
    congr!
