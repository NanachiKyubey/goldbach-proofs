import Mathlib

/-!
# Cut Cute6c5617aee651aba29cd2f49

Decomposition of the covariance restatement of OC-0105
(`L-goldbach-cut-54125c1a9d17f89204b68c5e`, equivalent to OC-0105 through the
mixed-difference identity) into

* `h1` — per-cell prime-mass budgets `|A_j - H| <= H/50`, `|B_j - H| <= H/50`
  (the short-interval PNT input; a proved task on the platform already supplies
  `|A_j - H| <= H/100` type bounds), and
* `h2` — the reflected covariance one-sided bound
  `-n/64 + (1/2500) B H <= sum_j sum_t (a_jt - 1)(b_jt - 1)`,

which is the genuine binary-prime-correlation barrier of the odd-character route.

The combination uses the block identity

`(1/(2H)) sum_{s,t} (a_s-a_t)(b_s-b_t) = sum_t (a_t-1)(b_t-1) - ((A-H)(B-H))/H`

and the budgets, exactly as recorded in Discussion #4351.
-/

open scoped BigOperators
open Finset


/-- The cut theorem. -/
theorem Conjectures.Cuts.Cute6c5617aee651aba29cd2f49
    (h1 : (let w : ℕ → ℝ := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K1 : ℕ, ∀ k ≥ K1, let n : ℕ := 2 ^ k; let H : ℕ := 2 ^ (k - k / 4);
        let B : ℕ := 2 ^ (k / 4 - 3); let p : ℕ → ℕ → ℕ := fun j t => n / 2 + j * H + t;
        let a : ℕ → ℕ → ℝ := fun j t => w (p j t); let b : ℕ → ℕ → ℝ := fun j t => w (n - p j t);
        ∀ j ∈ Finset.range B,
          |(∑ s ∈ Finset.range H, a j s) - (H : ℝ)| ≤ (H : ℝ) / 50 ∧
          |(∑ t ∈ Finset.range H, b j t) - (H : ℝ)| ≤ (H : ℝ) / 50))
    (h2 : (let w : ℕ → ℝ := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K2 : ℕ, ∀ k ≥ K2, let n : ℕ := 2 ^ k; let H : ℕ := 2 ^ (k - k / 4);
        let B : ℕ := 2 ^ (k / 4 - 3); let p : ℕ → ℕ → ℕ := fun j t => n / 2 + j * H + t;
        let a : ℕ → ℕ → ℝ := fun j t => w (p j t); let b : ℕ → ℕ → ℝ := fun j t => w (n - p j t);
        -((n : ℝ)) / 64 + (1 / 2500 : ℝ) * ((B * H : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range B, ∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))) :
    (let w : ℕ → ℝ := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2 ^ k; let H : ℕ := 2 ^ (k - k / 4);
        let B : ℕ := 2 ^ (k / 4 - 3); let p : ℕ → ℕ → ℕ := fun j t => n / 2 + j * H + t;
        let a : ℕ → ℕ → ℝ := fun j t => w (p j t); let b : ℕ → ℕ → ℝ := fun j t => w (n - p j t);
        -((n : ℝ)) / 64 ≤
          ∑ j ∈ Finset.range B,
            (∑ s ∈ Finset.range H, a j s * b j s
              - ((∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t)) / (H : ℝ))) := by
  classical
  obtain ⟨K1, h1'⟩ := h1
  obtain ⟨K2, h2'⟩ := h2
  refine ⟨max (max K1 K2) 12, ?_⟩
  intro k hk
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk12 : 12 ≤ k := le_trans (le_max_right _ _) hk
  set n : ℕ := 2 ^ k with hn
  set H : ℕ := 2 ^ (k - k / 4) with hH
  set B : ℕ := 2 ^ (k / 4 - 3) with hB
  have hk1' : 1 ≤ k := by omega
  have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k - 1 + 1 = k := by omega
    conv_lhs => rw [← hk']
    rw [pow_succ]
    exact Nat.mul_comm _ _
  have hdiv2 : n / 2 = 2 ^ (k - 1) := by
    rw [hn, hpowk]
    rw [Nat.mul_comm 2 (2 ^ (k - 1))]
    exact Nat.mul_div_left (2 ^ (k - 1)) (by norm_num : (0:ℕ) < 2)
  have hn2 : n = 2 * (n / 2) := by
    rw [hdiv2, hn, hpowk]
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    rw [hH]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  have hBH8 : B * H * 8 = 2 * (n / 2) := by
    have h1 : 2 ^ (k / 4 - 3) * 2 ^ (k - k / 4) = 2 ^ (k - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have hprod : B * H * 8 = 2 ^ k := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [hB, hH, h1, h8, ← pow_add]
      congr 1
      omega
    rw [hprod, ← hn]
    exact hn2
  let a : ℕ → ℕ → ℝ := fun j t => (fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0) (n / 2 + j * H + t)
  let b : ℕ → ℕ → ℝ := fun j t => (fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0) (n - (n / 2 + j * H + t))
  have hbudget := h1' k hk1
  have hcov := h2' k hk2
  simp only [a, b] at hbudget hcov ⊢
  -- pointwise: covariance equals (a-1)(b-1) sum minus mass-defect product
  have hcell : ∀ j ∈ Finset.range B,
      (∑ s ∈ Finset.range H, a j s * b j s)
        - ((∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t)) / (H : ℝ)
      = (∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))
        - (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
          * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ) := by
    intro j hj
    have hHa : (H : ℝ) ≠ 0 := hHpos.ne'
    have hsum1 : (∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))
        = (∑ t ∈ Finset.range H, a j t * b j t)
          - (∑ s ∈ Finset.range H, a j s) - (∑ t ∈ Finset.range H, b j t) + (H : ℝ) := by
      have hpt : ∀ t : ℕ, (a j t - 1) * (b j t - 1)
          = a j t * b j t - a j t - b j t + 1 := by
        intro t; ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum1]
    field_simp [hHa]
    ring
  -- sum over the cells
  have hsum_decomp :
      ∑ j ∈ Finset.range B,
        ((∑ s ∈ Finset.range H, a j s * b j s)
          - ((∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t)) / (H : ℝ))
      = (∑ j ∈ Finset.range B, ∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))
        - ∑ j ∈ Finset.range B,
            (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
              * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ) := by
    calc ∑ j ∈ Finset.range B,
          ((∑ s ∈ Finset.range H, a j s * b j s)
            - ((∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t)) / (H : ℝ))
        = ∑ j ∈ Finset.range B,
            ((∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))
              - (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
                * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ)) :=
          Finset.sum_congr rfl hcell
      _ = (∑ j ∈ Finset.range B, ∑ t ∈ Finset.range H, (a j t - 1) * (b j t - 1))
          - ∑ j ∈ Finset.range B,
              (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
                * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ) := by
          rw [Finset.sum_sub_distrib]
  -- the mass-defect product is bounded by B*H/2500
  have hdefect : ∑ j ∈ Finset.range B,
      (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
        * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ)
      ≤ (1 / 2500 : ℝ) * ((B * H : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ Finset.range B,
        (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
          * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ) ≤ (H : ℝ) / 2500 := by
      intro j hj
      have hb := hbudget j hj
      have hAa : |(∑ s ∈ Finset.range H, a j s) - (H : ℝ)| ≤ (H : ℝ) / 50 := hb.1
      have hBb : |(∑ t ∈ Finset.range H, b j t) - (H : ℝ)| ≤ (H : ℝ) / 50 := hb.2
      have hprod : |((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
          * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))| ≤ (H : ℝ) / 50 * ((H : ℝ) / 50) := by
        rw [abs_mul]
        exact mul_le_mul hAa hBb (abs_nonneg _) (by positivity)
      rw [div_le_iff₀ hHpos]
      calc ((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
              * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))
            ≤ |((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
              * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))| := le_abs_self _
        _ ≤ (H : ℝ) / 50 * ((H : ℝ) / 50) := hprod
        _ = (H : ℝ) / 2500 * (H : ℝ) := by ring
    calc ∑ j ∈ Finset.range B,
          (((∑ s ∈ Finset.range H, a j s) - (H : ℝ))
            * ((∑ t ∈ Finset.range H, b j t) - (H : ℝ))) / (H : ℝ)
        ≤ ∑ _j ∈ Finset.range B, (H : ℝ) / 2500 := Finset.sum_le_sum hterm
      _ = (1 / 2500 : ℝ) * ((B * H : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  -- combine
  have hBHr : ((B * H : ℕ) : ℝ) = ((n : ℝ)) / 8 := by
    have h0 : (((B * H * 8 : ℕ)) : ℝ) = ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast hBH8
    have hn2r : ((n : ℕ) : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn2
    push_cast at h0 ⊢
    linarith
  have hfinal : -((n : ℝ)) / 64 ≤
      ∑ j ∈ Finset.range B,
        ((∑ s ∈ Finset.range H, a j s * b j s)
          - ((∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t)) / (H : ℝ)) := by
    rw [hsum_decomp]
    have h2' := hcov
    rw [← hn] at h2'
    linarith [h2', hdefect]
  exact hfinal
