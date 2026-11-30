import Mathlib

-- child 1 zh: 截断陈奇异级数的四次对数一致上界
-- child 1 en: Uniform quartic-log upper bound for the truncated Chen singular series
-- child 2 zh: 二进区间内低于四次对数阈值的双陈表示例外集幂次节省
-- child 2 en: Power-saving exceptional set for dyadic targets below the quartic-log two-Chen threshold

theorem Conjectures.Cuts.Cut19cfa8db9e69d22964038b26
    (h_series :
      ∃ (X0 : ℕ), ∀ (X n : ℕ), X0 ≤ X →
        (27 / 2 : ℝ) * ∏ p ∈ Finset.Ico (5 : ℕ) (Nat.log (2 : ℕ) (X + (2 : ℕ))) with Nat.Prime p,
          ((1 : ℝ) - (↑[(0 : ℕ), p - (2 : ℕ), n % p, (n + (2 : ℕ)) % p].toFinset.card : ℝ) / (↑p : ℝ)) /
            ((1 : ℝ) - (1 : ℝ) / (↑p : ℝ)) ^ (4 : ℕ) ≤
          ((Nat.log (2 : ℕ) (X + (2 : ℕ)) : ℝ)) ^ (4 : ℕ))
    (h_except :
      let isChen : ℕ → Prop := fun (m : ℕ) => Nat.Prime m ∧ (m + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      have win : ℕ → Finset ℕ := fun (X : ℕ) => {a ∈ Finset.Icc (1 : ℕ) X | (2 : ℕ) * X ≤ a ^ (2 : ℕ) ∧ a ^ (3 : ℕ) ≤ X ^ (2 : ℕ)};
      have rep : ℕ → ℕ → ℕ := fun (X n : ℕ) => {a ∈ win X | a ≤ n ∧ isChen a ∧ isChen (n - a)}.card;
      have targets : ℕ → Finset ℕ := fun (X : ℕ) => {n ∈ Finset.Icc X ((2 : ℕ) * X) | n % (6 : ℕ) = (4 : ℕ)};
      have scale : ℕ → ℝ := fun (X : ℕ) => ((1 : ℝ) + (↑(win X).card : ℝ)) / ((↑X : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ);
      ∃ (δ : ℝ) (C : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ (0 : ℝ) < C ∧ ∃ (X0 : ℕ), ∀ (X : ℕ), X0 ≤ X →
        ∃ E ⊆ targets X,
          (∀ n ∈ targets X, n ∉ E → ((Nat.log (2 : ℕ) (X + (2 : ℕ)) : ℝ)) ^ (4 : ℕ) * scale X ≤ (↑(rep X n) : ℝ)) ∧
          (↑E.card : ℝ) ≤ C * (↑X : ℝ) ^ ((1 : ℝ) - δ)) :
    (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(x3 x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - (↑(x4 x7 x8) : ℝ) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, x7 x11 x13 ^ (2 : ℕ) ≤ x9 * (↑x11 : ℝ) ^ ((1 : ℝ) - x8)) := by
  have hreduce :
      ∀ (S : ℕ → ℕ → ℝ) (rep : ℕ → ℕ → ℕ) (targets : ℕ → Finset ℕ) (scale : ℕ → ℝ),
        (∀ X : ℕ, (0 : ℝ) < scale X) →
        (∃ X1 : ℕ, ∀ X n : ℕ, X1 ≤ X →
          S (Nat.log (2 : ℕ) (X + (2 : ℕ))) n ≤ ((Nat.log (2 : ℕ) (X + (2 : ℕ)) : ℝ)) ^ (4 : ℕ)) →
        (∃ (δ C : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ (0 : ℝ) < C ∧ ∃ X2 : ℕ, ∀ X : ℕ, X2 ≤ X →
          ∃ E ⊆ targets X,
            (∀ n ∈ targets X, n ∉ E → ((Nat.log (2 : ℕ) (X + (2 : ℕ)) : ℝ)) ^ (4 : ℕ) * scale X ≤ (↑(rep X n) : ℝ)) ∧
            (↑E.card : ℝ) ≤ C * (↑X : ℝ) ^ ((1 : ℝ) - δ)) →
        ∃ (δ' C' : ℝ), (0 : ℝ) < δ' ∧ δ' < (1 : ℝ) ∧ (0 : ℝ) < C' ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
          ∑ n ∈ targets X, (Max.max (0 : ℝ) (S (Nat.log (2 : ℕ) (X + (2 : ℕ))) n - (↑(rep X n) : ℝ) / scale X)) ^ (2 : ℕ) ≤
            C' * (↑X : ℝ) ^ ((1 : ℝ) - δ') := by
    intro S rep targets scale hscale hS0 hE0
    obtain ⟨X1, hS⟩ := hS0
    obtain ⟨δ, C, hδ0, hδ1, hC0, X2, hE⟩ := hE0
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hδ16 : (0 : ℝ) < δ / 16 := by linarith
    set K : ℝ := (2 : ℝ) ^ (δ / 16) / ((δ / 16) * Real.log 2) with hKdef
    have hKpos : (0 : ℝ) < K := by
      rw [hKdef]
      positivity
    refine ⟨δ / 2, C * K ^ (8 : ℕ), by linarith, by linarith, by positivity, max (max X1 X2) 2, ?_⟩
    intro X hX
    have hX1 : X1 ≤ X := le_trans (le_trans (le_max_left X1 X2) (le_max_left _ 2)) hX
    have hX2 : X2 ≤ X := le_trans (le_trans (le_max_right X1 X2) (le_max_left _ 2)) hX
    have hXge2 : 2 ≤ X := le_trans (le_max_right _ 2) hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    obtain ⟨E, hEsub, hEgood, hEcard⟩ := hE X hX2
    set L : ℝ := (Nat.log 2 (X + 2) : ℝ) with hLdef
    have hLnonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hscaleX : (0 : ℝ) < scale X := hscale X
    have hsum_eq :
        ∑ n ∈ targets X,
          (Max.max (0 : ℝ) (S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X)) ^ (2 : ℕ) =
        ∑ n ∈ E,
          (Max.max (0 : ℝ) (S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X)) ^ (2 : ℕ) := by
      symm
      apply Finset.sum_subset hEsub
      intro n hn hnE
      have hgood : L ^ (4 : ℕ) * scale X ≤ (↑(rep X n) : ℝ) := hEgood n hn hnE
      have hser : S (Nat.log 2 (X + 2)) n ≤ L ^ (4 : ℕ) := hS X n hX1
      have hdiv : L ^ (4 : ℕ) ≤ (↑(rep X n) : ℝ) / scale X := (le_div_iff₀ hscaleX).2 hgood
      have hle0 : S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X ≤ 0 := by linarith
      rw [max_eq_left hle0]
      norm_num
    have hsum_le :
        ∑ n ∈ E,
          (Max.max (0 : ℝ) (S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X)) ^ (2 : ℕ) ≤
        (↑E.card : ℝ) * L ^ (8 : ℕ) := by
      calc
        _ ≤ ∑ _n ∈ E, L ^ (8 : ℕ) := by
          apply Finset.sum_le_sum
          intro n _
          have hser : S (Nat.log 2 (X + 2)) n ≤ L ^ (4 : ℕ) := hS X n hX1
          have hrep_nonneg : (0 : ℝ) ≤ (↑(rep X n) : ℝ) / scale X :=
            div_nonneg (Nat.cast_nonneg _) hscaleX.le
          have hdef_le :
              Max.max (0 : ℝ) (S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X) ≤ L ^ (4 : ℕ) :=
            max_le (by positivity) (by linarith)
          have hsq :
              (Max.max (0 : ℝ) (S (Nat.log 2 (X + 2)) n - (↑(rep X n) : ℝ) / scale X)) ^ (2 : ℕ) ≤
                (L ^ (4 : ℕ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (le_max_left _ _) hdef_le 2
          calc
            _ ≤ (L ^ (4 : ℕ)) ^ (2 : ℕ) := hsq
            _ = L ^ (8 : ℕ) := by ring
        _ = (↑E.card : ℝ) * L ^ (8 : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hL_le : L ≤ K * (↑X : ℝ) ^ (δ / 16) := by
      have hpow : ((2 : ℝ) ^ (Nat.log 2 (X + 2))) ≤ (↑X : ℝ) + (2 : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X + 2 ≠ 0)
      have hlog_le : L * Real.log 2 ≤ Real.log ((↑X : ℝ) + (2 : ℝ)) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (X + 2))) hpow
        rw [Real.log_pow] at h1
        simpa [hLdef] using h1
      have hrpow1 : Real.log ((↑X : ℝ) + (2 : ℝ)) ≤ ((↑X : ℝ) + (2 : ℝ)) ^ (δ / 16) / (δ / 16) :=
        Real.log_le_rpow_div (by positivity) hδ16
      have hx2_le : (↑X : ℝ) + (2 : ℝ) ≤ (2 : ℝ) * (↑X : ℝ) := by
        have : (2 : ℝ) ≤ (↑X : ℝ) := by exact_mod_cast hXge2
        linarith
      have hrpow2 : ((↑X : ℝ) + (2 : ℝ)) ^ (δ / 16) ≤ ((2 : ℝ) * (↑X : ℝ)) ^ (δ / 16) :=
        Real.rpow_le_rpow (by positivity) hx2_le hδ16.le
      have hrpow3 : ((2 : ℝ) * (↑X : ℝ)) ^ (δ / 16) = (2 : ℝ) ^ (δ / 16) * (↑X : ℝ) ^ (δ / 16) :=
        Real.mul_rpow (by positivity) hXpos.le
      have hlog_bound : L * Real.log 2 ≤ (2 : ℝ) ^ (δ / 16) * (↑X : ℝ) ^ (δ / 16) / (δ / 16) := by
        have hdiv_le : ((↑X : ℝ) + (2 : ℝ)) ^ (δ / 16) / (δ / 16) ≤
            (2 : ℝ) ^ (δ / 16) * (↑X : ℝ) ^ (δ / 16) / (δ / 16) := by
          rw [← hrpow3]
          exact div_le_div_of_nonneg_right hrpow2 hδ16.le
        exact hlog_le.trans (hrpow1.trans hdiv_le)
      rw [hKdef]
      have hstep := (le_div_iff₀ hlog2).2 hlog_bound
      have hδ16ne : δ / 16 ≠ 0 := hδ16.ne'
      have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
      calc
        L ≤ (2 : ℝ) ^ (δ / 16) * (↑X : ℝ) ^ (δ / 16) / (δ / 16) / Real.log 2 := hstep
        _ = (2 : ℝ) ^ (δ / 16) / ((δ / 16) * Real.log 2) * (↑X : ℝ) ^ (δ / 16) := by
          field_simp [hδ16ne, hlog2ne]
    have hL8 : L ^ (8 : ℕ) ≤ K ^ (8 : ℕ) * (↑X : ℝ) ^ (δ / 2) := by
      have h1 : L ^ (8 : ℕ) ≤ (K * (↑X : ℝ) ^ (δ / 16)) ^ (8 : ℕ) :=
        pow_le_pow_left₀ hLnonneg hL_le 8
      have h2 : (K * (↑X : ℝ) ^ (δ / 16)) ^ (8 : ℕ) = K ^ (8 : ℕ) * ((↑X : ℝ) ^ (δ / 16)) ^ (8 : ℕ) :=
        mul_pow K ((↑X : ℝ) ^ (δ / 16)) 8
      have h3 : ((↑X : ℝ) ^ (δ / 16)) ^ (8 : ℕ) = (↑X : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_mul_natCast hXpos.le]
        congr 1
        push_cast
        ring
      exact h1.trans (by rw [h2, h3])
    have hfinal :
        (↑E.card : ℝ) * L ^ (8 : ℕ) ≤ C * K ^ (8 : ℕ) * (↑X : ℝ) ^ ((1 : ℝ) - δ / 2) := by
      have hmul :
          (↑E.card : ℝ) * L ^ (8 : ℕ) ≤
            (C * (↑X : ℝ) ^ ((1 : ℝ) - δ)) * (K ^ (8 : ℕ) * (↑X : ℝ) ^ (δ / 2)) :=
        mul_le_mul hEcard hL8 (by positivity) (by positivity)
      have hexp :
          (↑X : ℝ) ^ ((1 : ℝ) - δ) * (↑X : ℝ) ^ (δ / 2) = (↑X : ℝ) ^ ((1 : ℝ) - δ / 2) := by
        rw [← Real.rpow_add hXpos]
        congr 1
        ring
      calc
        (↑E.card : ℝ) * L ^ (8 : ℕ)
            ≤ (C * (↑X : ℝ) ^ ((1 : ℝ) - δ)) * (K ^ (8 : ℕ) * (↑X : ℝ) ^ (δ / 2)) := hmul
        _ = C * K ^ (8 : ℕ) * ((↑X : ℝ) ^ ((1 : ℝ) - δ) * (↑X : ℝ) ^ (δ / 2)) := by ring
        _ = C * K ^ (8 : ℕ) * (↑X : ℝ) ^ ((1 : ℝ) - δ / 2) := by rw [hexp]
    exact hsum_eq.le.trans (hsum_le.trans hfinal)
  let S : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ)
  let isChen : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)
  let win : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}
  let rep : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ win x4 | x6 ≤ x5 ∧ isChen x6 ∧ isChen (x5 - x6)}.card
  let targets : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}
  let scale : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(win x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ)
  exact hreduce S rep targets scale (fun X => by dsimp only [scale]; positivity) h_series h_except
