import Mathlib

-- Dyadic least-factor shell cut of L-goldbach-farey-matched-semiprime-cofactors.
-- Context from task brief and discussion 3819: the matched condition
-- u.minFac <= 2*(n-u).minFac and (n-u).minFac <= 2*u.minFac defines a diagonal
-- strip of exponent width O(1/log n), losing one factor of log n relative to
-- unrestricted rough semiprimes (so a constant-proportion comparison against
-- all rough semiprimes fails). Instead we partition into disjoint dyadic shells
-- (2^k, 2^(k+1)] with 2*X < (2^k)^3 and 16*(2^k)^2 <= X, union-bounding the
-- exceptional sets across the O(log X) shells and absorbing log_2 X into X^(delta/2).
-- child 1 zh: 对每个满足 2X < 2^(3k) 且 16·2^(2k) ≤ X 的二进因子壳 (2^k, 2^(k+1)]，两侧半素数最小素因子同落在该壳内的反射表示数达到 c·n/(log n)^4，例外偶目标数具一致幂节省 X^(1-δ)。
-- child 1 en: Uniform power-saving exceptional bound across admissible dyadic least-factor shells (2^k, 2^(k+1)] with 2*X < (2^k)^3 and 16*(2^k)^2 <= X, giving at least c*n/(log n)^4 representations per shell outside X^(1-delta) even targets.
-- child 2 zh: 可容许二进指标集的基数至少为 c₀·log n，且各二进壳内的配对集合两两不交并全部落在满足两倍匹配与立方根粗糙条件的目标集合内。
-- child 2 en: Admissible dyadic shell indices have cardinality at least c0*log n, and the per-shell representation counts sum below the matched cube-root-rough semiprime count.

theorem Conjectures.Cuts.Cut018ca9428c6f06a903419a18
    (h₁ : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ k : ℕ,
      2 * X < (2 ^ k) ^ 3 → 16 * (2 ^ k) ^ 2 ≤ X →
      ((((Finset.Icc X (2 * X)).filter Even).filter (fun (n : ℕ) =>
        ((((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
          u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
          2 ^ k < u.minFac ∧ u.minFac ≤ 2 ^ (k + 1) ∧
          2 ^ k < (n - u).minFac ∧ (n - u).minFac ≤ 2 ^ (k + 1))).card : ℝ) <
          c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4))).card : ℝ) ≤ (X : ℝ) ^ (1 - δ))
    (h₂ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₀ : ℕ, ∀ X ≥ T₀,
      let K := (Finset.range X).filter (fun (k : ℕ) => 2 * X < (2 ^ k) ^ 3 ∧ 16 * (2 ^ k) ^ 2 ≤ X);
      ∀ n ∈ (Finset.Icc X (2 * X)).filter Even,
        c₀ * Real.log (n : ℝ) ≤ (K.card : ℝ) ∧
        (∑ k ∈ K, (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
          u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
          2 ^ k < u.minFac ∧ u.minFac ≤ 2 ^ (k + 1) ∧
          2 ^ k < (n - u).minFac ∧ (n - u).minFac ≤ 2 ^ (k + 1))).card)) ≤
        (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
          u.Coprime n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
          u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
          u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac)).card)) : (by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  classical
  dsimp only
  rcases h₁ with ⟨c, δ, hc, hδ, hδ1, T₁, hT₁⟩
  rcases h₂ with ⟨c₀, hc₀, T₀, hT₀⟩
  let m : ℕ := ⌈96 / δ ^ 2⌉₊ + 2
  refine ⟨c * c₀, δ / 2, mul_pos hc hc₀, by linarith, by linarith, max (max T₁ T₀) (2 ^ m), ?_⟩
  intro X hX
  have hX_T1 : T₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_T0 : T₀ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_2m : 2 ^ m ≤ X := le_trans (le_max_right _ _) hX
  have hm2 : 2 ≤ m := Nat.le_add_left 2 _
  have h4_le_2m : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  have hX4 : 4 ≤ X := le_trans h4_le_2m hX_2m
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let Z₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let B := fun X : ℕ => (Finset.Icc X (2 * X)).filter Even
  let good := fun n u : ℕ =>
    u.Coprime n ∧ Z₁ n < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
    u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac
  let G := fun n k : ℕ =>
    (I n).filter (fun u : ℕ =>
      u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
      2 ^ k < u.minFac ∧ u.minFac ≤ 2 ^ (k + 1) ∧
      2 ^ k < (n - u).minFac ∧ (n - u).minFac ≤ 2 ^ (k + 1))
  let K := (Finset.range X).filter (fun k : ℕ => 2 * X < (2 ^ k) ^ 3 ∧ 16 * (2 ^ k) ^ 2 ≤ X)
  let badShell := fun k : ℕ =>
    (B X).filter (fun n : ℕ => ((G n k).card : ℝ) < c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)
  let badAll :=
    (B X).filter (fun n : ℕ => (((I n).filter (good n)).card : ℝ) < (c * c₀) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  have hsub_bad : badAll ⊆ K.biUnion badShell := by
    intro n hn
    obtain ⟨hnB, hnlt⟩ := Finset.mem_filter.mp hn
    have hnIcc := (Finset.mem_filter.mp hnB).1
    have hnX : X ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hn4 : 4 ≤ n := le_trans hX4 hnX
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    obtain ⟨hKcard, hGsum⟩ := hT₀ X hX_T0 n hnB
    by_contra hnot
    have hall : ∀ k ∈ K, c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤ ((G n k).card : ℝ) := by
      intro k hkK
      exact le_of_not_gt fun hlt_k =>
        hnot (Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_filter.mpr ⟨hnB, hlt_k⟩⟩)
    have hsum1 : (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) ≤
        ∑ k ∈ K, ((G n k).card : ℝ) := by
      calc (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)
          = ∑ _k ∈ K, (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ K, ((G n k).card : ℝ) := Finset.sum_le_sum hall
    have hsum2 : ∑ k ∈ K, ((G n k).card : ℝ) ≤ (((I n).filter (good n)).card : ℝ) := by
      exact_mod_cast hGsum
    have hstep0 : (c₀ * Real.log (n : ℝ)) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) ≤
        (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_right hKcard (by positivity)
    have hident : (c₀ * Real.log (n : ℝ)) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) =
        (c * c₀) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn
      field_simp [hne]
    linarith [hstep0, hsum1, hsum2, hident, hnlt]
  have hcard_union : (badAll.card : ℝ) ≤ (K.card : ℝ) * (X : ℝ) ^ (1 - δ) := by
    have hnat : badAll.card ≤ ∑ k ∈ K, (badShell k).card :=
      le_trans (Finset.card_le_card hsub_bad) Finset.card_biUnion_le
    calc (badAll.card : ℝ)
        ≤ ((∑ k ∈ K, (badShell k).card : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∑ k ∈ K, ((badShell k).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _k ∈ K, (X : ℝ) ^ (1 - δ) := by
          refine Finset.sum_le_sum fun k hkK => ?_
          obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hkK
          exact hT₁ X hX_T1 k hk1 hk2
      _ = (K.card : ℝ) * (X : ℝ) ^ (1 - δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK_sub : K ⊆ Finset.range (Nat.log 2 X + 1) := by
    intro k hkK
    obtain ⟨_, _, hk2⟩ := Finset.mem_filter.mp hkK
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2k_le_X : 2 ^ k ≤ X := by nlinarith
    have hlt_pow : 2 ^ k < 2 ^ (Nat.log 2 X + 1) :=
      lt_of_le_of_lt h2k_le_X (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X)
    have hklt : k < Nat.log 2 X + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
    exact Finset.mem_range.mpr hklt
  have hK_le_log : (K.card : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
    have hcard_nat : K.card ≤ Nat.log 2 X + 1 := by
      simpa [Finset.card_range] using Finset.card_le_card hK_sub
    exact_mod_cast hcard_nat
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hnatlog_le : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 X)) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hpow_le
    simpa [Real.log_pow] using h1
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h4X : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    have hlog4 : Real.log 4 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h4X
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  have hK_le_3log : (K.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hn1 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    have hn2 : ((Nat.log 2 X + 1 : ℕ) : ℝ) = (Nat.log 2 X : ℝ) + 1 := by push_cast; ring
    linarith
  have hexp1 : (δ / 4) * Real.log (X : ℝ) + 1 ≤ (X : ℝ) ^ (δ / 4) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm (Real.log (X : ℝ)) (δ / 4)]
    exact Real.add_one_le_exp _
  have hlog_le_rpow : Real.log (X : ℝ) ≤ (4 / δ) * (X : ℝ) ^ (δ / 4) := by
    have hpos4 : 0 < δ / 4 := by positivity
    have h1 : (δ / 4) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (δ / 4) := by linarith
    have h2 : (4 / δ) * ((δ / 4) * Real.log (X : ℝ)) ≤ (4 / δ) * (X : ℝ) ^ (δ / 4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (4 / δ) * ((δ / 4) * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
      field_simp [ne_of_gt hδ]
    linarith
  have hK_step1 : (K.card : ℝ) ≤ (12 / δ) * (X : ℝ) ^ (δ / 4) := by
    calc (K.card : ℝ) ≤ 3 * Real.log (X : ℝ) := hK_le_3log
      _ ≤ 3 * ((4 / δ) * (X : ℝ) ^ (δ / 4)) :=
          mul_le_mul_of_nonneg_left hlog_le_rpow (by norm_num)
      _ = (12 / δ) * (X : ℝ) ^ (δ / 4) := by ring
  have h12_le_rpow : 12 / δ ≤ (X : ℝ) ^ (δ / 4) := by
    have hm_ge : 96 / δ ^ 2 ≤ (m : ℝ) := by
      have hm_nat : ⌈96 / δ ^ 2⌉₊ ≤ m := Nat.le_add_right _ 2
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hm_nat)
    have h2m_le_X : (2 : ℝ) ^ m ≤ (X : ℝ) := by exact_mod_cast hX_2m
    have hlog_2m : (m : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by positivity) h2m_le_X
      simpa [Real.log_pow] using h1
    have hlog_big : 48 / δ ^ 2 ≤ Real.log (X : ℝ) := by
      have hhalf : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg m)
      have h48 : 48 / δ ^ 2 ≤ (m : ℝ) * (1 / 2) := by
        have : 96 / δ ^ 2 * (1 / 2) = 48 / δ ^ 2 := by ring
        linarith [mul_le_mul_of_nonneg_right hm_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have h12_le : 12 / δ ≤ (δ / 4) * Real.log (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_big (by positivity : 0 ≤ δ / 4)
      have heq : (δ / 4) * (48 / δ ^ 2) = 12 / δ := by
        field_simp [ne_of_gt hδ]
        ring
      linarith
    linarith [hexp1, h12_le]
  have hK_le_rpow : (K.card : ℝ) ≤ (X : ℝ) ^ (δ / 2) := by
    have hrpow_nonneg : 0 ≤ (X : ℝ) ^ (δ / 4) := Real.rpow_nonneg hXpos.le _
    calc (K.card : ℝ) ≤ (12 / δ) * (X : ℝ) ^ (δ / 4) := hK_step1
      _ ≤ (X : ℝ) ^ (δ / 4) * (X : ℝ) ^ (δ / 4) :=
          mul_le_mul_of_nonneg_right h12_le_rpow hrpow_nonneg
      _ = (X : ℝ) ^ (δ / 4 + δ / 4) := (Real.rpow_add hXpos _ _).symm
      _ = (X : ℝ) ^ (δ / 2) := by ring_nf
  calc (badAll.card : ℝ)
      ≤ (K.card : ℝ) * (X : ℝ) ^ (1 - δ) := hcard_union
    _ ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right hK_le_rpow (Real.rpow_nonneg hXpos.le _)
    _ = (X : ℝ) ^ (δ / 2 + (1 - δ)) := (Real.rpow_add hXpos _ _).symm
    _ = (X : ℝ) ^ (1 - δ / 2) := by ring_nf
