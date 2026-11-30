import Mathlib

-- Dyadic diagonal factor-shell reduction for L-goldbach-farey-matched-semiprime-cofactors.
-- Context from Discussion 3819 and task brief: the matched least-factor strip has exponent width
-- proportional to 1 / log n, whereas the earlier cut Cut0a16880901a85fef212b1f33 assumed a uniform
-- constant ratio against all rough semiprime pairs (which fails by a log n factor).
-- Following the task brief, we decompose into disjoint dyadic diagonal factor shells [2^k, 2^(k+1))
-- inside the Type-II window [X^(1/3), X^(2/5)] and aggregate power-saving exceptional sets.
-- child 1 zh: 二进对角最小素因子壳层不交汇集引理：当各壳层下界 2^k 严格大于立方根截断时，各二进壳层内的互素双半素数对计数之和不超过匹配半素数对总计数。
-- child 1 en: Disjoint dyadic least-factor shell aggregation: whenever every shell floor 2^k exceeds the cube-root cutoff, summing the counts of coprime semiprime pairs with both least prime factors in [2^k, 2^(k+1)) over k in K is at most the matched rough semiprime count.
-- child 2 zh: 单二进对角壳层双线性幂节省例外界：在指数段 k 属于 [log₂X/3+2, 2log₂X/5] 内，一致存在正常数 c 与幂节省指数 δ₀，使单壳层双半素数表示数低于 c·n/(log n)⁴ 的偶目标个数不超过 X^(1−δ₀)。
-- child 2 en: Uniform single-shell dyadic bilinear power-saving exceptional bound: uniformly for dyadic shells k in [log₂X/3+2, 2log₂X/5], all but at most X^(1-δ₀) even targets n in [X, 2X] have at least c*n/(log n)^4 coprime semiprime representations with both least factors in [2^k, 2^(k+1)).

theorem Conjectures.Cuts.Cuta604efa9d7b07f7150bb799a
    (h₁ : ∀ (n : ℕ), 64 ≤ n → ∀ (K : Finset ℕ),
      (∀ k ∈ K, ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < 2 ^ k) →
      (∑ k ∈ K, ((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
        u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
        2 ^ k ≤ u.minFac ∧ u.minFac < 2 ^ (k + 1) ∧
        2 ^ k ≤ (n - u).minFac ∧ (n - u).minFac < 2 ^ (k + 1))).card) ≤
      ((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
        u.Coprime n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
        u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
        u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac)).card)
    (h₂ : ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∃ T₀ : ℕ, ∀ (X : ℕ), T₀ ≤ X →
      ∀ k ∈ Finset.Icc (Nat.log 2 X / 3 + 2) (2 * Nat.log 2 X / 5),
        ((((Finset.Icc X (2 * X)).filter Even).filter (fun (n : ℕ) =>
          (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (fun (u : ℕ) =>
            u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
            2 ^ k ≤ u.minFac ∧ u.minFac < 2 ^ (k + 1) ∧
            2 ^ k ≤ (n - u).minFac ∧ (n - u).minFac < 2 ^ (k + 1))).card : ℝ) <
            c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)).card : ℝ) ≤ (X : ℝ) ^ (1 - δ₀)) : (by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  classical
  dsimp only
  rcases h₂ with ⟨c, δ₀, hc, hδ₀, hδ₀1, T₀, hShell⟩
  let M₀ : ℕ := ⌈Real.exp (32 / δ₀ ^ 2)⌉₊
  refine ⟨c / 60, δ₀ / 2, by positivity, by linarith, by linarith, max T₀ (max (2 ^ 90) M₀), ?_⟩
  intro X hX
  have hXT₀ : T₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX90 : 2 ^ 90 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXM₀ : M₀ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX90
  have hXposR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hXpos
  let L : ℕ := Nat.log 2 X
  have hL90 : 90 ≤ L := Nat.le_log_of_pow_le (by norm_num) hX90
  let K : Finset ℕ := Finset.Icc (L / 3 + 2) (2 * L / 5)
  have hKcard_eq : K.card = 2 * L / 5 + 1 - (L / 3 + 2) := Nat.card_Icc _ _
  have hK_lo : L ≤ 30 * K.card := by rw [hKcard_eq]; omega
  have hK_hi : K.card ≤ L := by rw [hKcard_eq]; omega
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at hle
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hep : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right h1 hep.le
      rw [inv_mul_cancel₀ hep.ne'] at hm
      linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  let B : Finset ℕ := (Finset.Icc X (2 * X)).filter Even
  let shell := fun (k n u : ℕ) =>
    u.Coprime n ∧ u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
    2 ^ k ≤ u.minFac ∧ u.minFac < 2 ^ (k + 1) ∧
    2 ^ k ≤ (n - u).minFac ∧ (n - u).minFac < 2 ^ (k + 1)
  let E : ℕ → Finset ℕ := fun k =>
    B.filter (fun (n : ℕ) =>
      (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) <
        c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)
  let good := fun (n u : ℕ) =>
    u.Coprime n ∧ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
    u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac
  let bad := B.filter (fun (n : ℕ) =>
    (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (good n)).card : ℝ) <
      c / 60 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  change (bad.card : ℝ) ≤ (X : ℝ) ^ (1 - δ₀ / 2)
  have hsub : bad ⊆ K.biUnion E := by
    intro n hn
    obtain ⟨hnB, hnbad⟩ := Finset.mem_filter.mp hn
    have hnIcc : n ∈ Finset.Icc X (2 * X) := (Finset.mem_filter.mp hnB).1
    obtain ⟨hnX, hn2X⟩ := Finset.mem_Icc.mp hnIcc
    have hn64 : 64 ≤ n := le_trans (by norm_num : 64 ≤ 2 ^ 90) (le_trans hX90 hnX)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hXL : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have hn_pow : n < 2 ^ (L + 2) := by
      have : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
      omega
    have hlogn_le : Real.log (n : ℝ) ≤ 60 * (K.card : ℝ) := by
      have hnR_le : (n : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by exact_mod_cast hn_pow.le
      have hl1 : Real.log (n : ℝ) ≤ ((L + 2 : ℕ) : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) hnR_le
        rwa [Real.log_pow] at h
      have hl2 : ((L + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((L + 2 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le
      have hl3 : (L + 2 : ℕ) ≤ 60 * K.card := by omega
      have hl4 : ((L + 2 : ℕ) : ℝ) ≤ 60 * (K.card : ℝ) := by exact_mod_cast hl3
      linarith
    have hZ : ∀ k ∈ K, ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < 2 ^ k := by
      intro k hk
      have hk1 : L / 3 + 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h3k : L + 2 ≤ 3 * k := by omega
      have hn_lt3 : n < (2 ^ k) ^ 3 := by
        have hpow_le : 2 ^ (L + 2) ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) h3k
        have hpow_eq : 2 ^ (3 * k) = (2 ^ k) ^ 3 := by ring
        omega
      have hnR_lt : (n : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ (3 : ℕ) := by exact_mod_cast hn_lt3
      apply (Nat.floor_lt (by positivity)).mpr
      calc (n : ℝ) ^ (1 / 3 : ℝ)
          < (((2 ^ k : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow (Nat.cast_nonneg n) hnR_lt (by norm_num)
        _ = ((2 ^ k : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    have hall : ∀ k ∈ K,
        c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤
          (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) := by
      intro k hk
      by_contra hlt
      have hlt' : (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) <
          c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := lt_of_not_ge hlt
      exact hnot ⟨k, hk, Finset.mem_filter.mpr ⟨hnB, hlt'⟩⟩
    have hsum_lo : (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) ≤
        ∑ k ∈ K, (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) := by
      calc (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4)
          = ∑ _k ∈ K, (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ K, (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) :=
            Finset.sum_le_sum hall
    have h1_cast :
        (∑ k ∈ K, (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ)) ≤
          (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (good n)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (h₁ n hn64 K hZ)
    have hstep : c / 60 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
        (K.card : ℝ) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) := by
      have hrew : c / 60 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 =
          (Real.log (n : ℝ) / 60) * (c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) := by
        have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
        field_simp
      rw [hrew]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    linarith
  have hcard_union : (bad.card : ℝ) ≤ (K.card : ℝ) * (X : ℝ) ^ (1 - δ₀) := by
    have hu1 : bad.card ≤ (K.biUnion E).card := Finset.card_le_card hsub
    have hu2 : (K.biUnion E).card ≤ ∑ k ∈ K, (E k).card := Finset.card_biUnion_le
    have hu3 : (bad.card : ℝ) ≤ ∑ k ∈ K, ((E k).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (le_trans hu1 hu2)
    have hu4 : ∑ k ∈ K, ((E k).card : ℝ) ≤ ∑ _k ∈ K, (X : ℝ) ^ (1 - δ₀) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk_bound := hShell X hXT₀ k hk
      have hE_eq : E k = ((Finset.Icc X (2 * X)).filter Even).filter (fun (n : ℕ) =>
          (((Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter (shell k n)).card : ℝ) <
            c * (n : ℝ) / (Real.log (n : ℝ)) ^ 4) := by
        ext n; simp [E, B]
      rwa [hE_eq]
    rw [Finset.sum_const, nsmul_eq_mul] at hu4
    exact le_trans hu3 hu4
  have hK_rpow : (K.card : ℝ) ≤ (X : ℝ) ^ (δ₀ / 2) := by
    have hpowL : (2 : ℝ) ^ L ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hXpos)
    have hL_logX : (L : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hl := Real.log_le_log (by positivity) hpowL
      rw [Real.log_pow] at hl
      have := mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg L)
      linarith
    have hlogX_big : 32 / δ₀ ^ 2 ≤ Real.log (X : ℝ) := by
      have hexp : Real.exp (32 / δ₀ ^ 2) ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hXM₀)
      have hl := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hl
    have h32_pos : 0 < 32 / δ₀ ^ 2 := by positivity
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le h32_pos hlogX_big
    set u : ℝ := (δ₀ / 2) * Real.log (X : ℝ)
    have hu_nonneg : 0 ≤ u := by positivity
    have hexp_half : u / 2 ≤ Real.exp (u / 2) := by
      linarith [Real.add_one_le_exp (u / 2)]
    have hexp_sq : u ^ 2 / 4 ≤ (X : ℝ) ^ (δ₀ / 2) := by
      have hsq : (u / 2) * (u / 2) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
        mul_self_le_mul_self (by positivity) hexp_half
      have heq1 : (u / 2) * (u / 2) = u ^ 2 / 4 := by ring
      have heq2 : Real.exp (u / 2) * Real.exp (u / 2) = (X : ℝ) ^ (δ₀ / 2) := by
        rw [← Real.exp_add, show u / 2 + u / 2 = u by ring, Real.rpow_def_of_pos hXposR]
        dsimp [u]
        ring_nf
      linarith
    have h2log_le : 2 * Real.log (X : ℝ) ≤ u ^ 2 / 4 := by
      have hrew : u ^ 2 / 4 = ((δ₀ ^ 2 / 32) * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) := by
        dsimp [u]
        ring
      rw [hrew]
      have h1le : 1 ≤ (δ₀ ^ 2 / 32) * Real.log (X : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div (by norm_num : (0 : ℝ) < 32)]
        have hm := mul_le_mul_of_nonneg_left hlogX_big (sq_nonneg δ₀)
        have hcancel : δ₀ ^ 2 * (32 / δ₀ ^ 2) = 32 := by
          field_simp [ne_of_gt hδ₀]
        linarith
      nlinarith
    have hKL : (K.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hK_hi
    linarith
  calc (bad.card : ℝ)
      ≤ (K.card : ℝ) * (X : ℝ) ^ (1 - δ₀) := hcard_union
    _ ≤ (X : ℝ) ^ (δ₀ / 2) * (X : ℝ) ^ (1 - δ₀) :=
        mul_le_mul_of_nonneg_right hK_rpow (Real.rpow_nonneg hXposR.le _)
    _ = (X : ℝ) ^ (1 - δ₀ / 2) := by
        rw [← Real.rpow_add hXposR]
        congr 1
        ring
