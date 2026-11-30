import Mathlib

-- child 1 zh: 在二进区间 [Y, 2Y] 上将模 6 余 4 的平衡陈素数对表示归约为压缩指标 k = (n - 10) / 6 在对称反射短窗内的配对存在性。
-- child 1 en: On a dyadic block [Y, 2Y], reduce balanced Chen-prime representations for targets congruent to 4 modulo 6 to finding a compressed witness in the symmetric reflected window of half-width sqrt(Y) / 12.
-- child 2 zh: 对任意素数 l 与任意压缩目标指标 k，证明四个反射筛线性形式之积模 l 至少在一个剩余类上非零。
-- child 2 en: For every prime l and every compressed target index k, prove that the product of the four reflected Chen linear forms is nonvanishing modulo l on at least one residue class.
-- child 3 zh: 在局部无障碍条件下，对二进区间 [Y, 2Y] 内对称反射短窗中缺失陈素数配对的模 6 余 4 例外目标给出带常数的幂节省上界。
-- child 3 en: Assuming local nonvanishing, bound the number of targets congruent to 4 modulo 6 in [Y, 2Y] that miss a reflected-window Chen pair by C * Y ^ (1 - delta_0).

theorem Conjectures.Cuts.Cutc4f10c97e4acb8a2725b608c
    (h₁ : let ch := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2;
      ∀ (Y n : ℕ), 10 ≤ Y → Y ≤ n → n ≤ 2 * Y → n % 6 = 4 →
        let k : ℕ := (n - 10) / 6;
        let r : ℕ := Nat.sqrt Y / 12;
        (∃ u ∈ Finset.Icc ((k + 1) / 2 - r) (k / 2 + r),
          u ≤ k ∧ ch (6 * u + 5) ∧ ch (6 * (k - u) + 5)) →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
          (p + 2).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ 2 ∧
          (p - q) ^ 2 ≤ n ∧ (q - p) ^ 2 ≤ n)
    (h₂ : ∀ (ℓ k : ℕ), Nat.Prime ℓ →
      ∃ u ∈ Finset.range ℓ,
        ¬ (ℓ ∣ (6 * u + 5) * (6 * u + 7) * (6 * (k + ℓ - u) + 5) * (6 * (k + ℓ - u) + 7)))
    (h₃ : let ch := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2;
      (∀ (ℓ k : ℕ), Nat.Prime ℓ →
        ∃ u ∈ Finset.range ℓ,
          ¬ (ℓ ∣ (6 * u + 5) * (6 * u + 7) * (6 * (k + ℓ - u) + 5) * (6 * (k + ℓ - u) + 7))) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
        let r : ℕ := Nat.sqrt Y / 12;
        let miss := fun n : ℕ => n % 6 = 4 ∧
          ((Finset.Icc (((n - 10) / 6 + 1) / 2 - r) (((n - 10) / 6) / 2 + r)).filter
            (fun u => u ≤ (n - 10) / 6 ∧ ch (6 * u + 5) ∧ ch (6 * ((n - 10) / 6 - u) + 5))).card = 0;
        (((Finset.Icc Y (2 * Y)).filter miss).card : ℝ) ≤ C * (Y : ℝ) ^ (1 - δ₀)) :
    (let bad := fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (p+2).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 2 ∧ (p-q)^2 ≤ n ∧ (q-p)^2 ≤ n; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  intro bad
  let ch : ℕ → Prop := fun p => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, C, hC_pos, Y₀, hDyadic⟩ := h₃ h₂
  let s : ℝ := 1 - δ₀
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let q : ℝ := (2 : ℝ) ^ s
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) hs_pos
  have hqm : 0 < q - 1 := by linarith
  let M₀ : ℕ := max Y₀ 10
  let j₀ : ℕ := Nat.log 2 M₀ + 1
  have hM₀_lt : M₀ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M₀
  have hY₀_le_pow : Y₀ ≤ 2 ^ j₀ := le_trans (le_max_left _ _) (Nat.le_of_lt hM₀_lt)
  have h10_le_pow : 10 ≤ 2 ^ j₀ := le_trans (le_max_right _ _) (Nat.le_of_lt hM₀_lt)
  let K : ℝ := ((2 ^ j₀ : ℕ) : ℝ) + C * q / (q - 1) + 1
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    have h1 : (0 : ℝ) ≤ ((2 ^ j₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ C * q / (q - 1) := by positivity
    linarith
  let m : ℕ := ⌈2 / δ₀⌉₊ + 1
  let B : ℕ := ⌈K⌉₊ + 2
  let X₀ : ℕ := max (2 ^ j₀) (B ^ m)
  refine ⟨δ₀ / 2, by linarith, by linarith, X₀, fun X hX => ?_⟩
  have hX_ge_pow : 2 ^ j₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge_Bm : B ^ m ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos_nat : 0 < X := lt_of_lt_of_le (by omega : 0 < 10) (le_trans h10_le_pow hX_ge_pow)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos_nat
  let L : ℕ := Nat.log 2 X
  have hj₀_le_L : j₀ ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hX_ge_pow
  have h2L_le_X : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (Nat.ne_of_gt hX_pos_nat)
  let FB := @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)
  let initSet : Finset ℕ := Finset.Ico 0 (2 ^ j₀)
  let missAt : ℕ → ℕ → Prop := fun Y n => n % 6 = 4 ∧
    ((Finset.Icc (((n - 10) / 6 + 1) / 2 - Nat.sqrt Y / 12) (((n - 10) / 6) / 2 + Nat.sqrt Y / 12)).filter
      (fun u => u ≤ (n - 10) / 6 ∧ ch (6 * u + 5) ∧ ch (6 * ((n - 10) / 6 - u) + 5))).card = 0
  let blk : ℕ → Finset ℕ := fun j => (Finset.Icc (2 ^ j) (2 * 2 ^ j)).filter (missAt (2 ^ j))
  have hsub : FB ⊆ initSet ∪ (Finset.Ico j₀ (L + 1)).biUnion blk := by
    intro n hn
    have hn_mem : n ∈ Finset.Icc 4 X ∧ bad n :=
      (@Finset.mem_filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X) n).mp hn
    obtain ⟨hnIcc, hn6, hno_rep⟩ := hn_mem
    have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
    have hn_ge4 : 4 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    by_cases hsmall : n < 2 ^ j₀
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨Nat.zero_le n, hsmall⟩)
    · apply Finset.mem_union_right
      have hn_ge_pow : 2 ^ j₀ ≤ n := not_lt.mp hsmall
      let j : ℕ := Nat.log 2 n
      have hj_ge : j₀ ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) hn_ge_pow
      have hj_le : j ≤ L := Nat.log_mono_right hn_le_X
      have hj_mem : j ∈ Finset.Ico j₀ (L + 1) := Finset.mem_Ico.mpr ⟨hj_ge, Nat.lt_succ_of_le hj_le⟩
      refine Finset.mem_biUnion.mpr ⟨j, hj_mem, ?_⟩
      have h2j_le_n : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hn_lt_succ : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hn_le_2pow : n ≤ 2 * 2 ^ j := by
        rw [pow_succ'] at hn_lt_succ
        omega
      have h10_le_2j : 10 ≤ 2 ^ j :=
        le_trans h10_le_pow (Nat.pow_le_pow_right (by decide : 0 < 2) hj_ge)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2j_le_n, hn_le_2pow⟩, hn6, ?_⟩
      by_contra hcard_ne
      have hpos : 0 < ((Finset.Icc (((n - 10) / 6 + 1) / 2 - Nat.sqrt (2 ^ j) / 12)
          (((n - 10) / 6) / 2 + Nat.sqrt (2 ^ j) / 12)).filter
          (fun u => u ≤ (n - 10) / 6 ∧ ch (6 * u + 5) ∧ ch (6 * ((n - 10) / 6 - u) + 5))).card :=
        Nat.pos_of_ne_zero hcard_ne
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨huIcc, hu_le, hch1, hch2⟩ := Finset.mem_filter.mp hu
      have hrep := h₁ (2 ^ j) n h10_le_2j h2j_le_n hn_le_2pow hn6 ⟨u, huIcc, hu_le, hch1, hch2⟩
      exact hno_rep hrep
  have hcard_nat : FB.card ≤ initSet.card + ∑ j ∈ Finset.Ico j₀ (L + 1), (blk j).card := by
    calc
      FB.card ≤ (initSet ∪ (Finset.Ico j₀ (L + 1)).biUnion blk).card := Finset.card_le_card hsub
      _ ≤ initSet.card + ((Finset.Ico j₀ (L + 1)).biUnion blk).card := Finset.card_union_le _ _
      _ ≤ initSet.card + ∑ j ∈ Finset.Ico j₀ (L + 1), (blk j).card :=
        Nat.add_le_add_left (Finset.card_biUnion_le) _
  have hinit_card : (initSet.card : ℝ) = ((2 ^ j₀ : ℕ) : ℝ) := by
    simp [initSet]
  have hblk_bound : ∀ j ∈ Finset.Ico j₀ (L + 1), ((blk j).card : ℝ) ≤ C * q ^ j := by
    intro j hj
    have hj_ge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hY₀_le_2j : Y₀ ≤ 2 ^ j :=
      le_trans hY₀_le_pow (Nat.pow_le_pow_right (by decide : 0 < 2) hj_ge)
    have hdy := hDyadic (2 ^ j) hY₀_le_2j
    have hpow_eq : ((2 ^ j : ℕ) : ℝ) ^ s = q ^ j := by
      dsimp only [q]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ s) j,
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [blk, missAt, s, hpow_eq] using hdy
  have hsum_le_range :
      (∑ j ∈ Finset.Ico j₀ (L + 1), ((blk j).card : ℝ)) ≤
        C * ∑ j ∈ Finset.range (L + 1), q ^ j := by
    calc
      (∑ j ∈ Finset.Ico j₀ (L + 1), ((blk j).card : ℝ))
          ≤ ∑ j ∈ Finset.Ico j₀ (L + 1), C * q ^ j := Finset.sum_le_sum hblk_bound
      _ ≤ ∑ j ∈ Finset.range (L + 1), C * q ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ = C * ∑ j ∈ Finset.range (L + 1), q ^ j := (Finset.mul_sum _ _ _).symm
  have hgeom : C * (∑ j ∈ Finset.range (L + 1), q ^ j) ≤ (C * q / (q - 1)) * (X : ℝ) ^ s := by
    rw [geom_sum_eq (ne_of_gt hq1), pow_succ']
    have h1 : (q * q ^ L - 1) / (q - 1) ≤ (q * q ^ L) / (q - 1) :=
      div_le_div_of_nonneg_right (by linarith) hqm.le
    have hqL_eq : q ^ L = ((2 ^ L : ℕ) : ℝ) ^ s := by
      dsimp only [q]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) L,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ s) L,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hqL_le : q ^ L ≤ (X : ℝ) ^ s := by
      rw [hqL_eq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2L_le_X) hs_pos.le
    calc
      C * ((q * q ^ L - 1) / (q - 1)) ≤ C * ((q * q ^ L) / (q - 1)) :=
        mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = (C * q / (q - 1)) * q ^ L := by ring
      _ ≤ (C * q / (q - 1)) * (X : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left hqL_le (by positivity)
  have hFB_le_KX : (FB.card : ℝ) ≤ K * (X : ℝ) ^ s := by
    have hcast : (FB.card : ℝ) ≤ (initSet.card : ℝ) + ∑ j ∈ Finset.Ico j₀ (L + 1), ((blk j).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hXs_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ s := by
      have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hX_pos_nat)
      exact Real.one_le_rpow h1X hs_pos.le
    have hinit_le : ((2 ^ j₀ : ℕ) : ℝ) ≤ ((2 ^ j₀ : ℕ) : ℝ) * (X : ℝ) ^ s := by
      have hnn : (0 : ℝ) ≤ ((2 ^ j₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      (FB.card : ℝ) ≤ ((2 ^ j₀ : ℕ) : ℝ) + ∑ j ∈ Finset.Ico j₀ (L + 1), ((blk j).card : ℝ) := by
        rwa [hinit_card] at hcast
      _ ≤ ((2 ^ j₀ : ℕ) : ℝ) * (X : ℝ) ^ s + (C * q / (q - 1)) * (X : ℝ) ^ s := add_le_add
        hinit_le (le_trans hsum_le_range hgeom)
      _ ≤ K * (X : ℝ) ^ s := by
        dsimp only [K]
        nlinarith [Real.rpow_nonneg hX_pos.le s]
  have hK_le_Xhalf : K ≤ (X : ℝ) ^ (δ₀ / 2) := by
    have hK_le_B : K ≤ (B : ℝ) := by
      dsimp only [B]
      have hceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
      push_cast
      linarith
    have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := le_trans hK_ge1 hK_le_B
    have hm_gt : (2 / δ₀ : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]
      have hceil : 2 / δ₀ ≤ (⌈2 / δ₀⌉₊ : ℝ) := Nat.le_ceil (2 / δ₀)
      push_cast
      linarith
    have hexp_ge1 : (1 : ℝ) ≤ (m : ℝ) * (δ₀ / 2) := by
      have heq : (2 / δ₀) * (δ₀ / 2) = 1 := by field_simp [ne_of_gt hδ₀_pos]
      nlinarith
    have hBm_le_X : ((B : ℝ) ^ m) ≤ (X : ℝ) := by
      exact_mod_cast hX_ge_Bm
    calc
      K ≤ (B : ℝ) := hK_le_B
      _ = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one (B : ℝ)).symm
      _ ≤ (B : ℝ) ^ ((m : ℝ) * (δ₀ / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hB_ge1 hexp_ge1
      _ = ((B : ℝ) ^ m) ^ (δ₀ / 2) := by
        rw [← Real.rpow_natCast (B : ℝ) m, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (B : ℝ))]
      _ ≤ (X : ℝ) ^ (δ₀ / 2) :=
        Real.rpow_le_rpow (by positivity) hBm_le_X (by linarith)
  calc
    (FB.card : ℝ) ≤ K * (X : ℝ) ^ s := hFB_le_KX
    _ ≤ (X : ℝ) ^ (δ₀ / 2) * (X : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hK_le_Xhalf (Real.rpow_nonneg hX_pos.le s)
    _ = (X : ℝ) ^ (1 - δ₀ / 2) := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      dsimp only [s]
      ring
