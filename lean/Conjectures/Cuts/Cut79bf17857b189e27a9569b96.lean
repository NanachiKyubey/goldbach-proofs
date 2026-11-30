import Mathlib

-- child 1 zh: 证明平方和加一素数的坐标自动受整数平方根上界控制，且每个模 9 非 5、8 的偶模 18 剩余类均容许互素的高斯范数剩余对。
-- child 1 en: Coordinates of shifted-sum-of-two-squares primes lie below the integer square root, and every admissible even class mod 18 splits into coprime Gaussian-norm residues.
-- child 2 zh: 对任意模 18 互素可容许高斯范数算术级数对，左半段双高斯范数素数和的例外子集满足带隐常数的幂节省上界。
-- child 2 en: Power-saving exceptional subset bound with implicit constant on the left half for pairs of Gaussian-norm primes in admissible mod 18 classes.

theorem Conjectures.Cuts.Cut79bf17857b189e27a9569b96
    (h₁ : (∀ p a b : ℕ, p = a ^ 2 + b ^ 2 + 1 →
      a < p.sqrt + 1 ∧ b < p.sqrt + 1 ∧ p ≤ a ^ 2 + b ^ 2 + 1 ∧ a ^ 2 + b ^ 2 + 1 ≤ p) ∧
      ∀ r : ℕ, r < 18 → Even r → r % 9 ≠ 5 → r % 9 ≠ 8 →
        ∃ u v : ℕ, u < 18 ∧ v < 18 ∧ u.Coprime 18 ∧ v.Coprime 18 ∧ (u + v) % 18 = r ∧
          (∃ a b : ℕ, a < 18 ∧ b < 18 ∧ (a ^ 2 + b ^ 2 + 1) % 18 = u) ∧
          (∃ a b : ℕ, a < 18 ∧ b < 18 ∧ (a ^ 2 + b ^ 2 + 1) % 18 = v))
    (h₂ : let lp := fun p : ℕ => Nat.Prime p ∧ ∃ a b : ℕ, p = a ^ 2 + b ^ 2 + 1;
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ u v : ℕ, u < 18 → v < 18 → u.Coprime 18 → v.Coprime 18 →
          (∃ a b : ℕ, a < 18 ∧ b < 18 ∧ (a ^ 2 + b ^ 2 + 1) % 18 = u) →
          (∃ a b : ℕ, a < 18 ∧ b < 18 ∧ (a ^ 2 + b ^ 2 + 1) % 18 = v) →
          ∀ E : Finset ℕ, E ⊆ Finset.Icc 2 (X / 2) →
            (∀ n ∈ E, (u + v) % 18 = n % 18 ∧
              ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p + q = n ∧ p % 18 = u ∧ q % 18 = v) →
            (E.card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (2 : ℕ) (x3 / (2 : ℕ)) | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨hSqrt, hMod18⟩ := h₁
  obtain ⟨δ, C, hδ0, hδ1, hC, T₁, hT₁⟩ := h₂
  let lp : ℕ → Prop := fun p => Nat.Prime p ∧ ∃ a b : ℕ, p = a ^ 2 + b ^ 2 + 1
  have htend : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (δ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (36 * C))
  refine ⟨δ / 2, by linarith, by linarith, max (max T₁ T₂) 1, ?_⟩
  intro X hX
  have hXT₁ : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left _ 1)) hX
  have hXT₂ : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left _ 1)) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ 1) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  let I : Finset ℕ := Finset.Icc 2 (X / 2)
  let Adm : ℕ → Prop := fun r => r < 18 ∧ Even r ∧ r % 9 ≠ 5 ∧ r % 9 ≠ 8
  let badProg : ℕ → ℕ → ℕ → Prop := fun u v n =>
    (u + v) % 18 = n % 18 ∧ ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p + q = n ∧ p % 18 = u ∧ q % 18 = v
  let F : ℕ → Finset ℕ := fun r =>
    if hr : Adm r then
      let ex := hMod18 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
      let u := Classical.choose ex
      let v := Classical.choose (Classical.choose_spec ex)
      I.filter (badProg u v)
    else ∅
  let bounded : ℕ → Prop := fun p =>
    Nat.Prime p ∧ ∃ a ∈ Finset.range (p.sqrt + 1), ∃ b ∈ Finset.range (p.sqrt + 1),
      p ≤ a ^ 2 + b ^ 2 + 1 ∧ a ^ 2 + b ^ 2 + 1 ≤ p
  let goalSet : Finset ℕ :=
    {n ∈ I | Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧
      ¬∃ p ∈ Finset.range (n + 1), bounded p ∧ bounded (n - p)}
  have hsub : goalSet ⊆ (Finset.range 18).biUnion F := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hnEven, hn5, hn8, hnNot⟩ := hn
    have hr18 : n % 18 < 18 := Nat.mod_lt n (by decide)
    have hrEven : Even (n % 18) := by
      rw [Nat.even_iff, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 18)]
      exact Nat.even_iff.mp hnEven
    have hr5 : (n % 18) % 9 ≠ 5 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 9 ∣ 18)]
      exact hn5
    have hr8 : (n % 18) % 9 ≠ 8 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 9 ∣ 18)]
      exact hn8
    have hrAdm : Adm (n % 18) := ⟨hr18, hrEven, hr5, hr8⟩
    rw [Finset.mem_biUnion]
    refine ⟨n % 18, Finset.mem_range.mpr hr18, ?_⟩
    dsimp only [F]
    simp only [hrAdm, ↓reduceDIte]
    let ex := hMod18 (n % 18) hrAdm.1 hrAdm.2.1 hrAdm.2.2.1 hrAdm.2.2.2
    let u := Classical.choose ex
    let v := Classical.choose (Classical.choose_spec ex)
    obtain ⟨_, _, _, _, hsum, _, _⟩ := Classical.choose_spec (Classical.choose_spec ex)
    rw [Finset.mem_filter]
    refine ⟨hnI, hsum, ?_⟩
    rintro ⟨p, q, ⟨hp, a₁, b₁, hab₁⟩, ⟨hq, a₂, b₂, hab₂⟩, hpq, _, _⟩
    obtain ⟨ha₁, hb₁, hle₁, hge₁⟩ := hSqrt p a₁ b₁ hab₁
    obtain ⟨ha₂, hb₂, hle₂, hge₂⟩ := hSqrt q a₂ b₂ hab₂
    have hnp : n - p = q := by omega
    refine hnNot ⟨p, Finset.mem_range.mpr (by omega),
      ⟨hp, a₁, Finset.mem_range.mpr ha₁, b₁, Finset.mem_range.mpr hb₁, hle₁, hge₁⟩, ?_⟩
    rw [hnp]
    exact ⟨hq, a₂, Finset.mem_range.mpr ha₂, b₂, Finset.mem_range.mpr hb₂, hle₂, hge₂⟩
  have hcard_real : (goalSet.card : ℝ) ≤ ∑ r ∈ Finset.range 18, ((F r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfiber : ∀ r ∈ Finset.range 18, ((F r).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    intro r _
    dsimp only [F]
    split_ifs with hrAdm
    · let ex := hMod18 r hrAdm.1 hrAdm.2.1 hrAdm.2.2.1 hrAdm.2.2.2
      let u := Classical.choose ex
      let v := Classical.choose (Classical.choose_spec ex)
      obtain ⟨hu18, hv18, hucop, hvcop, _, huSq, hvSq⟩ :=
        Classical.choose_spec (Classical.choose_spec ex)
      exact hT₁ X hXT₁ u v hu18 hv18 hucop hvcop huSq hvSq (I.filter (badProg u v))
        (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hsum_bound : (∑ r ∈ Finset.range 18, ((F r).card : ℝ)) ≤ 18 * C * (X : ℝ) ^ (1 - δ) := by
    calc
      (∑ r ∈ Finset.range 18, ((F r).card : ℝ))
          ≤ ∑ _r ∈ Finset.range 18, (C * (X : ℝ) ^ (1 - δ)) := Finset.sum_le_sum hfiber
      _ = 18 * (C * (X : ℝ) ^ (1 - δ)) := by simp [Finset.card_range]
      _ = 18 * C * (X : ℝ) ^ (1 - δ) := by ring
  have hpow : (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ (1 - δ / 2) := by
    rw [← Real.rpow_add hXpos]
    congr 1
    ring
  have hlarge : 36 * C ≤ (X : ℝ) ^ (δ / 2) := hT₂ X hXT₂
  have habsorb : 18 * C * (X : ℝ) ^ (1 - δ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - δ / 2) := by
    rw [← hpow]
    have hmul := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hXpos.le (1 - δ))
    linarith
  have hfinal : (goalSet.card : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - δ / 2) :=
    (hcard_real.trans hsum_bound).trans habsorb
  convert hfinal using 2
