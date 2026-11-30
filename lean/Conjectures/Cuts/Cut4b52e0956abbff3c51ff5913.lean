import Mathlib

-- child 1 zh: 证明素数的素因子列表长度不超过 2，且每个模 6 余 4 的模 30 剩余类均容许与 30 互素的双侧移位算术级数对。
-- child 1 en: Every prime has prime-factor list length at most two, and every 4 mod 6 residue modulo 30 admits a 30-rough shifted residue pair.
-- child 2 zh: 对任意模 30 互素可容许算术级数对，倍增区间右三分之二段上单侧孪生素数与陈素数之和的例外子集满足幂节省上界。
-- child 2 en: Power-saving exceptional subset bound on the right two-thirds dyadic block for twin-prime plus Chen-prime sums in admissible mod 30 pairs.

theorem Conjectures.Cuts.Cut4b52e0956abbff3c51ff5913
    (h₁ : (∀ m : ℕ, Nat.Prime m → m.primeFactorsList.length ≤ 2) ∧
      ∀ r : ℕ, r < 30 → r % 6 = 4 →
        ∃ a b : ℕ, a < 30 ∧ b < 30 ∧ (a * (a + 2) * b * (b + 2)).Coprime 30 ∧ (a + b) % 30 = r)
    (h₂ : ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∀ a b : ℕ, a < 30 → b < 30 → (a * (a + 2) * b * (b + 2)).Coprime 30 →
        ∀ E : Finset ℕ, E ⊆ Finset.Icc (X + X / 3 + 1) (2 * X) →
          (∀ n ∈ E, (a + b) % 30 = n % 30 ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2) ∧
              Nat.Prime q ∧ (q + 2).primeFactorsList.length ≤ 2 ∧
              p + q = n ∧ p % 30 = a ∧ q % 30 = b) →
          (E.card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (3 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ))}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  classical
  obtain ⟨hPrimeLen, hMod30⟩ := h₁
  obtain ⟨δ, C, hδ0, hδ1, hC, T, hT⟩ := h₂
  refine ⟨δ, 30 * C, hδ0, hδ1, by positivity, T, ?_⟩
  intro X hX
  let I : Finset ℕ := Finset.Icc (X + X / 3 + 1) (2 * X)
  let Adm : ℕ → Prop := fun r => r < 30 ∧ r % 6 = 4
  let badProg : ℕ → ℕ → ℕ → Prop := fun a b n =>
    (a + b) % 30 = n % 30 ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2) ∧
        Nat.Prime q ∧ (q + 2).primeFactorsList.length ≤ 2 ∧
        p + q = n ∧ p % 30 = a ∧ q % 30 = b
  let F : ℕ → Finset ℕ := fun r =>
    if hr : Adm r then
      let ex := hMod30 r hr.1 hr.2
      let a := Classical.choose ex
      let b := Classical.choose (Classical.choose_spec ex)
      I.filter (badProg a b)
    else ∅
  let goalSet : Finset ℕ :=
    {x6 ∈ I | x6 % 6 = 4 ∧ ¬∃ x7 ∈ Finset.range (x6 + 1),
      (Nat.Prime x7 ∧ (x7 + 2).primeFactorsList.length ≤ 2) ∧
      (Nat.Prime (x6 - x7) ∧ (x6 - x7 + 2).primeFactorsList.length ≤ 2) ∧
      Nat.Prime (x7 + 2)}
  have hsub : goalSet ⊆ (Finset.range 30).biUnion F := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hn6, hnNot⟩ := hn
    have hr30 : n % 30 < 30 := Nat.mod_lt n (by decide)
    have hr6 : (n % 30) % 6 = 4 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 6 ∣ 30), hn6]
    have hrAdm : Adm (n % 30) := ⟨hr30, hr6⟩
    rw [Finset.mem_biUnion]
    refine ⟨n % 30, Finset.mem_range.mpr hr30, ?_⟩
    dsimp only [F]
    simp only [hrAdm, ↓reduceDIte]
    let ex := hMod30 (n % 30) hrAdm.1 hrAdm.2
    let a := Classical.choose ex
    let b := Classical.choose (Classical.choose_spec ex)
    have hspec := Classical.choose_spec (Classical.choose_spec ex)
    obtain ⟨_, _, _, hsum⟩ := hspec
    rw [Finset.mem_filter]
    refine ⟨hnI, hsum, ?_⟩
    rintro ⟨p, q, hp, hp2, hq, hqlen, hpq, _, _⟩
    have hnp : n - p = q := by omega
    refine hnNot ⟨p, Finset.mem_range.mpr (by omega), ⟨hp, hPrimeLen (p + 2) hp2⟩, ?_, hp2⟩
    rw [hnp]
    exact ⟨hq, hqlen⟩
  have hcard_real : (goalSet.card : ℝ) ≤ ∑ r ∈ Finset.range 30, ((F r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfiber : ∀ r ∈ Finset.range 30, ((F r).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    intro r _
    dsimp only [F]
    split_ifs with hrAdm
    · let ex := hMod30 r hrAdm.1 hrAdm.2
      let a := Classical.choose ex
      let b := Classical.choose (Classical.choose_spec ex)
      obtain ⟨ha30, hb30, hcop, _⟩ := Classical.choose_spec (Classical.choose_spec ex)
      exact hT X hX a b ha30 hb30 hcop (I.filter (badProg a b))
        (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hsum_bound : (∑ r ∈ Finset.range 30, ((F r).card : ℝ)) ≤ 30 * C * (X : ℝ) ^ (1 - δ) := by
    calc
      (∑ r ∈ Finset.range 30, ((F r).card : ℝ))
          ≤ ∑ _r ∈ Finset.range 30, (C * (X : ℝ) ^ (1 - δ)) := Finset.sum_le_sum hfiber
      _ = 30 * (C * (X : ℝ) ^ (1 - δ)) := by simp [Finset.card_range]
      _ = 30 * C * (X : ℝ) ^ (1 - δ) := by ring
  have hfinal := hcard_real.trans hsum_bound
  convert hfinal using 2
