import Mathlib

-- child 1 zh: 分类模 91 局部立方剩余可容许条件，证明可容许等价于模 7 不余 6 且存在强制满足立方剩余条件的模 91 级数对。
-- child 1 en: Classify mod 91 local cubic-residue admissibility as avoiding 6 mod 7 and admitting mod 91 progression pairs that enforce cubic residues.
-- child 2 zh: 对任意模 91 互素可容许算术级数对，双陈素数表示的例外子集满足幂节省上界。
-- child 2 en: Power-saving exceptional subset bound for two-Chen representations across admissible residue pairs modulo 91.

theorem Conjectures.Cuts.Cut36ecf8aac90fa0dd640f0644
    (h₁ : ∀ r : ℕ, r < 91 →
      ((∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
          (a + b) % 91 = r ∧ (∃ u : ℕ, u ^ 3 % 7 = a % 7) ∧ (∃ v : ℕ, v ^ 3 % 13 = b % 13)) ↔
        (r % 7 ≠ 6 ∧
          ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
            (a + b) % 91 = r ∧
            (∀ p : ℕ, p % 91 = a → ∃ u : ℕ, u ^ 3 % 7 = p % 7) ∧
            (∀ q : ℕ, q % 91 = b → ∃ v : ℕ, v ^ 3 % 13 = q % 13))))
    (h₂ : let ch := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2;
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ a b : ℕ, a < 91 → b < 91 → (a * (a + 2) * b * (b + 2)).Coprime 91 →
          ∀ E : Finset ℕ, E ⊆ Finset.Icc X (2 * X) →
            (∀ n ∈ E, n % 6 = 4 ∧ (a + b) % 91 = n % 91 ∧
              ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p + q = n ∧ p % 91 = a ∧ q % 91 = b)) →
            (E.card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6=4 ∧ (∃ a b : ℕ, a<91 ∧ b<91 ∧ (a*(a+2)*b*(b+2)).Coprime 91 ∧ (a+b) % 91=n % 91 ∧ (∃ u : ℕ, u^3 % 7=a % 7) ∧ (∃ v : ℕ, v^3 % 13=b % 13)) ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ (∃ u : ℕ, u^3 % 7=p % 7) ∧ (∃ v : ℕ, v^3 % 13=q % 13)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  classical
  intro ch
  obtain ⟨δ, C, hδ0, hδ1, hC, T, hT⟩ := h₂
  refine ⟨δ, 91 * C, hδ0, hδ1, by positivity, T, ?_⟩
  intro X hX
  let Adm : ℕ → Prop := fun r =>
    r < 91 ∧ ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
      (a + b) % 91 = r ∧
      (∀ p : ℕ, p % 91 = a → ∃ u : ℕ, u ^ 3 % 7 = p % 7) ∧
      (∀ q : ℕ, q % 91 = b → ∃ v : ℕ, v ^ 3 % 13 = q % 13)
  let badProg : ℕ → ℕ → ℕ → Prop := fun a b n =>
    n % 6 = 4 ∧ (a + b) % 91 = n % 91 ∧
      ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p + q = n ∧ p % 91 = a ∧ q % 91 = b)
  let F : ℕ → Finset ℕ := fun r =>
    if hr : Adm r then
      let a := Classical.choose hr.2
      let b := Classical.choose (Classical.choose_spec hr.2)
      (Finset.Icc X (2 * X)).filter (badProg a b)
    else ∅
  let badGoal : ℕ → Prop := fun n =>
    n % 6 = 4 ∧
      (∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
        (a + b) % 91 = n % 91 ∧ (∃ u : ℕ, u ^ 3 % 7 = a % 7) ∧ (∃ v : ℕ, v ^ 3 % 13 = b % 13)) ∧
      ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p + q = n ∧ (∃ u : ℕ, u ^ 3 % 7 = p % 7) ∧ (∃ v : ℕ, v ^ 3 % 13 = q % 13))
  have hsub : (Finset.Icc X (2 * X)).filter badGoal ⊆ (Finset.range 91).biUnion F := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnIcc, hn6, hnEx, hnNot⟩ := hn
    have hr91 : n % 91 < 91 := Nat.mod_lt n (by decide)
    have hLift := ((h₁ (n % 91) hr91).mp hnEx).2
    have hrAdm : Adm (n % 91) := ⟨hr91, hLift⟩
    rw [Finset.mem_biUnion]
    refine ⟨n % 91, Finset.mem_range.mpr hr91, ?_⟩
    dsimp only [F]
    simp only [hrAdm, ↓reduceDIte]
    let a := Classical.choose hrAdm.2
    let b := Classical.choose (Classical.choose_spec hrAdm.2)
    have hspec := Classical.choose_spec (Classical.choose_spec hrAdm.2)
    obtain ⟨_, _, _, hsum, hpaLift, hqbLift⟩ := hspec
    rw [Finset.mem_filter]
    refine ⟨hnIcc, hn6, hsum, ?_⟩
    rintro ⟨p, q, hp, hq, hpq, hpa, hqb⟩
    exact hnNot ⟨p, q, hp, hq, hpq, hpaLift p hpa, hqbLift q hqb⟩
  have hcard_nat :
      ((Finset.Icc X (2 * X)).filter badGoal).card ≤ ∑ r ∈ Finset.range 91, (F r).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_real :
      (((Finset.Icc X (2 * X)).filter badGoal).card : ℝ) ≤
        ∑ r ∈ Finset.range 91, ((F r).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hfiber : ∀ r ∈ Finset.range 91, ((F r).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    intro r _
    dsimp only [F]
    split_ifs with hrAdm
    · let a := Classical.choose hrAdm.2
      let b := Classical.choose (Classical.choose_spec hrAdm.2)
      have hspec := Classical.choose_spec (Classical.choose_spec hrAdm.2)
      obtain ⟨ha91, hb91, hcop, _, _, _⟩ := hspec
      exact hT X hX a b ha91 hb91 hcop ((Finset.Icc X (2 * X)).filter (badProg a b))
        (Finset.filter_subset _ _) (fun n hn => (Finset.mem_filter.mp hn).2)
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hsum_bound :
      (∑ r ∈ Finset.range 91, ((F r).card : ℝ)) ≤ 91 * C * (X : ℝ) ^ (1 - δ) := by
    calc
      (∑ r ∈ Finset.range 91, ((F r).card : ℝ))
          ≤ ∑ _r ∈ Finset.range 91, (C * (X : ℝ) ^ (1 - δ)) := Finset.sum_le_sum hfiber
      _ = 91 * (C * (X : ℝ) ^ (1 - δ)) := by simp [Finset.card_range]
      _ = 91 * C * (X : ℝ) ^ (1 - δ) := by ring
  have hfinal : (((Finset.Icc X (2 * X)).filter badGoal).card : ℝ) ≤ 91 * C * (X : ℝ) ^ (1 - δ) :=
    hcard_real.trans hsum_bound
  convert hfinal using 2
