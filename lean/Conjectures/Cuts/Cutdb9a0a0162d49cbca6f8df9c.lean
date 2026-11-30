import Mathlib

open Finset Filter

-- child 1 zh: 除任意对数幂节省的例外，六的倍数至少有 X 除以 log X 三次幂个有序素数对。
-- child 1 en: Outside log-saving exceptional sets, multiples of six have at least X divided by the cube of log X ordered prime pairs.
-- child 2 zh: 对六的倍数与指定无平方因子模数求和，证明二次同余计数余项绝对值的一阶矩具有任意对数幂节省。
-- child 2 en: Bound the first absolute moment of the quadratic congruence remainders over multiples of six and the specified squarefree moduli with arbitrary log-power savings.

theorem Conjectures.Cuts.Cutdb9a0a0162d49cbca6f8df9c
    (hMass : ∀ A : ℕ, ∃ T : ℕ, ∀ X ≥ T,
      let P := fun n : ℕ => (range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)
      ((((Ioc (X/2) X).filter (fun n => 6 ∣ n ∧
        ((P n).card : ℝ) < (X : ℝ) / (Real.log (X : ℝ)) ^ 3)).card : ℝ) *
        (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 3))
    (hMean : ∀ A : ℕ, ∃ T : ℕ, ∀ X ≥ T,
      let P := fun n : ℕ => (range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)
      let Q := fun n p : ℕ => 2 * p * (n-p) + 1
      let D := (Icc 1 X).filter (fun d => d ^ 4 ≤ X ∧ Squarefree d ∧
        ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r ^ 24 < X)
      let ρ := fun n r : ℕ => ((range r).filter (fun a =>
        2 * a * n + 1 ≡ 2 * a * a [MOD r])).card
      let g := fun n r : ℕ => if r ∣ n then (ρ n r : ℝ) / ((r : ℝ) - 1)
        else (ρ n r : ℝ) / ((r : ℝ) - 2)
      let density := fun n d : ℕ => ∏ r ∈ d.primeFactors, g n r
      let C := fun n d : ℕ => (P n).filter (fun p => d ∣ Q n p)
      (∑ n ∈ (Ioc (X/2) X).filter (fun n => 6 ∣ n),
        ∑ d ∈ D, |((C n d).card : ℝ) - density n d * ((P n).card : ℝ)|) *
        (Real.log (X : ℝ)) ^ (A + 6) ≤ (X : ℝ) ^ 2 / 6) :
    (∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => (2 : ℕ) * x7 * (x6 - x7) + (1 : ℕ);       have x7 : Finset ℕ := {x7 ∈ Finset.Icc (1 : ℕ) x3 | x7 ^ (4 : ℕ) ≤ x3 ∧ Squarefree x7 ∧ ∀ x8 ∈ x7.primeFactors, (5 : ℕ) ≤ x8 ∧ x8 ^ (24 : ℕ) < x3};       have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => {x10 ∈ Finset.range x9 | (2 : ℕ) * x10 * x8 + (1 : ℕ) ≡ (2 : ℕ) * x10 * x10 [MOD x9]}.card;       have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => if x10 ∣ x9 then ↑(x8 x9 x10) / (↑x10 - (1 : ℝ)) else ↑(x8 x9 x10) / (↑x10 - (2 : ℝ));       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∏ x12 ∈ x11.primeFactors, x9 x10 x12;       have x11 : ℕ → ℕ → Finset ℕ := fun (x11 x12 : ℕ) => {x13 ∈ x5 x11 | x12 ∣ x6 x11 x13};       ↑{x12 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 | (6 : ℕ) ∣ x12 ∧ (↑(x5 x12).card < ↑x3 / Real.log ↑x3 ^ (3 : ℕ) ∨ ↑(x5 x12).card / Real.log ↑x3 ^ (3 : ℕ) < ∑ x13 ∈ x7, |↑(x11 x12 x13).card - x10 x12 x13 * ↑(x5 x12).card|)}.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (3 : ℝ)) := by
  intro A
  obtain ⟨N₁, h₁⟩ := hMass (A + 1)
  obtain ⟨N₂, h₂⟩ := hMean A
  have hlog : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N₃, h₃⟩ := eventually_atTop.mp hlog
  refine ⟨max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro X hX P Q D root g density C
  let L := Real.log (X : ℝ)
  let I := Ioc (X / 2) X
  let U := I.filter (fun n => 6 ∣ n)
  let R (n : ℕ) := ∑ d ∈ D, |((C n d).card : ℝ) - density n d * ((P n).card : ℝ)|
  let B₁ := I.filter (fun n => 6 ∣ n ∧ ((P n).card : ℝ) < (X : ℝ) / L ^ 3)
  let B₂ := U.filter (fun n => (X : ℝ) / L ^ 6 < R n)
  let B := I.filter (fun n => 6 ∣ n ∧
    (((P n).card : ℝ) < (X : ℝ) / L ^ 3 ∨ ((P n).card : ℝ) / L ^ 3 < R n))
  change (B.card : ℝ) * L ^ A ≤ (X : ℝ) / 3
  have hL : 2 ≤ L := h₃ X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hL₀ : 0 < L := by linarith
  have hX₀ : (0 : ℝ) < X := by
    exact_mod_cast (show 1 ≤ X from (le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hB₁ : (B₁.card : ℝ) * L ^ A ≤ (X : ℝ) / 6 := by
    have h : (B₁.card : ℝ) * L ^ (A+1) ≤ (X : ℝ) / 3 :=
      h₁ X ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
    rw [pow_succ] at h
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ (B₁.card : ℝ) * L ^ A by positivity)
    linarith only [h, hh]
  have hB₂ : (B₂.card : ℝ) * L ^ A ≤ (X : ℝ) / 6 := by
    let V := ∑ n ∈ U, R n
    have hnorm : ∀ n, 0 ≤ R n := fun n => sum_nonneg (fun _ _ => abs_nonneg _)
    have h : (B₂.card : ℝ) * ((X : ℝ) / L ^ 6) ≤ V := by
      calc
        _ = ∑ _n ∈ B₂, ((X : ℝ) / L ^ 6) := by simp
        _ ≤ ∑ n ∈ B₂, R n := sum_le_sum (fun n hn => (mem_filter.mp hn).2.le)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hnorm n)
    rw [← mul_div_assoc] at h
    have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hL₀ 6)).mp h)
      (pow_nonneg hL₀.le A)
    have hp : V * L ^ (A + 6) ≤ (X : ℝ) ^ 2 / 6 :=
      h₂ X ((le_max_right _ _).trans ((le_max_left _ _).trans hX))
    apply le_of_mul_le_mul_right _ hX₀
    calc
      _ = ((B₂.card : ℝ) * X) * L ^ A := by ring
      _ ≤ (V * L ^ 6) * L ^ A := hs
      _ = V * L ^ (A + 6) := by rw [pow_add]; ring
      _ ≤ (X : ℝ) ^ 2 / 6 := hp
      _ = _ := by ring
  have hB : B ⊆ B₁ ∪ B₂ := by
    intro n hn
    obtain ⟨hnI, hn₆, hbad⟩ := mem_filter.mp hn
    by_cases hsmall : ((P n).card : ℝ) < (X : ℝ) / L ^ 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hn₆, hsmall⟩)
    · have hhigh := hbad.resolve_left hsmall
      have hcomp : (X : ℝ) / L ^ 6 ≤ ((P n).card : ℝ) / L ^ 3 := by
        calc
          _ = ((X : ℝ) / L ^ 3) / L ^ 3 := by
            rw [div_div, ← pow_add]
          _ ≤ _ := div_le_div_of_nonneg_right (le_of_not_gt hsmall) (pow_nonneg hL₀.le 3)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hnI, hn₆⟩, hcomp.trans_lt hhigh⟩)
  have hc : (B.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
    exact_mod_cast (card_le_card hB).trans (card_union_le B₁ B₂)
  have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg hL₀.le A)
  linarith only [hB₁, hB₂, hh]
