import Mathlib
-- child 1 zh: 确定性漂移界（初等；预期可由 Mertens 定理与显式对数估计证明）：初等模型 M prime_p = (e^gamma/s_p) C_p m_p / 2 满足 sum_p max(0, 2 M prime_p - m_p) <= (9/50) V(n, sqrt n)。
-- child 1 en: Deterministic drift bound (elementary; expected provable from Mertens theorem and explicit logarithm estimates): the elementary model M prime_p = (e^gamma/s_p) C_p m_p / 2 satisfies sum_p max(0, 2 M prime_p - m_p) <= (9/50) V(n, sqrt n).
-- child 2 zh: 奇偶破缺的奇异级数涨落假设（新前沿输入，数值余量 >= 2x；相当于 3/5 级 Bombieri-Vinogradov 输入）：sum_p max(0, h_p/2 - M prime_p) <= (1/50) V(n, sqrt n)。
-- child 2 en: Parity-breaking singular-series fluctuation hypothesis (new frontier input; numerically verified with margin >= 2x; at the level of a 3/5-level Bombieri-Vinogradov input): sum_p max(0, h_p/2 - M prime_p) <= (1/50) V(n, sqrt n).

/-!
# Cut Cut9593b2a65e5eab17369ac8ad

New-framework reduction of the lower late band positive-excess lemma into two
independent closed propositions:

* child 1 (deterministic drift; elementary, expected provable from Mertens'
  theorem and explicit logarithm bounds): the elementary model
  `M'_p = (e^γ/s_p)·C_p·m_p/2` satisfies
  `Σ_p max(0, 2 M'_p − m_p) ≤ (9/50)·V(n,√n)`;
* child 2 (parity-breaking singular-series fluctuation; the genuine new
  hypothesis, numerically verified with ≥2× margin and located at the level of
  Bombieri–Vinogradov 3/5-type input):
  `Σ_p max(0, h_p/2 − M'_p) ≤ (1/50)·V(n,√n)`.

Here `I=[⌈(n+2)/3⌉,⌊2n/3⌋]`, `V` is the frozen sieve volume,
`m_p = V(n,p−1) − V(n,p)`, `s_p = log|A_p|/log p`,
`C_p = ∏_{r|n, r≥p} (1−1/r)^{-1}`, `|A_p| = ⌊2n/(3p)⌋ − ⌈(n+2)/(3p)⌉ + 1`.

Combination: `(h−m)⁺ ≤ 2(h/2−M')⁺ + (2M'−m)⁺`, so
`2·(1/50) + 9/50 = 11/50 = 0.22 < 9/40 = 0.225`.
-/

theorem Conjectures.Cuts.Cut9593b2a65e5eab17369ac8ad
    (h₁ : let I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) ((2 * n) / 3);
      let V : ℕ → ℕ → ℝ := fun n z =>
        ((↑(I n).card : ℕ) : ℝ) * ((↑n.totient : ℕ) : ℝ) / (↑n : ℝ) *
          ∏ x ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬ x ∣ n,
            ((1 : ℝ) - (2 : ℝ) / (↑x : ℝ));
      let band : ℕ → Finset ℕ := fun n =>
        Finset.filter (fun p => p ≤ ⌊(↑n : ℝ) ^ (5 / 12 : ℝ)⌋₊)
          (Finset.filter (fun p => ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p)
            (Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt)));
      let M : ℕ → ℕ → ℝ := fun n p =>
        (Real.exp Real.eulerMascheroniConstant /
            (Real.log ((↑((2 * n) / (3 * p) - ((n + 2 + 3 * p - 1) / (3 * p)) + 1) : ℕ) : ℝ) /
              Real.log (↑p : ℝ))) *
          (∏ x ∈ Finset.filter (fun x => Nat.Prime x ∧ x ∣ n ∧ p ≤ x) (Finset.Icc (2 : ℕ) n),
            ((1 : ℝ) - (1 : ℝ) / ((↑x : ℝ) - 1))⁻¹) *
          (V n (p - 1) - V n p) / 2;
      ∃ K : ℕ, 64 ≤ K ∧ ∀ n : ℕ, K ≤ n → Even n →
        ∑ p ∈ band n, Max.max (0 : ℝ) (2 * M n p - (V n (p - 1) - V n p))
          ≤ (9 / 50 : ℝ) * V n n.sqrt)
    (h₂ : let I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) ((2 * n) / 3);
      let V : ℕ → ℕ → ℝ := fun n z =>
        ((↑(I n).card : ℕ) : ℝ) * ((↑n.totient : ℕ) : ℝ) / (↑n : ℝ) *
          ∏ x ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬ x ∣ n,
            ((1 : ℝ) - (2 : ℝ) / (↑x : ℝ));
      let band : ℕ → Finset ℕ := fun n =>
        Finset.filter (fun p => p ≤ ⌊(↑n : ℝ) ^ (5 / 12 : ℝ)⌋₊)
          (Finset.filter (fun p => ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p)
            (Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt)));
      let M : ℕ → ℕ → ℝ := fun n p =>
        (Real.exp Real.eulerMascheroniConstant /
            (Real.log ((↑((2 * n) / (3 * p) - ((n + 2 + 3 * p - 1) / (3 * p)) + 1) : ℕ) : ℝ) /
              Real.log (↑p : ℝ))) *
          (∏ x ∈ Finset.filter (fun x => Nat.Prime x ∧ x ∣ n ∧ p ≤ x) (Finset.Icc (2 : ℕ) n),
            ((1 : ℝ) - (1 : ℝ) / ((↑x : ℝ) - 1))⁻¹) *
          (V n (p - 1) - V n p) / 2;
      let hit : ℕ → ℕ → ℕ := fun n p =>
        ((I n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)).card;
      ∃ K : ℕ, 64 ≤ K ∧ ∀ n : ℕ, K ≤ n → Even n →
        ∑ p ∈ band n, Max.max (0 : ℝ) ((↑(hit n p) : ℝ) / 2 - M n p)
          ≤ (1 / 50 : ℝ) * V n n.sqrt) :
    (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∑ x5 ∈ {x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x5} with x5 ≤ ⌊(↑x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊, Max.max (0 : ℝ) ((↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ (x6 * (x2 - x6)).minFac = x5}.card : ℝ) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) (x5 - (1 : ℕ))) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x5) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)))) ≤ (9 / 40 : ℝ) * ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)))) := by
  classical
  obtain ⟨K1, hK1, h1'⟩ := h₁
  obtain ⟨K2, hK2, h2'⟩ := h₂
  let I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let V : ℕ → ℕ → ℝ := fun n z =>
    ((↑(I n).card : ℕ) : ℝ) * ((↑n.totient : ℕ) : ℝ) / (↑n : ℝ) *
      ∏ x ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬ x ∣ n,
        ((1 : ℝ) - (2 : ℝ) / (↑x : ℝ))
  let band : ℕ → Finset ℕ := fun n =>
    Finset.filter (fun p => p ≤ ⌊(↑n : ℝ) ^ (5 / 12 : ℝ)⌋₊)
      (Finset.filter (fun p => ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p)
        (Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt)))
  let hit : ℕ → ℕ → ℕ := fun n p =>
    ((I n).filter (fun u => u.Coprime n ∧ (u * (n - u)).minFac = p)).card
  let m : ℕ → ℕ → ℝ := fun n p => V n (p - 1) - V n p
  let M : ℕ → ℕ → ℝ := fun n p =>
    (Real.exp Real.eulerMascheroniConstant /
        (Real.log ((↑((2 * n) / (3 * p) - ((n + 2 + 3 * p - 1) / (3 * p)) + 1) : ℕ) : ℝ) /
          Real.log (↑p : ℝ))) *
      (∏ x ∈ Finset.filter (fun x => Nat.Prime x ∧ x ∣ n ∧ p ≤ x) (Finset.Icc (2 : ℕ) n),
        ((1 : ℝ) - (1 : ℝ) / ((↑x : ℝ) - 1))⁻¹) *
      (V n (p - 1) - V n p) / 2
  refine ⟨max K1 K2, le_trans hK1 (le_max_left _ _), ?_⟩
  intro n hn he
  have hn1 : K1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : K2 ≤ n := le_trans (le_max_right _ _) hn
  have hb1 := h1' n hn1 he
  have hb2 := h2' n hn2 he
  have hb1' : (∑ p ∈ band n, Max.max 0 (2 * M n p - m n p))
      ≤ (9 / 50 : ℝ) * V n n.sqrt := hb1
  have hb2' : (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) / 2 - M n p))
      ≤ (1 / 50 : ℝ) * V n n.sqrt := hb2
  change (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) - m n p))
      ≤ (9 / 40 : ℝ) * V n n.sqrt
  have hV : (0 : ℝ) ≤ V n n.sqrt := by
    have hdef : V n n.sqrt =
        (((I n).card : ℕ) : ℝ) * ((↑n.totient : ℕ) : ℝ) / (↑n : ℝ) *
          ∏ x ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) with ¬ x ∣ n,
            ((1 : ℝ) - (2 : ℝ) / (↑x : ℝ)) := rfl
    rw [hdef]
    have hcard : (0 : ℝ) ≤ (((I n).card : ℕ) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hphi : (0 : ℝ) ≤ ((↑n.totient : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
    have hn0 : (0 : ℝ) ≤ (↑n : ℝ) := by exact_mod_cast Nat.zero_le _
    have hprod : (0 : ℝ) ≤
        ∏ x ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) with ¬ x ∣ n,
          ((1 : ℝ) - (2 : ℝ) / (↑x : ℝ)) := by
      apply Finset.prod_nonneg
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨hx2, hxp⟩, -⟩ := hx
      have hx2' : 2 ≤ x := (Finset.mem_Icc.mp hx2).1
      have hxr : (2 : ℝ) ≤ (↑x : ℝ) := by exact_mod_cast hx2'
      have hxpos : (0 : ℝ) < (↑x : ℝ) := by linarith
      have heq : (1 : ℝ) - 2 / (↑x : ℝ) = ((↑x : ℝ) - 2) / (↑x : ℝ) := by
        field_simp
      rw [heq]
      exact div_nonneg (by linarith) (le_of_lt hxpos)
    have h1 : 0 ≤ (((I n).card : ℕ) : ℝ) * ((↑n.totient : ℕ) : ℝ) / (↑n : ℝ) := by
      apply div_nonneg
      · exact mul_nonneg hcard hphi
      · exact hn0
    exact mul_nonneg h1 hprod
  have pointwise : ∀ h m' M' : ℝ,
      Max.max 0 (h - m') ≤ 2 * Max.max 0 (h / 2 - M') + Max.max 0 (2 * M' - m') := by
    intro h m' M'
    have h1 : h - m' = 2 * (h / 2 - M') + (2 * M' - m') := by ring
    rw [h1]
    have ha : 2 * (h / 2 - M') ≤ 2 * Max.max 0 (h / 2 - M') := by
      have hle : (h / 2 - M') ≤ Max.max 0 (h / 2 - M') := le_max_right _ _
      linarith
    have hb : 2 * M' - m' ≤ Max.max 0 (2 * M' - m') := le_max_right _ _
    have hsum : 2 * (h / 2 - M') + (2 * M' - m')
        ≤ 2 * Max.max 0 (h / 2 - M') + Max.max 0 (2 * M' - m') := by linarith
    have hnonneg : (0 : ℝ) ≤ 2 * Max.max 0 (h / 2 - M') + Max.max 0 (2 * M' - m') := by
      have hA : (0 : ℝ) ≤ Max.max 0 (h / 2 - M') := le_max_left _ _
      have hB : (0 : ℝ) ≤ Max.max 0 (2 * M' - m') := le_max_left _ _
      linarith
    exact max_le hnonneg hsum
  have hstep : (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) - m n p))
      ≤ ∑ p ∈ band n, (2 * Max.max 0 ((↑(hit n p) : ℝ) / 2 - M n p)
          + Max.max 0 (2 * M n p - m n p)) := by
    apply Finset.sum_le_sum
    intro p _
    exact pointwise _ _ _
  have hsplit : (∑ p ∈ band n, (2 * Max.max 0 ((↑(hit n p) : ℝ) / 2 - M n p)
        + Max.max 0 (2 * M n p - m n p)))
      = 2 * (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) / 2 - M n p))
        + (∑ p ∈ band n, Max.max 0 (2 * M n p - m n p)) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hmain : (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) - m n p))
      ≤ 2 * ((1 / 50 : ℝ) * V n n.sqrt) + (9 / 50 : ℝ) * V n n.sqrt := by
    calc (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) - m n p))
        ≤ 2 * (∑ p ∈ band n, Max.max 0 ((↑(hit n p) : ℝ) / 2 - M n p))
            + (∑ p ∈ band n, Max.max 0 (2 * M n p - m n p)) := by
          rw [← hsplit]; exact hstep
      _ ≤ 2 * ((1 / 50 : ℝ) * V n n.sqrt) + (9 / 50 : ℝ) * V n n.sqrt := by
          have hh := mul_le_mul_of_nonneg_left hb2' (by norm_num : (0 : ℝ) ≤ 2)
          linarith
  have hconst : 2 * ((1 / 50 : ℝ) * V n n.sqrt) + (9 / 50 : ℝ) * V n n.sqrt
      ≤ (9 / 40 : ℝ) * V n n.sqrt := by
    have hcoef : 2 * (1 / 50 : ℝ) + 9 / 50 ≤ 9 / 40 := by norm_num
    have := mul_le_mul_of_nonneg_right hcoef hV
    linarith
  exact le_trans hmain hconst
