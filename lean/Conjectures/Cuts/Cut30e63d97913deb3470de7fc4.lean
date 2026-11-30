import Mathlib

-- child 1 zh: 每个充分靠后、长度 H 至少为起点平方根的窗口中，奇数的素数加二次幂表示总数至多为 2H。
-- child 1 en: In each eligible late window the total number of prime-plus-power-of-two representations of odd targets is at most twice the window length.
-- child 2 zh: 先固定两个不同的有序指数 e、f，再数窗口中同时使 n−2^e 和 n−2^f 为素数的合资格奇数 n。各指数对对应的奇数个数之和至多为 11H。
-- child 2 en: For each ordered pair of distinct exponents count eligible odd targets for which both shifted values are prime. The sum of these joint counts is at most eleven times the window length.

theorem Conjectures.Cuts.Cut30e63d97913deb3470de7fc4
    (h₁ : by
      classical
      exact let A := fun n : ℕ => (Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))
            ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H ^ 2 → H ≤ X →
              (∑ n ∈ (Finset.Ico X (X + H)).filter Odd, (A n).card) ≤ 2 * H)
    (h₂ : by
      classical
      exact let A := fun n : ℕ => (Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))
            ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H ^ 2 → H ≤ X →
              let W := (Finset.Ico X (X + H)).filter Odd
              let E := Finset.Icc 1 (Nat.log 2 (X + H))
              (∑ u ∈ E.offDiag, (W.filter (fun n => u.1 ∈ A n ∧ u.2 ∈ A n)).card) ≤ 11 * H) : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, x1 x8 ^ (2 : ℕ) ≤ (13 : ℕ) * x4) := by
  classical
  let A := fun n : ℕ => (Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))
  obtain ⟨T₁, hmass⟩ := h₁
  obtain ⟨T₂, hpairs⟩ := h₂
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hT hw hH
  let W := (Finset.Ico X (X + H)).filter Odd
  let E := Finset.Icc 1 (Nat.log 2 (X + H))
  have hsub (n : ℕ) (hn : n ∈ W) : A n ⊆ E := by
    intro e he
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.log_mono_right (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le)⟩
  have hs (n : ℕ) (hn : n ∈ W) : (A n).offDiag = E.offDiag.filter (fun u => u.1 ∈ A n ∧ u.2 ∈ A n) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hl, hr, _⟩ := Finset.mem_offDiag.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.offDiag_mono (hsub n hn) hu, hl, hr⟩
    · intro hu
      obtain ⟨hE, hl, hr⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_offDiag.mpr ⟨hl, hr, (Finset.mem_offDiag.mp hE).2.2⟩
  have hoff : (∑ n ∈ W, (A n).offDiag.card) =
      ∑ u ∈ E.offDiag, (W.filter (fun n => u.1 ∈ A n ∧ u.2 ∈ A n)).card := calc
    _ = ∑ n ∈ W, ∑ u ∈ E.offDiag, (if u.1 ∈ A n ∧ u.2 ∈ A n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hs n hn, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => (Finset.card_filter _ _).symm)
  have htotal : (∑ n ∈ W, (A n).card ^ 2) =
      (∑ n ∈ W, (A n).card) + ∑ n ∈ W, (A n).offDiag.card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.offDiag_card, pow_two]
    have := Nat.le_mul_self (A n).card
    omega
  change (∑ n ∈ W, (A n).card ^ 2) ≤ 13 * H
  rw [htotal, hoff]
  have hm : (∑ n ∈ W, (A n).card) ≤ 2 * H :=
    hmass X H (le_trans (le_max_left _ _) hT) hw hH
  have hp : (∑ u ∈ E.offDiag, (W.filter (fun n => u.1 ∈ A n ∧ u.2 ∈ A n)).card) ≤ 11 * H :=
    hpairs X H (le_trans (le_max_right _ _) hT) hw hH
  omega
