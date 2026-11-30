import Mathlib

-- child 1 zh: 有限初段 2 <= N <= N0 上，任何与共同例外集合同基数的有限集合，其基数已满足目标对数幂界（有限核验义务）。
-- child 1 en: On the finite initial segment 2 <= N <= N0, any finite set with the same membership as the joint exceptional set already meets the target log-power bound (finite verification obligation).
-- child 2 zh: 尾部 N0 <= N 上，同样的基数界成立，但右端取 log(2N) 的对数幂（解析输入，比目标弱一个平移对数）。
-- child 2 en: On the tail N0 <= N the same cardinality bound holds with log(2N) in place of log(N) on the right (analytic input, weaker than the target by one shifted logarithm).

theorem Conjectures.Cuts.Cut91023c68956a0e22f36f1072
    (h₁ : ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 2 ≤ N → N ≤ N₀ →
        ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ (n ∈ Finset.Icc N (2*N) ∧ ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n))) →
        (S.card : ℝ) ≤ C*(N : ℝ)/(Real.log (N : ℝ))^E)
    (h₂ : ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ S : Finset ℕ, (∀ n : ℕ, n ∈ S ↔ (n ∈ Finset.Icc N (2*N) ∧ ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n))) →
        (S.card : ℝ) ≤ C*(N : ℝ)/(Real.log (2*(N : ℝ)))^E) :
    (by
      classical
      let missed := fun (n a b : ℕ) => Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
      exact ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → let B := ⌊(Real.log (N : ℝ))^c⌋₊; (((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 B, ∃ b ∈ Finset.Icc 1 B, Nat.Coprime a b ∧ missed n a b)).card : ℝ) ≤ C*(N : ℝ)/(Real.log (N : ℝ))^E) := by
  classical
  dsimp only
  intro c E
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := h₁ c E
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := h₂ c E
  refine ⟨C₁ + C₂, by linarith, max (max N₁ N₂) 2, ?_⟩
  intro N hN h2N
  rw [Finset.filter_congr_decidable (Finset.Icc N (2*N)) (fun n => ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n))]
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 2)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 2)) hN
  have hchar : ∀ n : ℕ, n ∈ (Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n)) ↔ (n ∈ Finset.Icc N (2*N) ∧ ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n)) := by
    intro n
    exact Finset.mem_filter
  have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h0N : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos h1N
  have hL1 : (0 : ℝ) < (Real.log (N : ℝ))^E := pow_pos hlog1 E
  have hX : (0 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ))^E := div_nonneg (Nat.cast_nonneg N) hL1.le
  have hcomp : ∀ C : ℝ, C ≤ C₁ + C₂ → C*(N : ℝ)/(Real.log (N : ℝ))^E ≤ (C₁ + C₂)*(N : ℝ)/(Real.log (N : ℝ))^E := by
    intro C hC
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC hX
  by_cases hle : N ≤ N₁
  · have hb := hN₁ N h2N hle ((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n))) hchar
    exact le_trans hb (hcomp C₁ (by linarith))
  · have hb := hN₂ N hN₂' h2N ((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, ∃ b ∈ Finset.Icc 1 ⌊(Real.log (N : ℝ))^c⌋₊, Nat.Coprime a b ∧ (Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n))) hchar
    have hlogm : Real.log (N : ℝ) ≤ Real.log (2*(N : ℝ)) := Real.log_le_log h0N (by linarith)
    have hpow : (Real.log (N : ℝ))^E ≤ (Real.log (2*(N : ℝ)))^E := pow_le_pow_left₀ hlog1.le hlogm E
    have hstep : C₂*(N : ℝ)/(Real.log (2*(N : ℝ)))^E ≤ C₂*(N : ℝ)/(Real.log (N : ℝ))^E :=
      div_le_div_of_nonneg_left (mul_nonneg hC₂.le (Nat.cast_nonneg N)) hL1 hpow
    exact le_trans hb (le_trans hstep (hcomp C₂ (by linarith)))
