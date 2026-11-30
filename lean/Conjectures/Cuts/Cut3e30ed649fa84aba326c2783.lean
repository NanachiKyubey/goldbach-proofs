import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- child 1 zh: 对至少三个数字的字母表，每 r 位分一块，允许跨块邻位相等。证明放宽后的字数加一至多是原字数加一的 1+1/r 次幂，包括不满一块的末段。
-- child 1 en: For at least three digits, drop the adjacency test only at the joins of length r blocks. Bound one plus the relaxed count by one plus the original count raised to the power one plus one over r, including a short final block.
-- child 2 zh: 选取块长 r，使独立块数字族的哥德巴赫例外幂节省足以抵消 1+1/r 的计数损失。常数须对位数和末段长度一致。
-- child 2 en: Find a block length and an exceptional-set power saving on independently admissible blocks that absorbs the counting loss, uniformly in the word length and final block.

theorem Conjectures.Cuts.Cut3e30ed649fa84aba326c2783
    (hcount : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card →
      ∀ r : ℕ, 1 ≤ r → ∀ (k : ℕ) (S T : Finset ℕ),
      (∀ n : ℕ, n ∈ S ↔ n < b^k ∧ (∀ i < k, n / b^i % b ∈ D) ∧
        ∀ i, i+1 < k → n / b^i % b ≠ n / b^(i+1) % b) →
      (∀ n : ℕ, n ∈ T ↔ n < b^k ∧ (∀ i < k, n / b^i % b ∈ D) ∧
        ∀ i, i+1 < k → i/r = (i+1)/r → n / b^i % b ≠ n / b^(i+1) % b) →
      1 + (T.card : ℝ) ≤ (1 + (S.card : ℝ)) ^ (1 + 1/(r:ℝ)))
    (hblocks : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card →
      ∃ (r : ℕ) (δ C : ℝ), 1 ≤ r ∧ 0 < δ ∧ δ < 1 ∧ 0 < C ∧
        (1+1/(r:ℝ))*(1-δ) < 1 ∧ ∀ (k : ℕ) (T : Finset ℕ),
      (∀ n : ℕ, n ∈ T ↔ n < b^k ∧ (∀ i < k, n / b^i % b ∈ D) ∧
        ∀ i, i+1 < k → i/r = (i+1)/r → n / b^i % b ≠ n / b^(i+1) % b) → ∀ R : Finset ℕ, R ⊆ T →
        (∀ n ∈ R, Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) →
        (R.card : ℝ) ≤ C*(1+(T.card:ℝ))^(1-δ)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (3 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ) (x9 : Finset ℕ), (∀ (x10 : ℕ), x10 ∈ x9 ↔ x10 < x1 ^ x8 ∧ (∀ x11 < x8, x10 / x1 ^ x11 % x1 ∈ x3) ∧ ∀ (x11 : ℕ), x11 + (1 : ℕ) < x8 → x10 / x1 ^ x11 % x1 ≠ x10 / x1 ^ (x11 + (1 : ℕ)) % x1) → ∀ (x11 : Finset ℕ), (∀ x12 ∈ x11, x12 ∈ x9) → (∀ x13 ∈ x11, Even x13 ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x13) → ↑x11.card ≤ x7 * ((1 : ℝ) + ↑x9.card) ^ ((1 : ℝ) - x6)) := by
  classical
  intro b hb D hD hm
  obtain ⟨r,δ,C,hr,hδ,hδ1,hC,hmargin,hbound⟩ := hblocks b hb D hD hm
  let a : ℝ := 1+1/(r:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have he : 0 < 1-δ := sub_pos.mpr hδ1
  refine ⟨1-a*(1-δ), C, sub_pos.mpr hmargin, by linarith [mul_pos ha he], hC, ?_⟩
  intro k S hS R hRS hbad
  let T := (Finset.range (b^k)).filter fun n =>
    (∀ i < k, n / b^i % b ∈ D) ∧
      ∀ i, i+1 < k → i/r = (i+1)/r → n / b^i % b ≠ n / b^(i+1) % b
  have hT (n : ℕ) : n ∈ T ↔ n < b^k ∧ (∀ i < k, n / b^i % b ∈ D) ∧
      ∀ i, i+1 < k → i/r = (i+1)/r → n / b^i % b ≠ n / b^(i+1) % b := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
  have hRT : R ⊆ T := by
    intro n hn
    obtain ⟨hn',hd,ha'⟩ := (hS n).mp (hRS n hn)
    exact (hT n).mpr ⟨hn',hd,fun i hi _ => ha' i hi⟩
  have hsize := hcount b hb D hD hm r hr k S T hS hT
  have hs : 0 ≤ 1+(S.card:ℝ) := by positivity
  calc
    (R.card:ℝ) ≤ C*(1+(T.card:ℝ))^(1-δ) := hbound k T hT R hRT hbad
    _ ≤ C*((1+(S.card:ℝ))^a)^(1-δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize he.le) hC.le
    _ = _ := by rw [← Real.rpow_mul hs, sub_sub_cancel]
