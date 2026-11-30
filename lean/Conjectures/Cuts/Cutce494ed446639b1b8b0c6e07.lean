import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 下半窗密度：起点至少为 1000000 时，长度为 61 倍对数平方的前半窗口内，
-- 具有奇素数对表示的整数个数至少为对数平方的一半向下取整。
-- child 1 en: Lower half-window density: for every start at least 1000000, the first half of the
-- window, of length 61 times squared log, contains at least the floor of one half of squared log
-- integers admitting a representation by two odd primes.
-- child 2 zh: 上半窗密度：起点至少为 1000000 时，从 61 倍对数平方处到 123 倍对数平方处的后半窗口内，
-- 具有奇素数对表示的整数个数至少为一加上对数平方的一半向下取整。
-- child 2 en: Upper half-window density: for every start at least 1000000, the second half of the
-- window, running from 61 to 123 times squared log, contains at least one plus the floor of one
-- half of squared log integers admitting a representation by two odd primes.
-- child 3 zh: 权重非负：对数平方在起点至少为 1000000 时非负，因此两个半窗的分界点落在窗口内部。
-- child 3 en: Weight nonnegativity: squared log is nonnegative once the start is at least 1000000,
-- so the splitting point of the two half-windows lies inside the window.

theorem Conjectures.Cuts.Cutce494ed446639b1b8b0c6e07
    (h₁ : ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    (h₂ : ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊(1 / 2 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc ⌊↑x2 + (61 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊
            ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
            Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    (h₃ : ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → 0 ≤ Real.log ↑x2 ^ (2 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro x2 hx
  set L := Real.log ↑x2 ^ (2 : ℕ)
  set m := ⌊↑x2 + (61 : ℝ) * L⌋₊
  set b := ⌊↑x2 + (123 : ℝ) * L⌋₊
  set P : ℕ → Prop := fun x4 =>
    (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) |
      Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card
  have hL : 0 ≤ L := h₃ x2 hx
  have hxm : x2 ≤ m := by
    have hstep : (↑x2 : ℝ) ≤ ↑x2 + (61 : ℝ) * L := by linarith
    have hf := Nat.floor_mono hstep
    rwa [Nat.floor_natCast] at hf
  have hmb : m ≤ b := by
    apply Nat.floor_mono
    linarith
  have hsplit : Finset.Ioc x2 b = Finset.Ioc x2 m ∪ Finset.Ioc m b := by
    ext y
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hW : Finset.filter P (Finset.Ioc x2 b) =
      Finset.filter P (Finset.Ioc x2 m) ∪ Finset.filter P (Finset.Ioc m b) := by
    rw [hsplit, Finset.filter_union]
  have hdisj : Disjoint (Finset.filter P (Finset.Ioc x2 m)) (Finset.filter P (Finset.Ioc m b)) := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rw [Finset.mem_filter, Finset.mem_Ioc] at hyA hyB
    omega
  have hA : ⌊(1 / 2 : ℝ) * L⌋₊ ≤ (Finset.filter P (Finset.Ioc x2 m)).card := h₁ x2 hx
  have hB : (1 : ℕ) + ⌊(1 / 2 : ℝ) * L⌋₊ ≤ (Finset.filter P (Finset.Ioc m b)).card := h₂ x2 hx
  calc (1 : ℕ) + ⌊(1 / 2 : ℝ) * L⌋₊ ≤ (Finset.filter P (Finset.Ioc m b)).card := hB
    _ ≤ (Finset.filter P (Finset.Ioc x2 m)).card + (Finset.filter P (Finset.Ioc m b)).card :=
        Nat.le_add_left _ _
    _ = (Finset.filter P (Finset.Ioc x2 m) ∪ Finset.filter P (Finset.Ioc m b)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = (Finset.filter P (Finset.Ioc x2 b)).card := by rw [hW]
