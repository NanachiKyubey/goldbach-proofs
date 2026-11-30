import Mathlib

-- Cut of L-goldbach-cut-9c584de426167ba85b0caf59, the odd-prime abundance premise
-- (premise 1 of 2) of L-goldbach-log-square-window-density.
-- Blocker: the premise asks for a pointwise count of at least sqrt(x1) * log x
-- odd primes in EVERY window of length 61.5 * log^2 x, a uniform polylog-scale
-- prime density statement. Unconditional short-interval results only reach
-- power-scale windows and even RH gives nothing at this scale, so the premise
-- is Cramer-level and out of reach; discussion 5518 reached the same verdict
-- for the sibling premise L-goldbach-cut-88ec8160eaa4aec16456c5da and had a
-- half-window split accepted there by cwlinab. Analysis and rationale for this
-- cut are recorded in discussion 5606 on this repository.
-- Following that pattern, this cut splits the window at (x + 61 * h) / 2 so each
-- abundance child covers one strictly shorter half window, and carries the
-- split-point placement in an elementary third premise. The combination tiles
-- the window by premise 3 plus floor monotonicity, adds the two disjoint cards,
-- and uses (u + v)^2 >= u^2 + v^2, so x1 = a + b is the witness.

-- child 1 zh: 下半窗充足性：存在绝对常数 a 大于 0，使得对每个实数 x 至少为 2，记 h 为 log x 的平方，区间 (x/2, (x+61h)/2] 中奇素数个数的平方至少为 a*h。
-- child 1 en: Lower half-window abundance: there is an absolute constant a greater than 0 such that for every real x at least 2, with h the square of log x, the squared count of odd primes in (x/2, (x+61h)/2] is at least a*h.
-- child 2 zh: 上半窗充足性：存在绝对常数 b 大于 0，使得对每个实数 x 至少为 2，记 h 为 log x 的平方，区间 ((x+61h)/2, (x+123h)/2] 中奇素数个数的平方至少为 b*h。
-- child 2 en: Upper half-window abundance: there is an absolute constant b greater than 0 such that for every real x at least 2, with h the square of log x, the squared count of odd primes in ((x+61h)/2, (x+123h)/2] is at least b*h.
-- child 3 zh: 元素前提：对每个实数 x 至少为 2，log x 的平方非负，保证分点 (x+61h)/2 落在窗口内部。
-- child 3 en: Elementary premise: for every real x at least 2, the square of log x is nonnegative, which places the split point (x+61h)/2 inside the window.

theorem Conjectures.Cuts.Cut8495cb914bc15f7002c65e92
    (abundance_lower : ∃ a : ℝ, (0 : ℝ) < a ∧ ∀ x : ℝ, (2 : ℝ) ≤ x →
        have h : ℝ := Real.log x ^ (2 : ℕ);
        have P : Finset ℕ := {p ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (61 : ℝ) * h) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p};
        a * h ≤ ↑P.card ^ (2 : ℕ))
    (abundance_upper : ∃ b : ℝ, (0 : ℝ) < b ∧ ∀ x : ℝ, (2 : ℝ) ≤ x →
        have h : ℝ := Real.log x ^ (2 : ℕ);
        have P : Finset ℕ := {p ∈ Finset.Ioc ⌊(x + (61 : ℝ) * h) / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * h) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p};
        b * h ≤ ↑P.card ^ (2 : ℕ))
    (log_sq_nonneg : ∀ x : ℝ, (2 : ℝ) ≤ x → (0 : ℝ) ≤ Real.log x ^ (2 : ℕ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         x1 * x4 ≤ ↑x5.card ^ (2 : ℕ)) := by
  obtain ⟨a, ha, hlower⟩ := abundance_lower
  obtain ⟨b, hb, hupper⟩ := abundance_upper
  refine ⟨a + b, add_pos ha hb, ?_⟩
  intro x2 hx2
  have hL : (0 : ℝ) ≤ Real.log x2 ^ (2 : ℕ) := log_sq_nonneg x2 hx2
  have e1 : x2 / (2 : ℝ) ≤ (x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith
  have e2 : (x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ) ≤ (x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    linarith
  have f1 : ⌊x2 / (2 : ℝ)⌋₊ ≤ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ := Nat.floor_mono e1
  have f2 : ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ≤ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ := Nat.floor_mono e2
  have hsplit : Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊
      = Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊
      ∪ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hl : a * Real.log x2 ^ (2 : ℕ) ≤
      (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ) :=
    hlower x2 hx2
  have hu : b * Real.log x2 ^ (2 : ℕ) ≤
      (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ) :=
    hupper x2 hx2
  have hcard : ({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card
      = ({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card
      + ({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card := by
    have hdj : Disjoint (Finset.filter (fun p : ℕ => Nat.Prime p ∧ Odd p)
          (Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊))
          (Finset.filter (fun p : ℕ => Nat.Prime p ∧ Odd p)
          (Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊)) := by
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      have h1' := (Finset.mem_filter.mp hn1).1
      have h2' := (Finset.mem_filter.mp hn2).1
      simp only [Finset.mem_Ioc] at h1' h2'
      omega
    rw [hsplit, Finset.filter_union]
    exact Finset.card_union_of_disjoint hdj
  have hW : (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ)
      = (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ)
      + (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) := by
    exact_mod_cast hcard
  have hexp : (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      = (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      + (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      + (2 : ℝ) * (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ)
      * (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) := by
    rw [hW]
    ring
  have huv : (0 : ℝ) ≤ (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ)
      * (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) := by
    positivity
  have hle : (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      + (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      ≤ (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ) := by
    rw [hexp]
    linarith
  calc (a + b) * Real.log x2 ^ (2 : ℕ)
      = a * Real.log x2 ^ (2 : ℕ) + b * Real.log x2 ^ (2 : ℕ) := by ring
    _ ≤ (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ)
      + (({p ∈ Finset.Ioc ⌊(x2 + (61 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ) := add_le_add hl hu
    _ ≤ (({p ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * Real.log x2 ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p} : Finset ℕ).card : ℝ) ^ (2 : ℕ) := hle
