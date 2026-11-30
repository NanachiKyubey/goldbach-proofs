import Mathlib

-- child 1 en: On dyadic central windows, primes whose complement has least prime factor above the sixth-root cutoff have eventual count at least (6/5)n/log² n.
-- child 1 zh: 在二次幂目标的中心窗内，互补数最小素因子超过六次根的素数候选最终至少有 (6/5)n/log² n 个。
-- child 2 en: Among those same screened candidates, the eventual count with a nonprime complement is at most (11/10)n/log² n.
-- child 2 zh: 在同一筛余集合中，互补数非素的候选最终至多有 (11/10)n/log² n 个。

set_option maxHeartbeats 600000 in
theorem Conjectures.Cuts.Cut0ae49e271beae608b9606a27
    (hSurvive : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ := 2 ^ k
      let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
      let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac ^ 6)
      (6/5 : ℝ) * n / (Real.log n)^2 ≤ (A.card : ℝ))
    (hLoss : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let n : ℕ := 2 ^ k
      let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
      let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac ^ 6)
      ((A.filter (fun p => ¬ Nat.Prime (n-p))).card : ℝ) ≤
        (11/10 : ℝ) * n / (Real.log n)^2) :
(∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 : ℕ),         x2 ≤ x3 →           have x5 : ℕ := (2 : ℕ) ^ x3;           have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};           x1 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) ≤ ↑{x7 ∈ x6 | Nat.Prime x7 ∧ Nat.Prime (x5 - x7)}.card) := by
  obtain ⟨K, hK⟩ := hSurvive
  obtain ⟨L, hL⟩ := hLoss
  refine ⟨1/10, by norm_num, max K L, ?_⟩
  intro k hk
  let n : ℕ := 2 ^ k
  let W := (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)
  let A := W.filter (fun p => Nat.Prime p ∧ n < (n-p).minFac ^ 6)
  let good := A.filter (fun p => Nat.Prime (n-p))
  let bad := A.filter (fun p => ¬ Nat.Prime (n-p))
  let pairs := W.filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
  have hs : (6/5 : ℝ) * n / (Real.log n)^2 ≤ (A.card : ℝ) :=
    hK k (le_trans (le_max_left _ _) hk)
  have hl : (bad.card : ℝ) ≤ (11/10 : ℝ) * n / (Real.log n)^2 :=
    hL k (le_trans (le_max_right _ _) hk)
  have hpartition : good.card + bad.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun p => Nat.Prime (n-p))
  have hsub : good ⊆ pairs := by
    intro p hp
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw, hp', _⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hw, hp', hc⟩
  have hcount : (A.card : ℝ) ≤ (pairs.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (hpartition ▸ Nat.add_le_add_right (Finset.card_le_card hsub) bad.card :
      A.card ≤ pairs.card + bad.card)
  change (1/10 : ℝ) * n / (Real.log n)^2 ≤ (pairs.card : ℝ)
  have budget (u v : ℝ) : (1/10 : ℝ) * u / v = (6/5 : ℝ) * u / v - (11/10 : ℝ) * u / v := by
    ring
  calc
    _ = (6/5 : ℝ) * n / (Real.log n)^2 - (11/10 : ℝ) * n / (Real.log n)^2 := budget _ _
    _ ≤ (pairs.card : ℝ) :=
      sub_le_iff_le_add.mpr (hs.trans (hcount.trans (add_le_add (le_refl (pairs.card : ℝ)) hl)))
