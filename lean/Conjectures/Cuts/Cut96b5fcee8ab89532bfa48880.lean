import Mathlib

-- child 1 zh: 对每个正的 ε≤1，允许的不同六幂偏移数在充分大偶数 N 上至少为 c(log N)^6，其中 c>0 可依赖 ε。
-- child 1 en: For each positive epsilon at most one, admissible distinct six-power shifts have cardinality at least c times log N to the sixth for some positive c and all large even N.
-- child 2 zh: 对每个正的 ε≤1，允许偏移中不能使 N 减去该偏移成为两个素数之和的偏移数，是 (log N)^6 的小 o，沿偶数 N 一致成立。
-- child 2 en: For each positive epsilon at most one, the admissible shifts leaving no two-prime representation are little o of log N to the sixth along the even integers.
-- The first premise is a counting problem about six powers of two.
-- The second isolates the analytic intersection with the Goldbach exceptional set.
-- Taking the same positive constant in both bounds leaves a good shift.
-- The prime pair can then be reordered without changing its sum.

theorem Conjectures.Cuts.Cut96b5fcee8ab89532bfa48880
    (h_mass :
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
        ∀ N : ℕ, N₀ ≤ N → Even N →
          c * (Real.log (N : ℝ)) ^ 6 ≤
            (({s : ℕ | s ≤ N ∧
              ∃ a : Fin 6 → ℕ, s = ∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) ∧
                (s : ℝ) ≤ (N : ℝ) ^ ε}.ncard : ℕ) : ℝ))
    (h_bad :
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ c : ℝ, 0 < c → ∃ N₀ : ℕ,
        ∀ N : ℕ, N₀ ≤ N → Even N →
          (({s : ℕ | (s ≤ N ∧
            ∃ a : Fin 6 → ℕ, s = ∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) ∧
              (s : ℝ) ≤ (N : ℝ) ^ ε) ∧
                ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + q + s}.ncard : ℕ) : ℝ)
            < c * (Real.log (N : ℝ)) ^ 6) :
    (∀ x1 ≤ (1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1 ∧ x10 ≤ x9) := by
  classical
  intro ε hε₁ hε₀ hε₂
  obtain ⟨c, Nmass, hc, hmass⟩ := h_mass ε hε₀ hε₁
  obtain ⟨Nbad, hbad⟩ := h_bad ε hε₀ hε₁ c hc
  refine ⟨max Nmass Nbad, ?_⟩
  intro N hN hEven
  have hm := hmass N ((le_max_left Nmass Nbad).trans hN) hEven
  have hb := hbad N ((le_max_right Nmass Nbad).trans hN) hEven
  let S : Set ℕ := {s | s ≤ N ∧
    ∃ a : Fin 6 → ℕ, s = ∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) ∧
      (s : ℝ) ≤ (N : ℝ) ^ ε}
  have hm' : c * (Real.log (N : ℝ)) ^ 6 ≤ (S.ncard : ℝ) := hm
  have hb' : ({s : ℕ | s ∈ S ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + q + s}.ncard : ℝ)
      < c * (Real.log (N : ℝ)) ^ 6 := hb
  have hgood : ∃ s ∈ S, ∃ p q : ℕ,
      Nat.Prime p ∧ Nat.Prime q ∧ N = p + q + s := by
    by_contra h
    have hno : ∀ s ∈ S, ¬ ∃ p q : ℕ,
        Nat.Prime p ∧ Nat.Prime q ∧ N = p + q + s := by
      intro s hs hpq
      exact h ⟨s, hs, hpq⟩
    have heq : {s : ℕ | s ∈ S ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + q + s} = S := by
      ext s
      exact ⟨fun hs => hs.1, fun hs => ⟨hs, hno s hs⟩⟩
    rw [heq] at hb'
    exact (not_lt_of_ge hm') hb'
  obtain ⟨s, hs, p, q, hp, hq, hsum⟩ := hgood
  obtain ⟨a, ha, hbound⟩ := hs.2
  rw [ha] at hsum hbound
  by_cases horder : q ≤ p
  · exact ⟨p, q, hp, hq, a, hsum, hbound, horder⟩
  · refine ⟨q, p, hq, hp, a, ?_, hbound, ?_⟩
    · simpa only [Nat.add_comm p q] using hsum
    · omega
