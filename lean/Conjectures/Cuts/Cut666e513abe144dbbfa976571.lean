import Mathlib

-- child 1 zh: 在充分大偶数的中央窗内，素数 p 的补数最小素因子的立方超过 N 的计数至少为原题尺度的 33/20。
-- child 1 en: For all sufficiently large even N the central primes p with cube of the least prime factor of N-p above N have count at least 33/20 of the original scale.
-- child 2 zh: 对充分大偶数 N，满足 q≤r、q³>N 且 N−qr 为中央窗内素数的素数因子对至多为原题尺度的 3/4，允许 q=r。
-- child 2 en: For all sufficiently large even N the ordered-by-size prime factors q and r with q cubed above N and N-qr a central prime give at most 3/4 of the original scale, including equal factors.

-- surfacebuaa-maker 在 Codex 协助下将中央窗筛余计数与有序半素数因子对计数相连，保留平方情形。
-- 上游双素数分支来自 jstzwj 的 PR 5164。最小素因子论证改写自本仓库 BuchstabCount30.quotient_prime，改用整数立方阈值。
-- 参考社区模块 Conjectures.Cuts.Taskcaa983ad2e4cf85fd9e7f35d，沿用仓库的 Apache 2.0 许可。

theorem Conjectures.Cuts.Cut666e513abe144dbbfa976571
    (hrough : ∃ B : ℕ, ∀ N : ℕ, B ≤ N → Even N →
      (33 / 20 : ℝ) * (((∏' l : ℕ, if Nat.Prime l ∧ 2 < l then (1 : ℝ) - 1 / ((l : ℝ) - 1) ^ 2 else 1) *
          ∏ l ∈ N.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2)) *
          (N : ℝ) / Real.log (N : ℝ) ^ 2) ≤ (((Finset.range (N + 1)).filter (fun p =>
          Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ N < (N - p).minFac ^ 3)).card : ℝ))
    (hswitch : ∃ B : ℕ, ∀ N : ℕ, B ≤ N → Even N →
      ((((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
          (fun qr => Nat.Prime qr.1 ∧ Nat.Prime qr.2 ∧ qr.1 ≤ qr.2 ∧ N < qr.1 ^ 3 ∧
            qr.1 * qr.2 ≤ N ∧ Nat.Prime (N - qr.1 * qr.2) ∧
            N ≤ 4 * (N - qr.1 * qr.2) ∧ 4 * (N - qr.1 * qr.2) ≤ 3 * N)).card : ℝ) ≤ (3 / 4 : ℝ) * (((∏' l : ℕ, if Nat.Prime l ∧ 2 < l then (1 : ℝ) - 1 / ((l : ℝ) - 1) ^ 2 else 1) *
          ∏ l ∈ N.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2)) *
          (N : ℝ) / Real.log (N : ℝ) ^ 2)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)}.card : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := hrough
  obtain ⟨C, hC⟩ := hswitch
  refine ⟨max 8 (max B C), ?_⟩
  intro N hN hEven
  have h8 : 8 ≤ N := (Nat.le_max_left _ _).trans hN
  have hBC : max B C ≤ N := (Nat.le_max_right _ _).trans hN
  let scale : ℝ := (((∏' l : ℕ, if Nat.Prime l ∧ 2 < l then (1 : ℝ) - 1 / ((l : ℝ) - 1) ^ 2 else 1) *
          ∏ l ∈ N.primeFactors with 2 < l, ((l : ℝ) - 1) / ((l : ℝ) - 2)) *
          (N : ℝ) / Real.log (N : ℝ) ^ 2)
  let rough := ((Finset.range (N + 1)).filter (fun p =>
          Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ N < (N - p).minFac ^ 3))
  let pairs := (((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
          (fun qr => Nat.Prime qr.1 ∧ Nat.Prime qr.2 ∧ qr.1 ≤ qr.2 ∧ N < qr.1 ^ 3 ∧
            qr.1 * qr.2 ≤ N ∧ Nat.Prime (N - qr.1 * qr.2) ∧
            N ≤ 4 * (N - qr.1 * qr.2) ∧ 4 * (N - qr.1 * qr.2) ≤ 3 * N))
  let primes := ((Finset.range (N + 1)).filter (fun p =>
          Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ Nat.Prime (N - p)))
  let project := fun qr : ℕ × ℕ => N - qr.1 * qr.2
  have cover : rough ⊆ primes ∪ pairs.image project := by
    intro p hp
    obtain ⟨hpRange, hpPrime, hleft, hright, hcut⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := by omega
    by_cases hc : Nat.Prime (N - p)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpRange, hpPrime, hleft, hright, hc⟩)
    · let m := N - p
      let q := m.minFac
      let r := m / q
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hmN : m ≤ N := Nat.sub_le _ _
      have hq : Nat.Prime q := Nat.minFac_prime (by omega : m ≠ 1)
      have hqr : q ≤ r := Nat.minFac_le_div (by omega : 0 < m) hc
      have hprod : q * r = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hr : Nat.Prime r := by
        have hr2 : 2 ≤ r := hq.two_le.trans hqr
        by_contra hn
        have hs : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega : 0 < r) hn
        have hd : r.minFac ∣ m := by
          rw [← hprod]
          exact (Nat.minFac_dvd r).trans (dvd_mul_left r q)
        have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le hd
        have hcube : q ^ 3 ≤ N := calc
          q ^ 3 = q * q ^ 2 := by ring
          _ ≤ q * r := Nat.mul_le_mul_left q ((Nat.pow_le_pow_left hmin 2).trans hs)
          _ = m := hprod
          _ ≤ N := hmN
        exact (not_lt_of_ge hcube) hcut
      have hqN : q ≤ N := (Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)).trans hmN
      have hrN : r ≤ N := (Nat.div_le_self m q).trans hmN
      have hback : N - q * r = p := by rw [hprod]; dsimp [m]; omega
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(q, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩, hback⟩
      change q.Prime ∧ r.Prime ∧ q ≤ r ∧ N < q ^ 3 ∧ q * r ≤ N ∧ _
      refine ⟨hq, hr, hqr, hcut, hprod.le.trans hmN, ?_⟩
      change Nat.Prime (N - q * r) ∧ N ≤ 4 * (N - q * r) ∧ 4 * (N - q * r) ≤ 3 * N
      rw [hback]
      exact ⟨hpPrime, hleft, hright⟩
  have hcard : rough.card ≤ primes.card + pairs.card :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hcardR : (rough.card : ℝ) ≤ (primes.card : ℝ) + (pairs.card : ℝ) := by exact_mod_cast hcard
  have hlo : (33 / 20 : ℝ) * scale ≤ (rough.card : ℝ) := hB N ((Nat.le_max_left _ _).trans hBC) hEven
  have hup : (pairs.card : ℝ) ≤ (3 / 4 : ℝ) * scale := hC N ((Nat.le_max_right _ _).trans hBC) hEven
  change (9 / 10 : ℝ) * scale ≤ (primes.card : ℝ)
  linarith only [hlo, hup, hcardR]
