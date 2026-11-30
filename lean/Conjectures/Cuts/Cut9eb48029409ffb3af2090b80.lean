import Mathlib

-- child 1 zh: 短区间筛下界。存在 c>0 与 N₀，使每个充分大偶数 N 的每个允许窗口 [A,A+H] 内，补数 m=N-p 至少为 2 且没有小素因子（m 的每个素因子 q 都满足 N<q^10）的素数 p 至少有 c·C₀·D·H/(log N)² 个。这是对粗糙候选集 R 的短区间筛法下界，不涉及素数或半素数补数。
-- child 1 en: Short-interval sifting lower bound. There are c>0 and N₀ such that in every admissible window [A,A+H] of every sufficiently large even N, at least c·C₀·D·H/(log N)² primes p have a complement m=N-p that is at least 2 and has no small prime factor (every prime divisor q of m satisfies N<q^10). This is a short-interval sieve bound on the rough candidate set R and says nothing about prime or semiprime complements.
-- child 2 zh: 三因子尾项节省。存在 δ>0 与 N₁，使同一窗口内补数带重数至少有三个素因子（等价地：去掉最小素因子后余下的因子既不等于 1 也不是素数；再等价地：连取两次最小素因子后余下的因子至少为 2，即 m=q₁·q₂·r 且 q₁ q₂ 为素数、r≥2）的候选至多占同一粗糙候选集 R 的 1-δ 比例。这是独立于 child 1 的上界型筛法估计。
-- child 2 en: Three-factor tail saving. There are δ>0 and N₁ such that in the same window the candidates whose complement has at least three prime factors counted with multiplicity (equivalently: after removing its least prime factor the remaining cofactor is neither 1 nor prime; equivalently: removing the two successive least prime factors leaves a cofactor of at least 2, i.e. m=q₁·q₂·r with q₁ q₂ prime and r≥2) make up at most a 1-δ proportion of the same rough candidate set R. This upper-bound sieve estimate is independent of child 1.

theorem Conjectures.Cuts.Cut9eb48029409ffb3af2090b80
    (h₁ : let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1;
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N →
        (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) →
        let R := (Finset.Icc A (A+H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧ ∀ q ∈ (N - p).primeFactors, N < q ^ 10);
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2);
        c*C₀*D*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (R.card : ℝ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N →
        (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) →
        let R := (Finset.Icc A (A+H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧ ∀ q ∈ (N - p).primeFactors, N < q ^ 10);
        let T := R.filter (fun p => (N - p) / (N - p).minFac ≠ 1 ∧ ¬ Nat.Prime ((N - p) / (N - p).minFac));
        (T.card : ℝ) ≤ (1 - δ) * (R.card : ℝ)) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → let S := (Finset.Icc A (A+H)).filter (fun p => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); c*C₀*D*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ)) := by
  classical
  dsimp only
  obtain ⟨c, hc, N₁, hR⟩ := h₁
  obtain ⟨δ, hδ, N₂, hT⟩ := h₂
  refine ⟨δ * c, mul_pos hδ hc, max N₁ N₂, ?_⟩
  intro N A H hN hEven h2A hAH hH1 hH2
  have hN₁ : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hN
  have hN₂ : N₂ ≤ N := le_trans (le_max_right N₁ N₂) hN
  set C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
  set D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
  set R : Finset ℕ :=
    (Finset.Icc A (A+H)).filter
      (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧ ∀ q ∈ (N - p).primeFactors, N < q ^ 10)
  set S : Finset ℕ :=
    (Finset.Icc A (A+H)).filter
      (fun p => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))
  set T : Finset ℕ :=
    R.filter (fun p => (N - p) / (N - p).minFac ≠ 1 ∧ ¬ Nat.Prime ((N - p) / (N - p).minFac))
  show δ * c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ))^2 ≤ (S.card : ℝ)
  have hRc : c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ))^2 ≤ (R.card : ℝ) :=
    hR N A H hN₁ hEven h2A hAH hH1 hH2
  have hTc : (T.card : ℝ) ≤ (1 - δ) * (R.card : ℝ) :=
    hT N A H hN₂ hEven h2A hAH hH1 hH2
  -- a rough candidate outside the three-factor tail has a prime or semiprime complement
  have hsub : R \ T ⊆ S := by
    intro p hp
    obtain ⟨hpR, hpT⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpIcc, hpP, hm2, _hrough⟩ := Finset.mem_filter.mp hpR
    refine Finset.mem_filter.mpr ⟨hpIcc, hpP, ?_⟩
    have hm1 : N - p ≠ 1 := by omega
    have hq : Nat.Prime (N - p).minFac := Nat.minFac_prime hm1
    have hmul : N - p = (N - p).minFac * ((N - p) / (N - p).minFac) :=
      (Nat.div_mul_cancel (Nat.minFac_dvd (N - p))).symm.trans (Nat.mul_comm _ _)
    have htail : (N - p) / (N - p).minFac = 1 ∨ Nat.Prime ((N - p) / (N - p).minFac) := by
      by_contra hcon
      apply hpT
      exact Finset.mem_filter.mpr ⟨hpR, fun h1 => hcon (Or.inl h1), fun hpr => hcon (Or.inr hpr)⟩
    rcases htail with h1 | hpr
    · left
      have hq1 : (N - p).minFac = N - p := by
        calc (N - p).minFac = (N - p).minFac * 1 := (mul_one _).symm
          _ = (N - p).minFac * ((N - p) / (N - p).minFac) := by rw [h1]
          _ = N - p := hmul.symm
      exact Eq.mp (congrArg Nat.Prime hq1) hq
    · exact Or.inr ⟨hq, hpr⟩
  have hTsub : T ⊆ R := Finset.filter_subset _ _
  have hcard1 : (R \ T).card ≤ S.card := Finset.card_le_card hsub
  have hcard2 : (R \ T).card = R.card - T.card := Finset.card_sdiff_of_subset hTsub
  have hcast : ((R \ T).card : ℝ) = (R.card : ℝ) - (T.card : ℝ) := by
    rw [hcard2, Nat.cast_sub (Finset.card_le_card hTsub)]
  have hδR : δ * (R.card : ℝ) ≤ ((R \ T).card : ℝ) := by
    rw [hcast]
    calc δ * (R.card : ℝ) = (R.card : ℝ) - (1 - δ) * (R.card : ℝ) := by ring
      _ ≤ (R.card : ℝ) - (T.card : ℝ) := sub_le_sub_left hTc (R.card : ℝ)
  have hmain : δ * (c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ))^2) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hRc (le_of_lt hδ))
      (le_trans hδR (Nat.cast_le.mpr hcard1))
  calc δ * c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ))^2
      = δ * (c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ))^2) := by ring
    _ ≤ (S.card : ℝ) := hmain
