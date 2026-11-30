import Mathlib

-- child 1 zh: 窗口起点 X 为偶数时：[X,2X] 中「匹配半素数余因子对」个数少于 κ·n/(log n)³ 的 n 至多 X^(1-δ) 个。
-- child 1 en: For even window start X, at most X^(1-delta) of the n in [X,2X] have fewer than kappa*n/(log n)^3 matched semiprime cofactor pairs.
-- child 2 zh: 窗口起点 X 为奇数时：同样的例外集至多 X^(1-δ) 个。
-- child 2 en: The same exceptional-set bound for odd window start X, again at most X^(1-delta).

/-!
`L-goldbach-farey-matched-semiprime-cofactors` is cut by the parity of the window start X.
One child bounds the exceptional set for windows whose left end is even, the other for
windows whose left end is odd.  Every window start falls in exactly one of the two cases,
so the parent statement follows case by case, with kappa and delta taken as the minima of
the two children.
-/

theorem Conjectures.Cuts.Cut3950da1a2b9b0ec21c8a6bbf
  (h₁ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, X % 2 = 0 → (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)))
  (h₂ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, X % 2 = 1 → (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ))) :
  (by
    classical
    exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  intro I P V S Z₁ B good
  obtain ⟨κ₁, δ₁, hκ₁, hδ₁, hδ₁', T₁, hT₁⟩ := h₁
  obtain ⟨κ₂, δ₂, hκ₂, hδ₂, _, T₂, hT₂⟩ := h₂
  refine ⟨min κ₁ κ₂, min δ₁ δ₂, ?_, ?_, ?_, max (max T₁ T₂) 1, ?_⟩
  · exact lt_min hκ₁ hκ₂
  · exact lt_min hδ₁ hδ₂
  · exact lt_of_le_of_lt (min_le_left _ _) hδ₁'
  · intro X hX
    have hX1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
    have hX2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
    have hX0 : 1 ≤ X := le_trans (le_max_right (max T₁ T₂) 1) hX
    have hXone : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX0
    by_cases hpar : X % 2 = 0
    · have h1 := hT₁ X hX1 hpar
      set G := (B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < min κ₁ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3)
      let E := (B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ₁*(n:ℝ)/(Real.log (n:ℝ))^3)
      have h1' : ((E.card : ℕ) : ℝ) ≤ (X:ℝ)^(1-δ₁) := h1
      have hsub : G ⊆ E := by
        intro n hn
        have hnB : n ∈ B X := (Finset.mem_filter.mp hn).1
        have hbad := (Finset.mem_filter.mp hn).2
        have hnI : n ∈ Finset.Icc X (2*X) := (Finset.mem_filter.mp hnB).1
        have hn1 : 1 ≤ n := le_trans hX0 (Finset.mem_Icc.mp hnI).1
        have hpow : (0:ℝ) ≤ (Real.log (n:ℝ))^3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) 3
        have hm : min κ₁ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3 ≤ κ₁*(n:ℝ)/(Real.log (n:ℝ))^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)) hpow
        exact Finset.mem_filter.mpr ⟨hnB, lt_of_lt_of_le hbad hm⟩
      have hcard : ((G.card : ℕ) : ℝ) ≤ ((E.card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hr : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) :=
        Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_left δ₁ δ₂])
      linarith
    · have hpar1 : X % 2 = 1 := by omega
      have h2 := hT₂ X hX2 hpar1
      set G := (B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < min κ₁ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3)
      let E := (B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ₂*(n:ℝ)/(Real.log (n:ℝ))^3)
      have h2' : ((E.card : ℕ) : ℝ) ≤ (X:ℝ)^(1-δ₂) := h2
      have hsub : G ⊆ E := by
        intro n hn
        have hnB : n ∈ B X := (Finset.mem_filter.mp hn).1
        have hbad := (Finset.mem_filter.mp hn).2
        have hnI : n ∈ Finset.Icc X (2*X) := (Finset.mem_filter.mp hnB).1
        have hn1 : 1 ≤ n := le_trans hX0 (Finset.mem_Icc.mp hnI).1
        have hpow : (0:ℝ) ≤ (Real.log (n:ℝ))^3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) 3
        have hm : min κ₁ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3 ≤ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)) hpow
        exact Finset.mem_filter.mpr ⟨hnB, lt_of_lt_of_le hbad hm⟩
      have hcard : ((G.card : ℕ) : ℝ) ≤ ((E.card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hr : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) :=
        Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_right δ₁ δ₂])
      linarith
