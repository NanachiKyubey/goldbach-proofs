import Mathlib

-- child 1 zh: 模 3 余 0 的偶数段：区间 [X,2X] 中「匹配半素数余因子对」个数少于 κ·n/(log n)³ 的 n 至多 X^(1-δ)/3 个。
-- child 1 en: For even n in the residue class 0 mod 3, at most X^(1-delta)/3 of the n in [X,2X] have fewer than kappa*n/(log n)^3 matched semiprime cofactor pairs.
-- child 2 zh: 模 3 余 1 的偶数段：同样的例外集至多 X^(1-δ)/3 个。
-- child 2 en: The same exceptional-set bound restricted to the residue class 1 mod 3, again at most X^(1-delta)/3.
-- child 3 zh: 模 3 余 2 的偶数段：同样的例外集至多 X^(1-δ)/3 个。
-- child 3 en: The same exceptional-set bound restricted to the residue class 2 mod 3, again at most X^(1-delta)/3.

/-!
`L-goldbach-farey-matched-semiprime-cofactors` is cut by the residue of n modulo 3, the
modulus that shapes the middle interval I n = [(n+2)/3, 2n/3] in which the matched
semiprime cofactor pairs are counted.  Each child bounds the exceptional set inside one
residue class by X^(1-delta)/3; the three classes cover every n, so the union has size at
most X^(1-delta), with kappa and delta taken as the minima of the three children.
-/

theorem Conjectures.Cuts.Cut22dad022d7d673921dfde12b
  (h₁ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 0 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3))
  (h₂ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 1 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3))
  (h₃ : by
    classical
    exact (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => n % 3 = 2 ∧ (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)/3)) :
  (by
    classical
    exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  intro I P V S Z₁ B good
  obtain ⟨κ₁, δ₁, hκ₁, hδ₁, hδ₁', T₁, hT₁⟩ := h₁
  obtain ⟨κ₂, δ₂, hκ₂, hδ₂, _, T₂, hT₂⟩ := h₂
  obtain ⟨κ₃, δ₃, hκ₃, hδ₃, _, T₃, hT₃⟩ := h₃
  refine ⟨min κ₁ (min κ₂ κ₃), min δ₁ (min δ₂ δ₃), ?_, ?_, ?_, max (max T₁ T₂) (max T₃ 1), ?_⟩
  · exact lt_min hκ₁ (lt_min hκ₂ hκ₃)
  · exact lt_min hδ₁ (lt_min hδ₂ hδ₃)
  · exact lt_of_le_of_lt (min_le_left _ _) hδ₁'
  · intro X hX
    have hX1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left _ _)) hX
    have hX2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left _ _)) hX
    have hX3 : T₃ ≤ X := le_trans (le_trans (le_max_left T₃ 1) (le_max_right _ _)) hX
    have hX0 : 1 ≤ X := le_trans (le_trans (le_max_right T₃ 1) (le_max_right _ _)) hX
    have h1 := hT₁ X hX1
    have h2 := hT₂ X hX2
    have h3 := hT₃ X hX3
    set G := (B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < min κ₁ (min κ₂ κ₃)*(n:ℝ)/(Real.log (n:ℝ))^3)
    let E₀ := (B X).filter (fun n => n % 3 = 0 ∧ (((I n).filter (good n)).card:ℝ) < κ₁*(n:ℝ)/(Real.log (n:ℝ))^3)
    let E₁ := (B X).filter (fun n => n % 3 = 1 ∧ (((I n).filter (good n)).card:ℝ) < κ₂*(n:ℝ)/(Real.log (n:ℝ))^3)
    let E₂ := (B X).filter (fun n => n % 3 = 2 ∧ (((I n).filter (good n)).card:ℝ) < κ₃*(n:ℝ)/(Real.log (n:ℝ))^3)
    have h1' : ((E₀.card : ℕ) : ℝ) ≤ (X:ℝ)^(1-δ₁)/3 := h1
    have h2' : ((E₁.card : ℕ) : ℝ) ≤ (X:ℝ)^(1-δ₂)/3 := h2
    have h3' : ((E₂.card : ℕ) : ℝ) ≤ (X:ℝ)^(1-δ₃)/3 := h3
    have hsub : G ⊆ (E₀ ∪ E₁) ∪ E₂ := by
      intro n hn
      have hnB : n ∈ B X := (Finset.mem_filter.mp hn).1
      have hbad := (Finset.mem_filter.mp hn).2
      have hnI : n ∈ Finset.Icc X (2*X) := (Finset.mem_filter.mp hnB).1
      have hn1 : 1 ≤ n := le_trans hX0 (Finset.mem_Icc.mp hnI).1
      have hpow : (0:ℝ) ≤ (Real.log (n:ℝ))^3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) 3
      have hm1 : min κ₁ (min κ₂ κ₃)*(n:ℝ)/(Real.log (n:ℝ))^3 ≤ κ₁*(n:ℝ)/(Real.log (n:ℝ))^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)) hpow
      have hm2 : min κ₁ (min κ₂ κ₃)*(n:ℝ)/(Real.log (n:ℝ))^3 ≤ κ₂*(n:ℝ)/(Real.log (n:ℝ))^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (Nat.cast_nonneg n)) hpow
      have hm3 : min κ₁ (min κ₂ κ₃)*(n:ℝ)/(Real.log (n:ℝ))^3 ≤ κ₃*(n:ℝ)/(Real.log (n:ℝ))^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (Nat.cast_nonneg n)) hpow
      have hres : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hres with h0 | h1'' | h2''
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnB, h0, lt_of_lt_of_le hbad hm1⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnB, h1'', lt_of_lt_of_le hbad hm2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnB, h2'', lt_of_lt_of_le hbad hm3⟩))
    have hcardN : G.card ≤ E₀.card + E₁.card + E₂.card := by
      have hc1 : G.card ≤ (E₀ ∪ E₁ ∪ E₂).card := Finset.card_le_card hsub
      have hc2 : (E₀ ∪ E₁ ∪ E₂).card ≤ (E₀ ∪ E₁).card + E₂.card := Finset.card_union_le _ _
      have hc3 : (E₀ ∪ E₁).card ≤ E₀.card + E₁.card := Finset.card_union_le _ _
      omega
    have hcard : ((G.card : ℕ) : ℝ) ≤ ((E₀.card : ℕ) : ℝ) + ((E₁.card : ℕ) : ℝ) + ((E₂.card : ℕ) : ℝ) := by
      have hN : ((G.card : ℕ) : ℝ) ≤ ((E₀.card + E₁.card + E₂.card : ℕ) : ℝ) := Nat.cast_le.mpr hcardN
      simpa only [Nat.cast_add] using hN
    have hXone : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX0
    have hr1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃)) :=
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_left δ₁ (min δ₂ δ₃)])
    have hr2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃)) :=
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃])
    have hr3 : (X:ℝ)^(1-δ₃) ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃)) :=
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃])
    have hb1 : (X:ℝ)^(1-δ₁)/3 ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃))/3 := div_le_div_of_nonneg_right hr1 (by norm_num)
    have hb2 : (X:ℝ)^(1-δ₂)/3 ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃))/3 := div_le_div_of_nonneg_right hr2 (by norm_num)
    have hb3 : (X:ℝ)^(1-δ₃)/3 ≤ (X:ℝ)^(1-min δ₁ (min δ₂ δ₃))/3 := div_le_div_of_nonneg_right hr3 (by norm_num)
    linarith
