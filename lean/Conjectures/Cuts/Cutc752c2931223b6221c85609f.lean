import Mathlib

-- child 1 zh: 充分大偶数的中央三分之一区间内，最小素因子超过立方根且与目标有公因子的整数，其数目至多占终筛体积的千分之三。
-- child 1 en: In the central third, integers with least prime factor above the cube root and a common factor with the even target eventually occupy at most three thousandths of the terminal volume.
-- child 2 zh: 在中点左边只计与目标互素的配对，保留两侧截断和至少一侧超过五分之二次幂的条件，其数目最终至多占终筛体积的十六分之三。
-- child 2 en: Below the midpoint count coprime pairs subject to both original caps and the original either-side threshold. Their count is eventually at most three sixteenths of the terminal volume.

theorem Conjectures.Cuts.Cutc752c2931223b6221c85609f
    (hShared :
      let window := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
      let volume := fun n : ℕ => ((window n).card : ℝ) * (n.totient : ℝ) / n *
        ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        (((window n).filter fun m => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊ < m.minFac ∧ ¬m.Coprime n).card : ℝ) ≤
          (3/1000 : ℝ) * volume n)
    (hHalf :
      let window := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
      let rough := fun n : ℕ => (window n).filter fun m =>
        ⌊(n : ℝ)^(1/3 : ℝ)⌋₊ < m.minFac ∧ m.minFac.Prime ∧ (m / m.minFac).Prime
      let volume := fun n : ℕ => ((window n).card : ℝ) * (n.totient : ℝ) / n *
        ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
      let pairs := fun n : ℕ => (rough n).filter fun m => n-m ∈ rough n
      let cap := fun n : ℕ => ⌊Real.exp (Real.log (n : ℝ)/2 - 2*Real.log (n : ℝ)^(2/3 : ℝ))⌋₊
      let high := fun n : ℕ => ⌊(n : ℝ)^(2/5 : ℝ)⌋₊
      let target := fun n : ℕ => (pairs n).filter fun m =>
        m.minFac ≤ cap n ∧ (n-m).minFac ≤ cap n ∧ (high n < m.minFac ∨ high n < (n-m).minFac)
      ∃ N : ℕ, ∀ n ≥ N, Even n →
        (((target n).filter fun m => m.Coprime n ∧ 2*m < n).card : ℝ) ≤ (3/16 : ℝ) * volume n) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ (x7 x9 < x12.minFac ∨ x7 x9 < (x9 - x12).minFac)}.card : ℝ) ≤ (189 / 500 : ℝ) * x4 x9) := by
  intro window primes rough volume pairs cap high
  obtain ⟨N₁,hs⟩ := hShared
  obtain ⟨N₂,hh⟩ := hHalf
  refine ⟨max 3 (max N₁ N₂), ?_⟩
  intro n hn heven
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  let target := (pairs n).filter fun m =>
    m.minFac ≤ cap n ∧ (n-m).minFac ≤ cap n ∧ (high n < m.minFac ∨ high n < (n-m).minFac)
  let shared := (window n).filter fun m => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊ < m.minFac ∧ ¬m.Coprime n
  let left := target.filter fun m => m.Coprime n ∧ 2*m < n
  have hshared : (shared.card : ℝ) ≤ (3/1000 : ℝ) * volume n := hs n hn₁ heven
  have hleft : (left.card : ℝ) ≤ (3/16 : ℝ) * volume n := hh n hn₂ heven
  have cover : target ⊆ shared ∪ (left ∪ left.image (fun m => n-m)) := by
    intro m hm
    obtain ⟨hp,hcap,hcap',hhigh⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmr,hnmr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw,hrough,_,_⟩ := Finset.mem_filter.mp hmr
    have hup := (Finset.mem_Icc.mp hw).2
    have hle : m ≤ n := by omega
    have back : n-(n-m) = m := by omega
    by_cases hc : m.Coprime n
    · apply Finset.mem_union_right
      by_cases hsmall : 2*m < n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hc,hsmall⟩)
      · have hne : 2*m ≠ n := by
          intro hfix
          have hd : m ∣ n := ⟨2, by omega⟩
          have hone : m = 1 := by simpa only [Nat.Coprime, Nat.gcd_eq_left hd] using hc
          omega
        have href : n-m ∈ target := by
          apply Finset.mem_filter.mpr
          rw [back]
          exact ⟨Finset.mem_filter.mpr ⟨hnmr,back.symm ▸ hmr⟩,hcap',hcap,hhigh.symm⟩
        have hcop : (n-m).Coprime n := by
          apply (Nat.coprime_sub_self_right (Nat.sub_le n m)).mp
          rw [back]
          exact (Nat.coprime_sub_self_left hle).mpr hc.symm
        have hmem : n-m ∈ left := Finset.mem_filter.mpr ⟨href,hcop,by omega⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-m,hmem,back⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,hrough,hc⟩)
  have count : target.card ≤ shared.card + (left.card + left.card) := calc
    _ ≤ (shared ∪ (left ∪ left.image (fun m => n-m))).card := Finset.card_le_card cover
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) _)
  change (target.card : ℝ) ≤ (189/500 : ℝ) * volume n
  have hcount : (target.card : ℝ) ≤ shared.card + ((left.card : ℝ) + left.card) := by
    exact_mod_cast count
  linarith only [hcount,hshared,hleft]
