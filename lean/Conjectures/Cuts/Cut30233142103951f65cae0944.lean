import Mathlib

open scoped BigOperators
open Finset

-- child 1 zh: 立方根以下一层的初筛上界：中央窗内与目标互素且最小素因子超过 Z₀ 截点的分母数，至多为主项加终筛体积的八分之一。
-- child 1 en: Upper bound one sieve layer below the cube root: central-window denominators coprime to the target whose least prime factor exceeds the Z₀ cutoff number at most the main term plus one eighth of the terminal volume.
-- child 2 zh: 立方根截点处的下界：中央窗内与目标互素且最小素因子超过立方根截点的分母数，至少为立方根截点主项减去终筛体积的八分之一。
-- child 2 en: Lower bound at the cube-root cutoff: central-window denominators coprime to the target whose least prime factor exceeds the cube-root cutoff number at least the cube-root main term minus one eighth of the terminal volume.

theorem Conjectures.Cuts.Cut30233142103951f65cae0944
    (hA :
      let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
      let Z₀ := fun n U : ℕ => ⌊(n:ℝ)^((1:ℝ)/(U:ℝ))⌋₊
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let Z₂ := Nat.sqrt
      let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
      ∃ UA : ℕ, 8 ≤ UA ∧ ∀ U : ℕ, UA ≤ U → ∃ N : ℕ, 64 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
        (S n (Z₀ n U) : ℝ) ≤ V n (Z₀ n U) + V n (Z₂ n)/8)
    (hB :
      let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
      let Z₀ := fun n U : ℕ => ⌊(n:ℝ)^((1:ℝ)/(U:ℝ))⌋₊
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let Z₂ := Nat.sqrt
      let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
      ∃ UB : ℕ, 8 ≤ UB ∧ ∀ U : ℕ, UB ≤ U → ∃ N : ℕ, 64 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
        V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n) : ℝ))
    : (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₀ := fun n U : ℕ => ⌊(n:ℝ)^((1:ℝ)/(U:ℝ))⌋₊; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ U₁ : ℕ, 8 ≤ U₁ ∧ ∀ U : ℕ, U₁ ≤ U → ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → let L := ((I n).filter (fun u => u.Coprime n ∧ Z₀ n U < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z₁ n)).card; (L:ℝ) ≤ V n (Z₀ n U) - V n (Z₁ n) + V n (Z₂ n)/4) := by
  intro I P V Z₀ Z₁ Z₂
  let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
  obtain ⟨UA, hUA8, hAU⟩ := hA
  obtain ⟨UB, hUB8, hBU⟩ := hB
  refine ⟨max UA UB, ?_, ?_⟩
  · exact le_trans hUA8 (le_max_left _ _)
  · intro U hU
    obtain ⟨NA, hNA64, hAN⟩ := hAU U (le_trans (le_max_left _ _) hU)
    obtain ⟨NB, hNB64, hBN⟩ := hBU U (le_trans (le_max_right _ _) hU)
    refine ⟨max NA NB, le_trans hNA64 (le_max_left _ _), ?_⟩
    intro n hn he
    let late := fun n : ℕ => (I n).filter (fun u => u.Coprime n ∧ Z₀ n U < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z₁ n)
    change ((late n).card : ℝ) ≤ V n (Z₀ n U) - V n (Z₁ n) + V n (Z₂ n)/4
    have hn64 : 64 ≤ n := le_trans hNA64 (le_trans (le_max_left _ _) hn)
    have hU8 : 8 ≤ U := le_trans hUA8 (le_trans (le_max_left _ _) hU)
    have hU3 : 3 ≤ U := by omega
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : (1:ℝ)/(U:ℝ) ≤ (1/3:ℝ) := by
      have h3 : (3:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU3
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) h3
    have hZ0Z1 : Z₀ n U ≤ Z₁ n :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hexp)
    have hsplit : (S n (Z₀ n U)) = (late n).card + (S n (Z₁ n)) := by
      have hunion : (I n).filter (fun u => u.Coprime n ∧ Z₀ n U < (u*(n-u)).minFac)
          = (late n) ∪ (I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac) := by
        ext u
        simp only [late, mem_union, mem_filter]
        constructor
        · rintro ⟨hI, hc, hlt⟩
          by_cases hle : (u*(n-u)).minFac ≤ Z₁ n
          · exact Or.inl ⟨hI, hc, hlt, hle⟩
          · exact Or.inr ⟨hI, hc, lt_of_not_ge hle⟩
        · rintro (⟨hI, hc, hlt, hle⟩ | ⟨hI, hc, hlt⟩)
          · exact ⟨hI, hc, hlt⟩
          · exact ⟨hI, hc, lt_of_le_of_lt hZ0Z1 hlt⟩
      have hdisj : Disjoint (late n) ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)) := by
        rw [Finset.disjoint_left]
        intro u hu hv
        simp only [late, mem_filter] at hu hv
        exact absurd hu.2.2.2 (not_le.mpr hv.2.2)
      have hcard : ((I n).filter (fun u => u.Coprime n ∧ Z₀ n U < (u*(n-u)).minFac)).card
          = (late n).card + ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      change ((I n).filter (fun u => u.Coprime n ∧ Z₀ n U < (u*(n-u)).minFac)).card
          = (late n).card + ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)).card
      exact hcard
    have hcast : (S n (Z₀ n U) : ℝ) = ((late n).card : ℝ) + (S n (Z₁ n) : ℝ) := by
      have h1 : ((S n (Z₀ n U) : ℕ) : ℝ) = (((late n).card + (S n (Z₁ n)) : ℕ) : ℝ) := by
        rw [hsplit]
      push_cast at h1
      linarith
    have hS0 : (S n (Z₀ n U) : ℝ) ≤ V n (Z₀ n U) + V n (Z₂ n)/8 := by
      have h := hAN n (le_trans (le_max_left _ _) hn) he
      change (S n (Z₀ n U) : ℝ) ≤ V n (Z₀ n U) + V n (Z₂ n)/8 at h
      exact h
    have hS1 : V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n) : ℝ) := by
      have h := hBN n (le_trans (le_max_right _ _) hn) he
      change V n (Z₁ n) - V n (Z₂ n)/8 ≤ (S n (Z₁ n) : ℝ) at h
      exact h
    linarith