import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

open scoped BigOperators
open Finset

-- child 1 zh: 立方根截点处的初筛上界：中央窗内与目标互素且最小素因子超过立方根截点的分母数，至多为主项加终筛体积的八分之一。
-- child 1 en: Initial-sieve upper bound at the cube-root cutoff: central-window denominators coprime to the target whose least prime factor exceeds the cube-root cutoff number at most the main term plus one eighth of the terminal volume.
-- child 2 zh: 终筛下界：中央窗内与目标互素且最小素因子超过平方根截点的分母数，至少为终筛体积的八分之五。
-- child 2 en: Terminal lower bound: central-window denominators coprime to the target whose least prime factor exceeds the square-root cutoff number at least five eighths of the terminal volume.

theorem Conjectures.Cuts.Cutd90cb112fcf7c68f03948c29
    (hUpper :
      let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
      let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let Z₂ := Nat.sqrt
      ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n → (S n (Z₁ n):ℝ) ≤ V n (Z₁ n) + V n (Z₂ n)/8)
    (hLower :
      let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
      let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
      let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
      let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
      let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let Z₂ := Nat.sqrt
      ∃ N₂ : ℕ, 64 ≤ N₂ ∧ ∀ n : ℕ, N₂ ≤ n → Even n → (5/8:ℝ)*V n (Z₂ n) ≤ (S n (Z₂ n):ℝ)) :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → let L := ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z₂ n)).card; (L:ℝ) ≤ V n (Z₁ n) - V n (Z₂ n) + V n (Z₂ n)/2) := by
  let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
  let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
  let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
  let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card
  let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let Z₂ := Nat.sqrt
  let late := fun n : ℕ => (I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z₂ n)
  obtain ⟨N₁, hN₁, hU⟩ := hUpper
  obtain ⟨N₂, hN₂, hL⟩ := hLower
  refine ⟨max N₁ N₂, ?_, ?_⟩
  · exact le_trans hN₁ (le_max_left _ _)
  · intro n hn he
    change ((late n).card : ℝ) ≤ V n (Z₁ n) - V n (Z₂ n) + V n (Z₂ n)/2
    have hn64 : 64 ≤ n := le_trans (le_trans hN₁ (le_max_left _ _)) hn
    have hcube : (Z₁ n)^3 ≤ n := by
      have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
      have hle : ((Z₁ n : ℕ) : ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
      have h3 : (((Z₁ n : ℕ) : ℝ))^3 ≤ ((n:ℝ)^(1/3:ℝ))^3 := pow_le_pow_left₀ (by positivity) hle 3
      have hpow : (((n:ℝ)^(1/3:ℝ))^(3:ℕ)) = (n:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
        norm_num
      rw [hpow] at h3
      exact_mod_cast h3
    have hZ1pos : 1 ≤ Z₁ n := by
      have hle : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
        have h1 : (1:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
          Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num)
            (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n))
            (show (0:ℝ) ≤ 1/3 by norm_num)
        rwa [Real.one_rpow] at h1
      exact Nat.le_floor hle
    have hsq : (Z₁ n)^2 ≤ (Z₁ n)^3 := by
      have h2 : (Z₁ n)^2 * 1 ≤ (Z₁ n)^2 * (Z₁ n) := Nat.mul_le_mul_left _ hZ1pos
      have h3 : (Z₁ n)^2 * (Z₁ n) = (Z₁ n)^3 := by ring
      simpa [h3] using h2
    have hZle : Z₁ n ≤ Z₂ n := by
      have h2 : (Z₁ n)^2 ≤ n := le_trans hsq hcube
      exact Nat.le_sqrt'.mpr h2
    have hsplit : (S n (Z₁ n)) = (late n).card + (S n (Z₂ n)) := by
      have hunion : (I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)
          = (late n) ∪ (I n).filter (fun u => u.Coprime n ∧ Z₂ n < (u*(n-u)).minFac) := by
        ext u
        simp only [late, mem_union, mem_filter]
        constructor
        · rintro ⟨hI, hc, hlt⟩
          by_cases hle : (u*(n-u)).minFac ≤ Z₂ n
          · exact Or.inl ⟨hI, hc, hlt, hle⟩
          · exact Or.inr ⟨hI, hc, lt_of_not_ge hle⟩
        · rintro (⟨hI, hc, hlt, hle⟩ | ⟨hI, hc, hlt⟩)
          · exact ⟨hI, hc, hlt⟩
          · exact ⟨hI, hc, lt_of_le_of_lt hZle hlt⟩
      have hdisj : Disjoint (late n) ((I n).filter (fun u => u.Coprime n ∧ Z₂ n < (u*(n-u)).minFac)) := by
        rw [Finset.disjoint_left]
        intro u hu hv
        simp only [late, mem_filter] at hu hv
        exact absurd hu.2.2.2 (not_le.mpr hv.2.2)
      have hcard : ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)).card
          = (late n).card + ((I n).filter (fun u => u.Coprime n ∧ Z₂ n < (u*(n-u)).minFac)).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      change ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac)).card
          = (late n).card + ((I n).filter (fun u => u.Coprime n ∧ Z₂ n < (u*(n-u)).minFac)).card
      exact hcard
    have hcast : (S n (Z₁ n) : ℝ) = ((late n).card : ℝ) + (S n (Z₂ n) : ℝ) := by
      have h1 : ((S n (Z₁ n) : ℕ) : ℝ) = (((late n).card + (S n (Z₂ n)) : ℕ) : ℝ) := by
        rw [hsplit]
      push_cast at h1
      linarith
    have h1 : (S n (Z₁ n):ℝ) ≤ V n (Z₁ n) + V n (Z₂ n)/8 := by
      have h := hU n (le_trans (le_max_left _ _) hn) he
      change (S n (Z₁ n):ℝ) ≤ V n (Z₁ n) + V n (Z₂ n)/8 at h
      exact h
    have h2 : (5/8:ℝ)*V n (Z₂ n) ≤ (S n (Z₂ n):ℝ) := by
      have h := hL n (le_trans (le_max_right _ _) hn) he
      change (5/8:ℝ)*V n (Z₂ n) ≤ (S n (Z₂ n):ℝ) at h
      exact h
    linarith
