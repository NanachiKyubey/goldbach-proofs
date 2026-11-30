import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace MatchedDyadicShells

private def shell (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun k => 2 * X < (2 ^ k) ^ 3 ∧ 16 * (2 ^ k) ^ 2 ≤ X)

private def middle (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) (2 * n / 3)

private def cell (n k : ℕ) : Finset ℕ :=
  (middle n).filter (fun a => a.Coprime n ∧ a.primeFactorsList.length = 2 ∧
    (n - a).primeFactorsList.length = 2 ∧ 2 ^ k < a.minFac ∧ a.minFac ≤ 2 ^ (k + 1) ∧
    2 ^ k < (n - a).minFac ∧ (n - a).minFac ≤ 2 ^ (k + 1))

private noncomputable def rough (n : ℕ) : Finset ℕ := by
  classical
  exact (middle n).filter (fun a => a.Coprime n ∧
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (a * (n - a)).minFac ∧
    a.primeFactorsList.length = 2 ∧ (n - a).primeFactorsList.length = 2 ∧
    a.minFac ≤ 2 * (n - a).minFac ∧ (n - a).minFac ≤ 2 * a.minFac)

-- An interval of indices between roughly one third and one half of the binary logarithm.
private theorem many (X n : ℕ) (hX : 2 ^ 100 ≤ X) (hn : X ≤ n) (hn' : n ≤ 2 * X) :
    (1 / 24 : ℝ) * Real.log (n : ℝ) ≤ ((shell X).card : ℝ) := by
  let L := Nat.log 2 X
  let I := Finset.Icc (L / 3 + 2) (L / 2 - 2)
  have hXp : 0 < X := (by decide : 0 < 2 ^ 100).trans_le hX
  have h100 : 100 ≤ L := Nat.le_log_of_pow_le (by decide) hX
  have hL : L < X := Nat.log_lt_self 2 hXp.ne'
  have hlo : 2 ^ L ≤ X := Nat.pow_log_le_self 2 hXp.ne'
  have hhi : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have h2X : 2 * X < 2 ^ (L + 2) := by
    rw [show L + 2 = (L + 1) + 1 by omega, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hhi (by decide)
  have hI : I ⊆ shell X := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hkmin : L / 3 + 2 ≤ k := hk'.1
    have hkmax : k ≤ L / 2 - 2 := hk'.2
    have hexp1 : L + 2 ≤ k * 3 := by omega
    have hexp2 : 4 + k * 2 ≤ L := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [← pow_mul]
      exact h2X.trans_le (Nat.pow_le_pow_right (by decide) hexp1)
    · rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
      exact (Nat.pow_le_pow_right (by decide) hexp2).trans hlo
  have hCount : L + 2 ≤ 24 * I.card := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hCountR : (L : ℝ) + 2 ≤ 24 * (I.card : ℝ) := by exact_mod_cast hCount
  have hLog : Real.log (n : ℝ) ≤ (L : ℝ) + 2 := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hXp.trans_le hn
    have hPow : (n : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by
      exact_mod_cast hn'.trans h2X.le
    have hLog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hh]
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (L + 2)) := Real.log_le_log hn0 hPow
      _ = ((L : ℝ) + 2) * Real.log 2 := by simp
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hLog2 (by positivity : 0 ≤ (L : ℝ) + 2)
  exact (by linarith only [hLog, hCountR] : (1 / 24 : ℝ) * Real.log (n : ℝ) ≤ I.card).trans
    (by exact_mod_cast Finset.card_le_card hI)

private theorem atLeastTwo {a : ℕ} (ha : a.primeFactorsList.length = 2) : 2 ≤ a := by
  by_contra! h
  have hz : a = 0 ∨ a = 1 := by omega
  rcases hz with rfl | rfl <;> simp [Nat.primeFactorsList_zero, Nat.primeFactorsList_one] at ha

private theorem cell_subset (X n k : ℕ) (hn : n ≤ 2 * X) (hk : k ∈ shell X) :
    cell n k ⊆ rough n := by
  classical
  intro a ha
  rcases Finset.mem_filter.mp hk with ⟨_, hCube, _⟩
  rcases Finset.mem_filter.mp ha with ⟨hmid, hcop, hA, hB, hAlow, hAhi, hBlow, hBhi⟩
  have hnCube : n < ((2 : ℕ) ^ k) ^ 3 := hn.trans_lt hCube
  have hR : (n : ℝ) ^ (1 / 3 : ℝ) < ((2 : ℕ) ^ k : ℕ) := by
    have hr : (n : ℝ) < (((2 : ℕ) ^ k : ℕ) : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnCube
    calc
      _ < ((((2 : ℕ) ^ k : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (Nat.cast_nonneg n) hr (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
  have hFloor : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (2 : ℕ) ^ k :=
    (Nat.floor_lt (by positivity)).2 hR
  have hProd : a * (n - a) ≠ 1 := by
    have ht := Nat.mul_le_mul (atLeastTwo hA) (atLeastTwo hB)
    omega
  have hp := Nat.minFac_prime hProd
  have hd := hp.dvd_mul.mp (Nat.minFac_dvd (a * (n - a)))
  have hMin : (2 : ℕ) ^ k < (a * (n - a)).minFac :=
    hd.elim (fun h => hAlow.trans_le (Nat.minFac_le_of_dvd hp.two_le h))
      (fun h => hBlow.trans_le (Nat.minFac_le_of_dvd hp.two_le h))
  rw [pow_succ'] at hAhi hBhi
  exact Finset.mem_filter.mpr ⟨hmid, hcop, hFloor.trans hMin, hA, hB, by omega, by omega⟩

private theorem disjoint (X n : ℕ) : ((shell X : Finset ℕ) : Set ℕ).PairwiseDisjoint (cell n) := by
  intro j _ k _ hjk
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rcases Finset.mem_filter.mp ha with ⟨_, _, _, _, hjlo, hjhi, _, _⟩
  rcases Finset.mem_filter.mp hb with ⟨_, _, _, _, hklo, hkhi, _, _⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · exact (not_lt_of_ge (hjhi.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)))) hklo
  · exact (not_lt_of_ge (hkhi.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)))) hjlo

private theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N,
      ∀ n ∈ (Finset.Icc X (2 * X)).filter Even,
        c * Real.log (n : ℝ) ≤ ((shell X).card : ℝ) ∧
          (∑ k ∈ shell X, (cell n k).card) ≤ (rough n).card := by
  refine ⟨1 / 24, by norm_num, 2 ^ 100, ?_⟩
  intro X hX n hn
  have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  refine ⟨many X n hX hI.1 hI.2, ?_⟩
  rw [← Finset.card_biUnion (disjoint X n)]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨k, hk, hcell⟩ := Finset.mem_biUnion.mp ha
  exact cell_subset X n k hI.2 hk hcell

end MatchedDyadicShells

theorem Conjectures.Cuts.Taskeef6de7d40beccba76f37b71 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : Finset ℕ := {x5 ∈ Finset.range x3 | (2 : ℕ) * x3 < ((2 : ℕ) ^ x5) ^ (3 : ℕ) ∧ (16 : ℕ) * ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x3};         ∀ x6 ∈ Finset.filter Even (Finset.Icc x3 ((2 : ℕ) * x3)), x1 * Real.log (↑x6 : ℝ) ≤ (↑x5.card : ℝ) ∧ ∑ x8 ∈ x5, {x9 ∈ Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ)) | x9.Coprime x6 ∧ x9.primeFactorsList.length = (2 : ℕ) ∧ (x6 - x9).primeFactorsList.length = (2 : ℕ) ∧ (2 : ℕ) ^ x8 < x9.minFac ∧ x9.minFac ≤ (2 : ℕ) ^ (x8 + (1 : ℕ)) ∧ (2 : ℕ) ^ x8 < (x6 - x9).minFac ∧ (x6 - x9).minFac ≤ (2 : ℕ) ^ (x8 + (1 : ℕ))}.card ≤ {x8 ∈ Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ)) | x8.Coprime x6 ∧ ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x8 * (x6 - x8)).minFac ∧ x8.primeFactorsList.length = (2 : ℕ) ∧ (x6 - x8).primeFactorsList.length = (2 : ℕ) ∧ x8.minFac ≤ (2 : ℕ) * (x6 - x8).minFac ∧ (x6 - x8).minFac ≤ (2 : ℕ) * x8.minFac}.card) := by
  exact MatchedDyadicShells.main
