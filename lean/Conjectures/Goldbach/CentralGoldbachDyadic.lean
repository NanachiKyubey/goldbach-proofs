import Mathlib
import Conjectures.Goldbach.BulkDensityQuantitative

/-!
# A dyadic quantitative central Goldbach theorem

The per-window theorem `Conjectures.Goldbach.BulkQuantitative.central_goldbach_quantitative`
bounds the number of even targets in `[13x/12, 5x/4]` without a representation by two
primes of the central third by `C x / (log x)^21`.  Covering the dyadic interval
`[X, 2X]` by ten such windows with `x_j = ⌊(12/13)(13/12)^j X⌋` and summing the bounds
gives the dyadic statement: all but `10 · 2^22 · C · X / (log X)^21` even numbers of
`[X, 2X]` are sums of two primes both lying in `[n/3, 2n/3]`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace BulkQuantitative

open Finset Classical

/-- The scale of the `j`-th covering window. -/
noncomputable def cscale (j : ℕ) : ℝ := (12 / 13 : ℝ) * (13 / 12 : ℝ) ^ j

/-- Dyadic quantitative central Goldbach: there are `C > 0` and `X₁` such that for every
`X ≥ X₁` all but `C X / (log X)^21` even `n ∈ [X, 2X)` are sums of two primes both lying
in `[n/3, 2n/3]`. -/
theorem central_goldbach_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (((Finset.Ico X (2 * X)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by
  obtain ⟨C₀, hC₀, X₀, hQ⟩ := central_goldbach_quantitative
  refine ⟨10 * 2 ^ 22 * C₀, by positivity, max (2 * X₀ + 13) 1000, ?_⟩
  intro X hX
  have hX0 : 2 * X₀ + 13 ≤ X := (Nat.le_max_left _ _).trans hX
  have hX1000 : 1000 ≤ X := (Nat.le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let x : ℕ → ℕ := fun j => ⌊cscale j * (X : ℝ)⌋₊
  have hcpos : ∀ j, 0 < cscale j := by
    intro j
    dsimp [cscale]
    exact mul_pos (by norm_num) (pow_pos (by norm_num) j)
  have hcmono : ∀ j, 12 / 13 ≤ cscale j := by
    intro j
    dsimp [cscale]
    have h1 : (1 : ℝ) ≤ (13 / 12 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hcle : ∀ j ≤ 9, cscale j ≤ 2 := by
    intro j hj
    interval_cases j <;> dsimp [cscale] <;> norm_num
  have hxle : ∀ j, (x j : ℝ) ≤ cscale j * (X : ℝ) :=
    fun j => Nat.floor_le (mul_nonneg (hcpos j).le (by positivity))
  have hxge : ∀ j, cscale j * (X : ℝ) - 1 ≤ (x j : ℝ) := by
    intro j
    have h1 := Nat.lt_floor_add_one (cscale j * (X : ℝ))
    have h2 : (⌊cscale j * (X : ℝ)⌋₊ : ℝ) = ((x j : ℕ) : ℝ) := rfl
    linarith
  have hcstep : ∀ j, cscale (j + 1) = (13 / 12 : ℝ) * cscale j := by
    intro j
    dsimp [cscale]
    rw [pow_succ]
    ring
  have hcov : ∀ n : ℕ, X ≤ n → n ≤ 2 * X → ∃ j : ℕ, j ≤ 9 ∧ 13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j := by
    intro n hn1 hn2
    have hx0 : 13 * x 0 ≤ 12 * n := by
      have h1 : (x 0 : ℝ) ≤ cscale 0 * (X : ℝ) := hxle 0
      have h2 : cscale 0 = 12 / 13 := by dsimp [cscale]; norm_num
      rw [h2] at h1
      have h3 : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h4 : ((13 * x 0 : ℕ) : ℝ) ≤ 12 * (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h4
    set S := (Finset.range 10).filter (fun j => 13 * x j ≤ 12 * n)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx0⟩⟩
    obtain ⟨b, hbS, hbsup⟩ := Finset.exists_mem_eq_sup S (f := id) hSne
    set j := S.sup id
    have hjmem : j ∈ S := by rw [hbsup]; exact hbS
    have hjmax : ∀ k ∈ S, k ≤ j := fun k hk => Finset.le_sup (f := id) hk
    have hj9 : j ≤ 9 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
      omega
    refine ⟨j, hj9, (Finset.mem_filter.mp hjmem).2, ?_⟩
    by_cases hok : 4 * n ≤ 5 * x j
    · exact hok
    · exfalso
      have h4n : 5 * x j + 1 ≤ 4 * n := by omega
      by_cases hj9' : j = 9
      · have hxj : x j = x 9 := by rw [hj9']
        rw [hxj] at h4n
        have hx9 : cscale 9 * (X : ℝ) - 1 ≤ (x 9 : ℝ) := hxge 9
        have hc9 : (8 : ℝ) / 5 + 1 / 100 ≤ cscale 9 := by dsimp [cscale]; norm_num
        have hA : (8 / 5 + 1 / 100 : ℝ) * (X : ℝ) ≤ cscale 9 * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hc9 (by positivity)
        have hB : (5 : ℝ) * (cscale 9 * (X : ℝ) - 1) ≤ 5 * (x 9 : ℝ) := by linarith
        have hD : (5 : ℝ) ≤ (1 / 100 : ℝ) * (X : ℝ) := by
          have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
          linarith
        have h5 : (8 : ℝ) * (X : ℝ) ≤ 5 * (x 9 : ℝ) := by linarith
        have h4 : (4 : ℝ) * (n : ℝ) ≤ 8 * (X : ℝ) := by
          have : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2
          linarith
        have h4n' : (5 : ℝ) * (x 9 : ℝ) + 1 ≤ 4 * (n : ℝ) := by exact_mod_cast h4n
        linarith
      · have hj1 : j + 1 ≤ 9 := by omega
        have hnotmem : ¬ (13 * x (j + 1) ≤ 12 * n) := by
          intro hm
          have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩
          have := hjmax (j + 1) hmem
          omega
        have hchain : 15 * x j + 4 ≤ 13 * x (j + 1) := by omega
        have hr1 : ((13 * x (j + 1) : ℕ) : ℝ) ≤ 13 * (cscale (j + 1) * (X : ℝ)) := by
          have := hxle (j + 1)
          push_cast
          linarith
        have hr2 : 15 * (cscale j * (X : ℝ) - 1) ≤ 15 * (x j : ℝ) := by
          have := hxge j
          linarith
        have hr3 : (15 * x j + 4 : ℕ) ≤ 13 * x (j + 1) := hchain
        have hr3' : (15 : ℝ) * (x j : ℝ) + 4 ≤ 13 * (x (j + 1) : ℝ) := by exact_mod_cast hr3
        have hstep := hcstep j
        have hr1'' : ((13 * x (j + 1) : ℕ) : ℝ) ≤
            13 * ((13 / 12 : ℝ) * (cscale j * (X : ℝ))) := by
          have hE : cscale (j + 1) * (X : ℝ) = (13 / 12 : ℝ) * (cscale j * (X : ℝ)) := by
            rw [hstep]
            ring
          linarith [hr1, hE]
        have hcj : 12 / 13 ≤ cscale j := hcmono j
        have hbig : (12 : ℝ) < cscale j * (X : ℝ) := by
          have hA : (12 / 13 : ℝ) * (X : ℝ) ≤ cscale j * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcj (by positivity)
          have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
          linarith
        have hcast : ((13 * x (j + 1) : ℕ) : ℝ) = 13 * ((x (j + 1) : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hcast] at hr1''
        linarith
  set B := (Finset.Ico X (2 * X)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)
  have hsub : B ⊆ (Finset.range 10).biUnion (fun j => (Finset.range (2 * x j + 1)).filter
      (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, hno⟩
    obtain ⟨j, hj9, h1, h2⟩ := hcov n (Finset.mem_Ico.mp hnI).1 (Finset.mem_Ico.mp hnI).2.le
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), heven, h1, h2, hno⟩
  have hterm : ∀ j : ℕ, j ≤ 9 →
      (((Finset.range (2 * x j + 1)).filter (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧
        4 * n ≤ 5 * x j ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C₀ * (x j : ℝ) / (Real.log (x j : ℝ)) ^ 21 := by
    intro j hj
    have hxX₀ : X₀ ≤ x j := by
      have h5 : (12 / 13 : ℝ) * (X : ℝ) ≤ cscale j * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hcmono j) (by positivity)
      have h4 : (2 * X₀ + 13 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX0
      have h7 : (X₀ : ℝ) ≤ (x j : ℝ) := by linarith [hxge j]
      exact_mod_cast h7
    exact hQ (x j) hxX₀
  have hsum : (B.card : ℝ) ≤ ∑ j ∈ Finset.range 10,
      (((Finset.range (2 * x j + 1)).filter (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧
        4 * n ≤ 5 * x j ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) := by
    have h1 : B.card ≤ ((Finset.range 10).biUnion (fun j => (Finset.range (2 * x j + 1)).filter
        (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card := Finset.card_le_card hsub
    have h2 : ((Finset.range 10).biUnion (fun j => (Finset.range (2 * x j + 1)).filter
        (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card ≤
        ∑ j ∈ Finset.range 10, ((Finset.range (2 * x j + 1)).filter
        (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card := Finset.card_biUnion_le
    exact_mod_cast h1.trans h2
  have hlogX : 2 * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.log 4 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ X))
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    linarith
  have hterm' : ∀ j : ℕ, j ≤ 9 →
      (((Finset.range (2 * x j + 1)).filter (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧
        4 * n ≤ 5 * x j ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21 := by
    intro j hj
    have h1 := hterm j hj
    have hx2 : (x j : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 := hxle j
      have h2 : cscale j * (X : ℝ) ≤ 2 * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hcle j hj) (by positivity)
      linarith
    have hxhalf : (X : ℝ) / 2 ≤ (x j : ℝ) := by
      have hA : (12 / 13 : ℝ) * (X : ℝ) ≤ cscale j * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hcmono j) (by positivity)
      have hB : (X : ℝ) / 2 ≤ (12 / 13 : ℝ) * (X : ℝ) - 1 := by
        have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
        linarith
      linarith [hxge j]
    have hlog : Real.log ((X : ℝ) / 2) ≤ Real.log (x j : ℝ) :=
      Real.log_le_log (by positivity) hxhalf
    have hloghalf : Real.log ((X : ℝ) / 2) = Real.log (X : ℝ) - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num)]
    have hlogge : Real.log (X : ℝ) / 2 ≤ Real.log ((X : ℝ) / 2) := by linarith
    have hpow : (Real.log (X : ℝ) / 2) ^ 21 ≤ (Real.log (x j : ℝ)) ^ 21 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 21
    have hlogpos : 0 < Real.log (x j : ℝ) := by
      have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
      have : (1 : ℝ) < (x j : ℝ) := by linarith
      exact Real.log_pos this
    have hdiv : C₀ * (x j : ℝ) / (Real.log (x j : ℝ)) ^ 21 ≤
        C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21 := by
      have hnum : C₀ * (x j : ℝ) ≤ C₀ * (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hden : (Real.log (X : ℝ) / 2) ^ 21 ≤ (Real.log (x j : ℝ)) ^ 21 := hpow
      have hden' : (Real.log (X : ℝ)) ^ 21 / 2 ^ 21 ≤ (Real.log (x j : ℝ)) ^ 21 := by
        have : (Real.log (X : ℝ) / 2) ^ 21 = (Real.log (X : ℝ)) ^ 21 / 2 ^ 21 := by ring
        linarith
      have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      rw [div_le_div_iff₀ (pow_pos hlogpos 21) (pow_pos hlogXpos 21)]
      have hL : 0 ≤ (Real.log (X : ℝ)) ^ 21 := by positivity
      have hstep1 : C₀ * (x j : ℝ) * (Real.log (X : ℝ)) ^ 21 ≤
          C₀ * (2 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 21 :=
        mul_le_mul_of_nonneg_right hnum hL
      have hstep2 : (Real.log (X : ℝ)) ^ 21 ≤ 2 ^ 21 * (Real.log (x j : ℝ)) ^ 21 := by
        have := hden'
        linarith
      have hstep3 : C₀ * (2 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 21 ≤
          C₀ * (2 * (X : ℝ)) * (2 ^ 21 * (Real.log (x j : ℝ)) ^ 21) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
      have heq : C₀ * (2 * (X : ℝ)) * (2 ^ 21 * (Real.log (x j : ℝ)) ^ 21) =
          C₀ * (2 * (X : ℝ)) * 2 ^ 21 * (Real.log (x j : ℝ)) ^ 21 := by ring
      linarith
    linarith
  have htotal : (∑ j ∈ Finset.range 10,
      (((Finset.range (2 * x j + 1)).filter (fun n => Even n ∧ 13 * x j ≤ 12 * n ∧
        4 * n ≤ 5 * x j ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ)) ≤
      10 * (C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21) := by
    calc (∑ j ∈ Finset.range 10, (((Finset.range (2 * x j + 1)).filter (fun n => Even n ∧
          13 * x j ≤ 12 * n ∧ 4 * n ≤ 5 * x j ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
            n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range 10, C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21 :=
          Finset.sum_le_sum fun j hj => hterm' j (by have := Finset.mem_range.mp hj; omega)
      _ = 10 * (C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21) := by
          rw [Finset.sum_const, Finset.card_range]
          simp
  have hfinal : (B.card : ℝ) ≤ 10 * 2 ^ 22 * C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by
    have h3 : (10 : ℝ) * (C₀ * (2 * (X : ℝ)) * 2 ^ 21 / (Real.log (X : ℝ)) ^ 21) =
        10 * 2 ^ 22 * C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by ring
    linarith [hsum, htotal, h3]
  exact hfinal

end BulkQuantitative
end Conjectures.Goldbach
