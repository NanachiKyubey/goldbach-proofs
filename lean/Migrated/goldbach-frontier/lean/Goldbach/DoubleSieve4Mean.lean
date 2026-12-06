import Goldbach.DoubleSieve4MeanAuxMark

/-!
# Double sieve 4, module M2m: the means of the physical weights on subintervals

Parameterized copy of the DS module M2 (`DoubleSieveMean*`) for the exponent `83/641`: cells `/641`,
lowest cell `83`, level `362/641`, marks of one to four cells (generic tuple identity
`tupleBox_eq_dsum` of `DoubleSieve4MeanAuxDset` in place of the unrolled k ≤ 3 core), numerators over
`10^8` with `|τ| ≤ 5`. The deliverables, for the frozen weights `ds4W τ plus` of `DoubleSieve4Defs`:

* `ds4_prime_harmonic_of : ds4_prime_harmonic` (`DoubleSieve4MeanAuxHarmonic`): distinct-prime boxes in
  the cells `[b/641, (b+1)/641)` converge to the iterated box integrals (leaves continuous on
  `[2/5, 1]`), and every moving cell-boundary window `[(x/4)^u, x^u]`, `u ∈ [83/641, 362/641]`,
  carries vanishing reciprocal prime mass. No inputs.
* `ds4_marked_mean_of : ds4_rough_count → ds_delay → ds4_marked_mean`: for either polarity and every
  `β < γ` inside the support (`[1/4, 1/2]` for the minorant, `[1/2, 1]` for the majorant) the
  normalized mass `(Σ_{βx < n ≤ γx} W(n)) / ((γ-β) x)` converges to `ds4Limit τ`. The exact
  eligibility `d ^ 641 ≤ n ^ 362` is handled by the leaf sandwich of `DoubleSieve4MeanAuxLimit`
  (ramps of width `δ` at the level `s = 279/641`, the transition zone having box integral `O(δ)`);
  the rough cofactor counts are `ds4_rough_count` with `(b, c) = (β, γ)`.

`DirichletLZerosOnLine` enters only through the frozen premise of `ds4_marked_mean`. All helper
declarations are in the namespace `Goldbach.Ds4M2m`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace Ds4M2m

/-- A subinterval of the support of the chosen polarity lies in `dsIv plus X`. -/
lemma J_subset (I : Iv) (plus : Bool) (X : ℕ)
    (hβ : (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ I.β)
    (hγ : I.γ ≤ (if plus then (1 : ℝ) else 1 / 2)) : I.J X ⊆ dsIv plus X := by
  have hx0 := x_nonneg X
  have hxX : x X = (X : ℝ) := rfl
  cases plus
  · have hβ' : (1 / 4 : ℝ) ≤ I.β := by simpa using hβ
    have hγ' : I.γ ≤ 1 / 2 := by simpa using hγ
    have hA : X / 4 ≤ I.A X := by
      apply Nat.le_floor
      calc ((X / 4 : ℕ) : ℝ) ≤ (X : ℝ) / 4 := Nat.cast_div_le
        _ ≤ I.β * x X := by rw [hxX]; nlinarith
    have hB : I.B X ≤ X / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h1 : (I.B X : ℝ) ≤ I.γ * x X :=
        Nat.floor_le (mul_nonneg I.gamma_pos.le hx0)
      have : ((I.B X * 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        rw [hxX] at h1
        nlinarith
      exact_mod_cast this
    exact Ioc_subset_Ioc hA hB
  · have hβ' : (1 / 2 : ℝ) ≤ I.β := by simpa using hβ
    have hA : X / 2 ≤ I.A X := by
      apply Nat.le_floor
      calc ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
        _ ≤ I.β * x X := by rw [hxX]; nlinarith
    exact Ioc_subset_Ioc hA (I.B_le X)

end Ds4M2m

open Ds4M2m

/-- The normalized physical mass of either weight on a subinterval converges to the marked mean
`ds4Limit τ`. -/
theorem ds4_marked_mean_of (hrough : ds4_rough_count) (hdelay : ds_delay) : ds4_marked_mean := by
  intro H τ hτ plus β γ hβ hβγ hγ
  have hβ' : (1 / 4 : ℝ) ≤ β := by
    cases plus
    · simpa using hβ
    · have : (1 / 2 : ℝ) ≤ β := by simpa using hβ
      linarith
  have hγ' : γ ≤ 1 := by
    cases plus
    · have : γ ≤ 1 / 2 := by simpa using hγ
      linarith
    · simpa using hγ
  let I : Iv := ⟨β, γ, hβ', hβγ, hγ'⟩
  obtain ⟨C, F, X₀, hb⟩ := sliceBounds_exist hrough hdelay I H
  have hF0 := density_nonneg hrough H
  have hlim := (((slice_one_tendsto hb).add
    (markN_tendsto τ hτ hb hdelay hF0)).add
    ((roots_tendsto hb).const_mul (sgn plus * 1024))).add
    ((squares_tendsto I).const_mul (sgn plus * 1024))
  simp only [mul_zero, add_zero] at hlim
  have hL : ds4F 1 + (ds4MarkBoxes.map fun b =>
      (ds4Num τ b : ℝ) / (100000000 * (dsSym b : ℝ)) * ds4IntBox ds4Clip b 1).sum = ds4Limit τ := rfl
  rw [hL] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with X hX
  have hJ := J_subset I plus X hβ hγ
  have h := mass_div_eq (τ := τ) (plus := plus) I hX hJ
  refine Eq.trans ?_ h.symm
  rfl

end

example : ds4_prime_harmonic := ds4_prime_harmonic_of
example : ds4_rough_count → ds_delay → ds4_marked_mean := ds4_marked_mean_of

end Goldbach
