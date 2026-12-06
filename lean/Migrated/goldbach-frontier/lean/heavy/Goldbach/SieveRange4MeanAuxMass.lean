import Goldbach.SieveRange4MeanAuxSwap

/-! The mass of the physical weight split into the rough count, the eligible squarefree marks,
the root deductions and the square deductions; the normalized cofactor slices.

Compared with stage 3 the mark sum runs over the squarefree divisors `d` of `n` with
`d ^ 1001 ≤ n ^ 572`: the eligibility is always relative to the multiple `n`, whereas the cells
may be taken relative to `n` (`numSum n n`) or to `X` (`numSum X n`). -/

namespace Goldbach.SieveRange4Mean

open Finset Filter
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

/-- The eligible squarefree numerator sum of `n`, with cells taken relative to `m`. The
eligibility `d ^ 1001 ≤ n ^ 572` always refers to `n`. -/
def numSum (m n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
    (sr4Num (d.primeFactorsList.map (sr4Cell m)) : ℝ)

lemma weight_eq {X n : ℕ} (hX : 8 ≤ X) (hn : n ∈ srI X) :
    sr4W X n = Real.log (x X) * srPhi (sr2Z X sr4Theta) n *
      (1 + numSum n n / 10000 - 1024 * (rootCount X n : ℝ) - 1024 * (squareCount n : ℝ)) := by
  have hn1 : 1 < n := by
    have := (mem_Ioc.mp hn).1
    omega
  rw [sr4W, if_pos hn]
  by_cases hrough : srPhi (sr2Z X sr4Theta) n = 1
  · rw [coeff_sum_eq hn1 (fun q hq => rough_prime_ge hrough hq)]
    rfl
  · rw [phi_eq_zero_of_ne hrough]
    ring

/-- The normalized slice of a divisor. -/
def slice (X d : ℕ) : ℝ := Real.log (x X) * rc X d / (x X / 4)

lemma slice_nonneg (X d : ℕ) : 0 ≤ slice X d := by
  unfold slice
  have := rc_nonneg X d
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ x X := Nat.cast_nonneg X
  positivity

lemma sum_I_phi (X : ℕ) : ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n = rc X 1 := by
  have h := sum_multiples_phi X 1 one_pos
  have hphi : srPhi (sr2Z X sr4Theta) 1 = 1 := phi_eq_one_iff.mpr ⟨one_pos, by simp⟩
  rw [hphi, one_mul] at h
  rw [← h]
  congr 1
  ext n
  simp

/-- The mass, normalized by `x/4`, as four interval sums. -/
lemma mass_div_eq {X : ℕ} (hX : 8 ≤ X) :
    sr4Mass sr4W X / (x X / 4) =
      slice X 1 +
      (1 / 10000) * (Real.log (x X) / (x X / 4)) *
        ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * numSum n n -
      1024 * ((Real.log (x X) / (x X / 4)) *
        ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (rootCount X n : ℝ)) -
      1024 * ((Real.log (x X) / (x X / 4)) *
        ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (squareCount n : ℝ)) := by
  have hx : x X / 4 ≠ 0 := by unfold x; positivity
  have hsum : ∑ n ∈ srI X, Real.log (x X) * srPhi (sr2Z X sr4Theta) n *
      (1 + numSum n n / 10000 - 1024 * (rootCount X n : ℝ) - 1024 * (squareCount n : ℝ)) =
      Real.log (x X) * ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n +
      Real.log (x X) / 10000 * ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * numSum n n -
      1024 * Real.log (x X) * ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (rootCount X n : ℝ) -
      1024 * Real.log (x X) * ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (squareCount n : ℝ) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [sr4Mass, sum_congr rfl fun n hn => weight_eq hX hn, hsum, slice, ← sum_I_phi]
  field_simp

/-- Continuity of the rough density on `[2/5, 1]`, which contains every leaf of every mark box
(the clipped boxes reach `s = 427/1001`). -/
lemma density_continuous (hdelay : sr3_delay) :
    ContinuousOn sr4F (Set.Icc (2 / 5) 1) := by
  unfold sr4F
  apply ContinuousOn.div_const
  apply hdelay.1.comp (by fun_prop : ContinuousOn (fun s : ℝ => s / sr4Theta) _)
  intro s hs
  have h1 := hs.1
  have h2 := hs.2
  have ht : sr4Theta = 1 / 7 := rfl
  rw [ht]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_le_iff₀ (by norm_num)]
    linarith

lemma cofactor_power {X q : ℕ} (hX : 1 < x X) (hq : 0 < q) :
    x X ^ (1 - primeExponent X q) = x X / (q : ℝ) := by
  have hx := zero_lt_one.trans hX
  rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_def_of_pos hx, primeExponent,
    mul_div_cancel₀ _ (Real.log_pos hX).ne', Real.exp_log (Nat.cast_pos.mpr hq)]

lemma primeExponent_nonneg {X d : ℕ} (hX : 1 < x X) (hd : 0 < d) : 0 ≤ primeExponent X d := by
  unfold primeExponent
  have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have : 0 < Real.log (x X) := Real.log_pos hX
  positivity

/-- The uniform slice estimate from the rough count, for every `d ≤ x ^ (3/5)` (the leaves
`s = 1 - log d / log x` then lie in `[2/5, 1]`). -/
lemma slice_estimate (hrough : sr4_rough_count) (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ x X ^ (3 / 5 : ℝ) →
        |d * slice X d - sr4F (1 - primeExponent X d)| ≤ C / L X := by
  obtain ⟨C, hC, X₀, hX₀, hcount⟩ := hrough H (1 / 4) (1 / 2) (2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sr4Theta]) (by norm_num)
  refine ⟨C, hC, X₀, by omega, fun X hX d hd hdx => ?_⟩
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hs : 1 - primeExponent X d ∈ Set.Icc (2 / 5 : ℝ) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  have h := hcount X hX _ hs
  simp only at h
  rw [cofactor_power hx hd] at h
  have heq : Real.log (x X) * sr2RoughCount X sr4Theta (x X / d) (1 / 4) (1 / 2) /
      ((1 / 2 - 1 / 4) * (x X / d)) = d * slice X d := by
    unfold slice rc
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  rwa [heq] at h

/-- The rough density is nonnegative on `[2/5, 1]`: it is a limit of normalized counts. -/
lemma density_nonneg (hrough : sr4_rough_count) (H : DirichletLZerosOnLine) :
    ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s := by
  intro s hs
  obtain ⟨C, -, X₀, hX₀, hcount⟩ := hrough H (1 / 4) (1 / 2) (2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sr4Theta]) (by norm_num)
  have hlow : ∀ X : ℕ, X₀ ≤ X → -(C / L X) ≤ sr4F s := by
    intro X hX
    have h := hcount X hX s hs
    simp only at h
    have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
    have hy : 0 < x X ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
    have hnn : 0 ≤ Real.log (x X) * sr2RoughCount X sr4Theta (x X ^ s) (1 / 4) (1 / 2) /
        ((1 / 2 - 1 / 4) * x X ^ s) := by
      have : 0 ≤ sr2RoughCount X sr4Theta (x X ^ s) (1 / 4) (1 / 2) :=
        sum_nonneg fun _ _ => phi_nonneg _ _
      have := (Real.log_pos hx).le
      positivity
    have := (abs_le.mp h).2
    linarith
  have hscale : Tendsto (fun X : ℕ => 2 * x X) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) (Real.tendsto_log_atTop.comp hscale)
  have hL : Tendsto (fun X : ℕ => -(C / L X)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, neg_zero] using
      (hLtop.inv_tendsto_atTop.const_mul C).neg
  exact le_of_tendsto hL (eventually_atTop.mpr ⟨X₀, hlow⟩)

/-- An upper bound for a slice. -/
lemma slice_le {C : ℝ} {X d : ℕ} (hd : 0 < d) {F : ℝ}
    (hF : |sr4F (1 - primeExponent X d)| ≤ F)
    (h : |d * slice X d - sr4F (1 - primeExponent X d)| ≤ C / L X) :
    slice X d ≤ (F + C / L X) * (d : ℝ)⁻¹ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := (abs_le.mp h).2
  have h2 := (abs_le.mp hF).2
  rw [le_mul_inv_iff₀ hd']
  linarith

/-- The window sets of the moving cell boundaries. -/
def windowSet (X : ℕ) (u : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun (q : ℕ) => q.Prime ∧ (x X / 4) ^ u ≤ (q : ℝ) ∧ (q : ℝ) ≤ (x X) ^ u

lemma sum_inv_le_windows {X : ℕ} {S : Finset ℕ} {ι : Type*} (U : Finset ι) (u : ι → ℝ)
    (hS : ∀ q ∈ S, ∃ i ∈ U, q ∈ windowSet X (u i)) :
    (∑ q ∈ S, (q : ℝ)⁻¹) ≤ ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹ := by
  calc (∑ q ∈ S, (q : ℝ)⁻¹)
      ≤ ∑ q ∈ S, ∑ i ∈ U, if q ∈ windowSet X (u i) then (q : ℝ)⁻¹ else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, hqi⟩ := hS q hq
        have := single_le_sum (f := fun i => if q ∈ windowSet X (u i) then (q : ℝ)⁻¹ else 0)
          (fun j _ => by split_ifs <;> positivity) hi
        simpa [hqi] using this
    _ = ∑ i ∈ U, ∑ q ∈ S, if q ∈ windowSet X (u i) then (q : ℝ)⁻¹ else 0 := sum_comm
    _ ≤ ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹ := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.mp hq).2)
          (fun _ _ _ => by positivity)

lemma windows_tendsto {ι : Type*} (U : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ U, u i ∈ Set.Icc sr4Theta sr4Level) :
    Tendsto (fun X : ℕ => ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ i ∈ U, (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun i hi => sr4_prime_harmonic_of.2 (u i) (hu i hi)

end
end Goldbach.SieveRange4Mean
