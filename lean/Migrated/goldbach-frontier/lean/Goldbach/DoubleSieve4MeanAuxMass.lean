import Goldbach.DoubleSieve4MeanAuxSwap

/-! # Double sieve 4, module M2m: the mass of a physical weight on a subinterval

Parameterized copy of `DoubleSieveMeanAuxMass`. For `n ∈ (βx, γx]` inside the support of either
polarity, the weight splits into the rough count, the eligible squarefree marks (exact eligibility
`d ^ 641 ≤ n ^ 362`), and the root and square deductions (sign `sgn plus`). The normalized cofactor
slices are estimated from `ds4_rough_count` with `(b, c) = (β, γ)` and `s ∈ [2/5, 1]`. -/

namespace Goldbach.Ds4M2m

open Finset Filter
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

/-- The eligible squarefree numerator sum of `n`, with cells taken relative to `m`. The
eligibility `d ^ 641 ≤ n ^ 362` always refers to `n`. -/
def numSum (τ : DSTable) (m n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
    (ds4Num τ (d.primeFactorsList.map (ds4Cell m)) : ℝ)

lemma weight_eq {τ : DSTable} {plus : Bool} {X n : ℕ} (hX : 8 ≤ X) (hn : n ∈ dsIv plus X) :
    ds4W τ plus X n = Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
      (1 + numSum τ n n / 100000000 + sgn plus *
        (1024 * (DsM1.rootCount X n : ℝ) + 1024 * (squareCount n : ℝ))) := by
  have hn1 : 1 < n := DsM1.iv_pos hX hn
  rw [ds4W, if_pos hn]
  by_cases hrough : srPhi (sr2Z X ds4Theta) n = 1
  · rw [coeff_sum_eq hn1 (fun q hq => DsM1.rough_prime_ge hrough hq)]
    rfl
  · rw [phi_eq_zero_of_ne hrough]
    ring

/-- The normalized slice of a divisor. -/
def slice (I : Iv) (X d : ℕ) : ℝ := Real.log (x X) * rc I X d / I.len X

lemma slice_nonneg (I : Iv) (X d : ℕ) : 0 ≤ slice I X d := by
  unfold slice
  have := rc_nonneg I X d
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ I.len X := mul_nonneg I.sub_pos'.le (x_nonneg X)
  positivity

lemma sum_J_phi (I : Iv) (X : ℕ) : ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n = rc I X 1 := by
  have h := sum_multiples_phi I X 1 one_pos
  have hphi : srPhi (sr2Z X ds4Theta) 1 = 1 := phi_eq_one_iff.mpr ⟨one_pos, by simp⟩
  rw [hphi, one_mul] at h
  rw [← h]
  congr 1
  ext n
  simp

/-- The mass, normalized by `(γ - β) x`, as four interval sums. -/
lemma mass_div_eq {τ : DSTable} {plus : Bool} (I : Iv) {X : ℕ} (hX : 8 ≤ X)
    (hJ : I.J X ⊆ dsIv plus X) :
    dsMassIv (ds4W τ plus) X (I.A X) (I.B X) / I.len X =
      slice I X 1 +
      (1 / 100000000) * (Real.log (x X) / I.len X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * numSum τ n n +
      sgn plus * 1024 * ((Real.log (x X) / I.len X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (DsM1.rootCount X n : ℝ)) +
      sgn plus * 1024 * ((Real.log (x X) / I.len X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (squareCount n : ℝ)) := by
  have hlen : I.len X ≠ 0 := (I.len_pos (by omega)).ne'
  have hsum : ∑ n ∈ I.J X, ds4W τ plus X n =
      ∑ n ∈ I.J X, Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
        (1 + numSum τ n n / 100000000 + sgn plus *
          (1024 * (DsM1.rootCount X n : ℝ) + 1024 * (squareCount n : ℝ))) :=
    sum_congr rfl fun n hn => weight_eq hX (hJ hn)
  have hsum2 : ∑ n ∈ I.J X, Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
        (1 + numSum τ n n / 100000000 + sgn plus *
          (1024 * (DsM1.rootCount X n : ℝ) + 1024 * (squareCount n : ℝ))) =
      Real.log (x X) * ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n +
      Real.log (x X) / 100000000 * ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * numSum τ n n +
      sgn plus * 1024 * Real.log (x X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (DsM1.rootCount X n : ℝ) +
      sgn plus * 1024 * Real.log (x X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * (squareCount n : ℝ) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  show (∑ n ∈ I.J X, ds4W τ plus X n) / I.len X = _
  rw [hsum, hsum2, slice, ← sum_J_phi]
  field_simp

/-- Continuity of the rough density on `[2/5, 1]`, which contains every leaf of every mark box
(the boxes reach `s = 1 - 365/641 = 276/641`; on `[2/5, 1]`, `s / (83/641) ∈ [1, 8]`). -/
lemma density_continuous (hdelay : ds_delay) : ContinuousOn ds4F (Set.Icc (2 / 5) 1) := by
  unfold ds4F
  apply ContinuousOn.div_const
  apply hdelay.1.comp (by fun_prop : ContinuousOn (fun s : ℝ => s / ds4Theta) _)
  intro s hs
  have h1 := hs.1
  have h2 := hs.2
  have ht : ds4Theta = 83 / 641 := rfl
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
lemma slice_estimate (hrough : ds4_rough_count) (I : Iv) (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ x X ^ (3 / 5 : ℝ) →
        |d * slice I X d - ds4F (1 - primeExponent X d)| ≤ C / L X := by
  obtain ⟨C, hC, X₀, hX₀, hcount⟩ := hrough H I.β I.γ (2 / 5)
    I.beta_pos I.lt I.hi (by norm_num [ds4Theta]) (by norm_num)
  refine ⟨C, hC, X₀, by omega, fun X hX d hd hdx => ?_⟩
  have hx : 1 < x X := x_gt_one (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hs : 1 - primeExponent X d ∈ Set.Icc (2 / 5 : ℝ) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  have h := hcount X hX _ hs
  simp only at h
  rw [cofactor_power hx hd] at h
  have heq : Real.log (x X) * sr2RoughCount X ds4Theta (x X / d) I.β I.γ /
      ((I.γ - I.β) * (x X / d)) = d * slice I X d := by
    unfold slice rc Iv.len
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hg : I.γ - I.β ≠ 0 := I.sub_pos'.ne'
    field_simp
  rwa [heq] at h

/-- The rough density is nonnegative on `[2/5, 1]`: it is a limit of normalized counts. -/
lemma density_nonneg (hrough : ds4_rough_count) (H : DirichletLZerosOnLine) :
    ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s := by
  intro s hs
  obtain ⟨C, -, X₀, hX₀, hcount⟩ := hrough H (1 / 4) 1 (2 / 5)
    (by norm_num) (by norm_num) le_rfl (by norm_num [ds4Theta]) (by norm_num)
  have hlow : ∀ X : ℕ, X₀ ≤ X → -(C / L X) ≤ ds4F s := by
    intro X hX
    have h := hcount X hX s hs
    simp only at h
    have hx : 1 < x X := x_gt_one (by omega)
    have hy : 0 < x X ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
    have hnn : 0 ≤ Real.log (x X) * sr2RoughCount X ds4Theta (x X ^ s) (1 / 4) 1 /
        ((1 - 1 / 4) * x X ^ s) := by
      have : 0 ≤ sr2RoughCount X ds4Theta (x X ^ s) (1 / 4) 1 :=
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
lemma slice_le {I : Iv} {C : ℝ} {X d : ℕ} (hd : 0 < d) {F : ℝ}
    (hF : |ds4F (1 - primeExponent X d)| ≤ F)
    (h : |d * slice I X d - ds4F (1 - primeExponent X d)| ≤ C / L X) :
    slice I X d ≤ (F + C / L X) * (d : ℝ)⁻¹ := by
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
    (hu : ∀ i ∈ U, u i ∈ Set.Icc ds4Theta ds4Level) :
    Tendsto (fun X : ℕ => ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ i ∈ U, (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun i hi => ds4_prime_harmonic_of.2 (u i) (hu i hi)

end

end Goldbach.Ds4M2m
