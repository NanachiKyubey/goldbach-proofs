import Goldbach.WeightedRow

/-!
# Weighted rows for a finite family of integers with multiplicity

The Fejér row machinery of `WeightedRow.lean`, for a family `σ : ι → ℤ` indexed by a finite
set `S` instead of a set of integers. The squared transform is `‖∑_{i ∈ S} e(σ i θ)‖²`, the
difference count counts ordered pairs of indices, and its zero term is the number of pairs of
indices with equal values. For the `k`-fold sums of a set (`EnergyKMoment.lean`) the squared
transform is the `2k`-th power of the transform of the set, and the zero term is its `k`-fold
additive energy.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace EnergyK

variable {ι : Type*}

/-- The transform of the family `σ` on `S` at the grid point `k/P`. -/
noncomputable def gridFourierMap (S : Finset ι) (σ : ι → ℤ) (P k : ℕ) : ℂ :=
  ∑ i ∈ S, e ((σ i : ℝ) * k / P)

/-- Ordered pairs of indices whose values differ by `h`. -/
def diffCountMap (S : Finset ι) (σ : ι → ℤ) (h : ℤ) : ℕ :=
  ((S ×ˢ S).filter (fun q => σ q.1 - σ q.2 = h)).card

/-- The row obtained by expanding the grid convolution with the squared transform of the family. -/
noncomputable def weightedRowMap (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      fejerW (2 * M) j * (diffCountMap S σ (j * n') : ℝ) * (e ((j : ℝ) * n * α)).re

/-- Pairs of indices with different values and a short-block divisor of their difference. -/
def tripleSetMap (S : Finset ι) (σ : ι → ℤ) (N : ℕ) : Finset ((ι × ι) × ℕ) :=
  ((S ×ˢ S) ×ˢ Ico N (2 * N)).filter
    (fun t => σ t.1.1 ≠ σ t.1.2 ∧ (t.2 : ℤ) ∣ σ t.1.1 - σ t.1.2)

/-- The quotient of the difference by the divisor. -/
def quotMap (σ : ι → ℤ) (t : (ι × ι) × ℕ) : ℤ := (σ t.1.1 - σ t.1.2) / (t.2 : ℤ)

/-- The triples whose quotient phase is within `w` of its nearest integer. -/
noncomputable def fineTriplesMap (S : Finset ι) (σ : ι → ℤ) (N : ℕ) (α w : ℝ) :
    Finset ((ι × ι) × ℕ) :=
  (tripleSetMap S σ N).filter (fun t =>
    let θ := (((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
    |θ - round θ| ≤ w)

private lemma card_dyadic_block (N : ℕ) : (Ico N (2 * N)).card = N := by
  rw [Nat.card_Ico]
  omega

lemma e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

private lemma fejerW_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

private lemma fejerW_le_one (L : ℕ) (j : ℤ) : fejerW L j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

private noncomputable def fejerSeriesK (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

private lemma fejerSeriesK_re (L : ℕ) (θ : ℝ) : (fejerSeriesK L θ).re = fejerKernel L θ := by
  simp [fejerSeriesK, fejerKernel, Complex.re_sum, Complex.mul_re]

/-! ## The grid identity -/

private lemma grid_correlation_map (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (h : ℤ) (hsize : D + |h| < (P : ℤ)) :
    ∑ k ∈ range P, ((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * k / P)) =
      (P : ℂ) * (diffCountMap S σ h : ℂ) := by
  by_cases hP : 0 < P
  · have horth := Fourier.kernel_sum P hP S S (fun _ => 1) (fun _ => 1)
      (fun x k => e ((σ x : ℝ) * k / P))
      (fun y k => (starRingEnd ℂ) (e ((σ y : ℝ) * k / P)))
      (fun k => e (-((h : ℝ) * k / P))) (fun x y => σ x - σ y - h) (by
        intro x y k
        rw [Fourier.conj_e, ← Fourier.e_add, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
    calc
      _ = ∑ k ∈ range P, (∑ x ∈ S, e ((σ x : ℝ) * k / P)) *
          (∑ y ∈ S, (starRingEnd ℂ) (e ((σ y : ℝ) * k / P))) * e (-((h : ℝ) * k / P)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← map_sum, Complex.ofReal_pow, ← Complex.mul_conj', gridFourierMap]
      _ = ∑ x ∈ S, ∑ y ∈ S, if (P : ℤ) ∣ σ x - σ y - h then (P : ℂ) else 0 := by
        simpa only [one_mul] using horth
      _ = ∑ q ∈ S ×ˢ S, if σ q.1 - σ q.2 = h then (P : ℂ) else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have hx' := mem_Icc.mp (hS x hx)
        have hy' := mem_Icc.mp (hS y hy)
        have hwrap : (P : ℤ) ∣ σ x - σ y - h ↔ σ x - σ y = h := by
          constructor
          · intro hdvd
            have hz : σ x - σ y - h = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              have hh₁ := le_abs_self h
              have hh₂ := neg_le_abs h
              omega
            omega
          · intro hh
            rw [hh, sub_self]
            exact dvd_zero _
        simp only [hwrap]
      _ = _ := by
        rw [← sum_filter]
        simp [diffCountMap, nsmul_eq_mul, mul_comm]
  · have hzero : P = 0 := by omega
    simp [hzero]

/-- Parseval for the family: the grid mean square of its transform counts equal values. -/
theorem gridFourierMap_parseval (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hD : D < (P : ℤ)) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 = (P : ℝ) * (diffCountMap S σ 0 : ℝ) := by
  have h := grid_correlation_map S σ D P hS 0 (by simpa using hD)
  simp only [Int.cast_zero, zero_mul, zero_div, neg_zero, e_zero, mul_one] at h
  have h' : ((∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) =
      (((P : ℝ) * (diffCountMap S σ 0 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact h
  exact Complex.ofReal_injective h'

/-- At a fixed short-block index, the grid convolution selects the difference `j * n'`. -/
theorem weightedRowMap_identity (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (γ : ℝ) (n' : ℕ) (hn' : n' ∈ Ico N (2 * N)) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 *
        fejerKernel (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
      (P : ℝ) * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * (diffCountMap S σ (j * n') : ℝ) * (e ((j : ℝ) * γ)).re := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  have hprod (j : ℤ) (hj : j ∈ J) : |j * (n' : ℤ)| ≤ 4 * (M : ℤ) * (N : ℤ) := by
    have hj' := abs_le.mpr (mem_Icc.mp hj)
    have hn'pos : 0 < (n' : ℤ) := by
      have := (mem_Ico.mp hn').1
      omega
    have hn'le : (n' : ℤ) ≤ ((2 * N : ℕ) : ℤ) := by exact_mod_cast (mem_Ico.mp hn').2.le
    rw [abs_mul, abs_of_pos hn'pos]
    calc
      _ ≤ ((2 * M : ℕ) : ℤ) * ((2 * N : ℕ) : ℤ) :=
        mul_le_mul hj' hn'le hn'pos.le (by positivity)
      _ = _ := by push_cast; ring
  have hcomplex :
      ∑ k ∈ range P, ((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) *
          fejerSeriesK (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
        (P : ℂ) * ∑ j ∈ J, (fejerW (2 * M) j : ℂ) *
          (diffCountMap S σ (j * n') : ℂ) * e ((j : ℝ) * γ) := by
    calc
      _ = ∑ k ∈ range P, ∑ j ∈ J, ((fejerW (2 * M) j : ℂ) * e ((j : ℝ) * γ)) *
          (((‖gridFourierMap S σ P k‖ ^ 2 : ℝ) : ℂ) *
            e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P))) := by
        simp only [fejerSeriesK, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        have hphase : e ((j : ℝ) * (γ - (n' : ℝ) * ((k : ℝ) / P))) =
            e ((j : ℝ) * γ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P)) := by
          rw [← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [hphase]
        ring
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, grid_correlation_map S σ D P hS _ (by linarith only [hprod j hj, hP])]
        ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, zero_add, sub_zero,
    fejerSeriesK_re] using congrArg Complex.re hcomplex

/-- Summing the fixed-index identity gives the weighted row at every real phase. -/
theorem weightedRowMap_grid_identity (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (α : ℝ) :
    ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 *
        (∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
          fejerKernel (2 * M) ((n : ℝ) * α - (n' : ℝ) * ((k : ℝ) / P))) =
      (P : ℝ) * weightedRowMap S σ M N α := by
  simp only [weightedRowMap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' hn' => ?_
  simpa only [mul_assoc, mul_sum] using
    weightedRowMap_identity S σ D P M N hS hP hN ((n : ℝ) * α) n' hn'

/-- On the part of the grid where the transform of the family is at least `c₀`, the weighted row
controls the bilinear mean square. -/
theorem weighted_schur_map (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (P M N : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ))
    (hM : 2 ≤ M) (hN : 1 ≤ N) (E : Finset ℕ) (hE : E ⊆ range P)
    (c₀ W : ℝ) (hc₀ : 0 < c₀) (hW : 0 ≤ W)
    (hSpec : ∀ k ∈ E, c₀ ≤ ‖gridFourierMap S σ P k‖)
    (hRow : ∀ k ∈ E, weightedRowMap S σ M N ((k : ℝ) / P) ≤ W)
    (a b : ℕ → ℂ) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb) :
    ∑ k ∈ E, ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2 ≤
      4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * (P : ℝ) * W / c₀ ^ 2 := by
  let α (k : E) : ℝ := ((k : ℕ) : ℝ) / P
  let C : ℝ := c₀ ^ 2
  have hC : 0 < C := by positivity
  let K (y z : ℝ) : ℝ := ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    fejerKernel (2 * M) ((n : ℝ) * y - (n' : ℝ) * z)
  have hK (y z : ℝ) : 0 ≤ K y z :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _
  have hrows (r : E) : ∑ s : E, K (α r) (α s) ≤ (P : ℝ) * W / C := by
    rw [le_div_iff₀ hC]
    calc
      _ = ∑ k ∈ E, C * K (α r) ((k : ℝ) / P) := by
        rw [mul_comm, mul_sum]
        exact E.sum_coe_sort (fun k => C * K (α r) ((k : ℝ) / P))
      _ ≤ ∑ k ∈ E, ‖gridFourierMap S σ P k‖ ^ 2 * K (α r) ((k : ℝ) / P) := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hK _ _)
        exact pow_le_pow_left₀ hc₀.le (hSpec k hk) 2
      _ ≤ ∑ k ∈ range P, ‖gridFourierMap S σ P k‖ ^ 2 * K (α r) ((k : ℝ) / P) :=
        sum_le_sum_of_subset_of_nonneg hE (fun k _ _ => mul_nonneg (sq_nonneg _) (hK _ _))
      _ = (P : ℝ) * weightedRowMap S σ M N (α r) :=
        weightedRowMap_grid_identity S σ D P M N hS hP hN (α r)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRow r r.property) (Nat.cast_nonneg P)
  have hB : 0 ≤ (P : ℝ) * W / C := by positivity
  have hsieve := fejer_bilinear_sieve a b M N hM Ba Bb ha hb α _ hB hrows
  change (∑ r : E, (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2) r) ≤ _ at hsieve
  rw [E.sum_coe_sort (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2)] at hsieve
  simpa only [C, div_eq_mul_inv, mul_assoc] using hsieve

/-! ## Counting the near-integer quotient phases -/

private lemma dirBlock_zero (N : ℕ) : dirBlock N 0 = (N : ℂ) := by
  simp only [dirBlock, mul_zero, e_zero, sum_const, nsmul_eq_mul, mul_one, card_dyadic_block]

private def dividingPairsMap (S : Finset ι) (σ : ι → ℤ) (n : ℕ) : Finset (ι × ι) :=
  (S ×ˢ S).filter (fun q => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2)

private lemma sum_tripleSetMap {R : Type*} [AddCommMonoid R] (S : Finset ι) (σ : ι → ℤ)
    (N : ℕ) (f : (ι × ι) × ℕ → R) :
    ∑ t ∈ tripleSetMap S σ N, f t =
      ∑ n ∈ Ico N (2 * N), ∑ q ∈ dividingPairsMap S σ n, f (q, n) := by
  simp only [tripleSetMap, dividingPairsMap, sum_filter, sum_product_right]

private lemma quotient_fiber_map (S : Finset ι) (σ : ι → ℤ) (n : ℕ) (hn : 0 < n) (j : ℤ)
    (hj : j ≠ 0) :
    (dividingPairsMap S σ n).filter (fun q => (σ q.1 - σ q.2) / (n : ℤ) = j) =
      (S ×ˢ S).filter (fun q => σ q.1 - σ q.2 = j * n) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  ext q
  simp only [dividingPairsMap, mem_filter]
  constructor
  · rintro ⟨⟨hq, _, hdvd⟩, hquot⟩
    refine ⟨hq, ?_⟩
    rw [← hquot, Int.ediv_mul_cancel hdvd]
  · rintro ⟨hq, hdiff⟩
    have hne : σ q.1 ≠ σ q.2 := by
      intro he
      rw [he, sub_self] at hdiff
      exact (mul_ne_zero hj hnz) hdiff.symm
    refine ⟨⟨hq, hne, ⟨j, ?_⟩⟩, ?_⟩
    · rw [hdiff, mul_comm]
    · rw [hdiff, Int.mul_ediv_cancel _ hnz]

private lemma sum_nonzero_differences_le_map (S : Finset ι) (σ : ι → ℤ) (n : ℕ) (hn : 0 < n)
    (J : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ J.erase 0, (diffCountMap S σ (j * n) : ℝ) * f j ≤
      ∑ q ∈ dividingPairsMap S σ n, f ((σ q.1 - σ q.2) / (n : ℤ)) := by
  let quotient (q : ι × ι) := (σ q.1 - σ q.2) / (n : ℤ)
  calc
    _ = ∑ j ∈ J.erase 0,
        ∑ _ ∈ (dividingPairsMap S σ n).filter (fun q => quotient q = j), f j := by
      refine sum_congr rfl fun j hj => ?_
      change _ = ∑ _ ∈ (dividingPairsMap S σ n).filter
        (fun q => (σ q.1 - σ q.2) / (n : ℤ) = j), f j
      rw [quotient_fiber_map S σ n hn j (mem_erase.mp hj).1, sum_const, nsmul_eq_mul,
        diffCountMap]
    _ = ∑ q ∈ (dividingPairsMap S σ n).filter (fun q => quotient q ∈ J.erase 0),
        f (quotient q) :=
      sum_fiberwise_eq_sum_filter' (dividingPairsMap S σ n) (J.erase 0) quotient f
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hf (quotient q))

private lemma weightedRowMap_le_blockNorms (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (hN : 1 ≤ N)
    (α : ℝ) :
    weightedRowMap S σ M N α ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
      ∑ t ∈ tripleSetMap S σ N,
        ‖dirBlock N ((((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α)‖ := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  let U (j : ℤ) := dirBlock N ((j : ℝ) * α)
  have hrow : weightedRowMap S σ M N α =
      ∑ n ∈ Ico N (2 * N), ∑ j ∈ J,
        fejerW (2 * M) j * (diffCountMap S σ (j * n) : ℝ) * (U j).re := by
    unfold weightedRowMap
    rw [sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [U, dirBlock, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) * ((j : ℝ) * α) = (j : ℝ) * n * α by ring]
  have hJ0 : (0 : ℤ) ∈ J := by
    change (0 : ℤ) ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
    rw [mem_Icc]
    omega
  have hdiag (n : ℕ) : fejerW (2 * M) 0 * (diffCountMap S σ (0 * n) : ℝ) * (U 0).re =
      (N : ℝ) * (diffCountMap S σ 0 : ℝ) := by
    simp [U, fejerW, dirBlock_zero, mul_comm]
  rw [hrow, sum_tripleSetMap]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), ((N : ℝ) * (diffCountMap S σ 0 : ℝ) +
        ∑ q ∈ dividingPairsMap S σ n, ‖U ((σ q.1 - σ q.2) / (n : ℤ))‖) := by
      refine sum_le_sum fun n hn => ?_
      have hnpos : 0 < n := hN.trans (mem_Ico.mp hn).1
      rw [← add_sum_erase _ _ hJ0, hdiag]
      refine add_le_add le_rfl ((sum_le_sum fun j _ => ?_).trans
        (sum_nonzero_differences_le_map S σ n hnpos J (fun j => ‖U j‖)
          (fun _ => norm_nonneg _)))
      have hW : fejerW (2 * M) j * (U j).re ≤ ‖U j‖ :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (fejerW_nonneg _ _)).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (fejerW_le_one (2 * M) j) (norm_nonneg (U j)))
      calc
        _ = (diffCountMap S σ (j * n) : ℝ) * (fejerW (2 * M) j * (U j).re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_dyadic_block]

/-- The row is bounded by its diagonal and a single cutoff on the quotient phases. -/
theorem weightedRowMap_bound (S : Finset ι) (σ : ι → ℤ) (M N : ℕ) (hN : 1 ≤ N) (Λ : ℝ)
    (hΛ : 0 < Λ) (α : ℝ) :
    weightedRowMap S σ M N α ≤
      (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ) +
        (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
        ((tripleSetMap S σ N).card : ℝ) / (2 * Λ)) := by
  let θ (t : (ι × ι) × ℕ) := (((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
  let close (t : (ι × ι) × ℕ) : Prop := |θ t - round (θ t)| ≤ Λ / (N : ℝ)
  have hFine : (tripleSetMap S σ N).filter close = fineTriplesMap S σ N α (Λ / (N : ℝ)) := by
    ext t
    simp only [fineTriplesMap, mem_filter, close, θ]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcut : 0 < Λ / (N : ℝ) := div_pos hΛ hNr
  have hfar (t : (ι × ι) × ℕ) (ht : ¬ close t) :
      ‖dirBlock N (θ t)‖ ≤ (N : ℝ) / (2 * Λ) := by
    have hdist : Λ / (N : ℝ) < |θ t - round (θ t)| := lt_of_not_ge ht
    have hne : θ t - round (θ t) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hdist
      exact (not_lt_of_ge hcut.le) hdist
    calc
      _ ≤ 1 / (2 * |θ t - round (θ t)|) := dirBlock_norm_le_inv N (θ t) hne
      _ ≤ 1 / (2 * (Λ / (N : ℝ))) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hdist.le (by norm_num))
      _ = _ := by field_simp
  have hnorms : ∑ t ∈ tripleSetMap S σ N, ‖dirBlock N (θ t)‖ ≤
      (N : ℝ) * (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
        ((N : ℝ) / (2 * Λ)) * (tripleSetMap S σ N).card := by
    rw [← sum_filter_add_sum_filter_not (tripleSetMap S σ N) close]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ ∑ _ ∈ (tripleSetMap S σ N).filter close, (N : ℝ) :=
          sum_le_sum fun t _ => dirBlock_norm_le N (θ t)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm, hFine]
    · calc
        _ ≤ ∑ _ ∈ (tripleSetMap S σ N).filter (fun t => ¬ close t), (N : ℝ) / (2 * Λ) :=
          sum_le_sum fun t ht => hfar t (mem_filter.mp ht).2
        _ = ((N : ℝ) / (2 * Λ)) *
            ((tripleSetMap S σ N).filter (fun t => ¬ close t)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
        ∑ t ∈ tripleSetMap S σ N, ‖dirBlock N (θ t)‖ :=
      weightedRowMap_le_blockNorms S σ M N hN α
    _ ≤ (N : ℝ) * ((N : ℝ) * (diffCountMap S σ 0 : ℝ)) +
        ((N : ℝ) * (fineTriplesMap S σ N α (Λ / (N : ℝ))).card +
          ((N : ℝ) / (2 * Λ)) * (tripleSetMap S σ N).card) := add_le_add le_rfl hnorms
    _ = _ := by ring

/-- A uniform divisor bound for the nonzero differences bounds the number of triples. -/
theorem tripleSetMap_card_le (S : Finset ι) (σ : ι → ℤ) (D : ℤ) (N Dv : ℕ)
    (hS : ∀ i ∈ S, σ i ∈ Icc 0 D)
    (hDv : ∀ h : ℤ, 1 ≤ |h| → |h| ≤ D →
      ((Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ h)).card ≤ Dv) :
    (tripleSetMap S σ N).card ≤ Dv * S.card ^ 2 := by
  calc
    _ = ∑ q ∈ S ×ˢ S,
        ((Ico N (2 * N)).filter (fun n : ℕ => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2)).card := by
      simp only [tripleSetMap, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ S ×ˢ S, Dv := by
      refine sum_le_sum fun q hq => ?_
      by_cases he : σ q.1 = σ q.2
      · simp [he]
      · have hsub :
            (Ico N (2 * N)).filter (fun n : ℕ => σ q.1 ≠ σ q.2 ∧ (n : ℤ) ∣ σ q.1 - σ q.2) ⊆
              (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ σ q.1 - σ q.2) := by
          intro n hn
          obtain ⟨hn', _, hdvd⟩ := mem_filter.mp hn
          exact mem_filter.mpr ⟨hn', hdvd⟩
        have hx := mem_Icc.mp (hS q.1 (mem_product.mp hq).1)
        have hy := mem_Icc.mp (hS q.2 (mem_product.mp hq).2)
        refine (card_le_card hsub).trans (hDv (σ q.1 - σ q.2) ?_ ?_)
        · have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
          omega
        · rw [abs_le]
          omega
    _ = _ := by simp [sum_const, card_product, pow_two, mul_comm]

end EnergyK
end Goldbach
