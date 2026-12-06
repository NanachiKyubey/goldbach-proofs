import Goldbach.EnergyKDefs

/-!
# The `2k`-th moment of the target transform

The transform of the family of `k`-fold sums is the `k`-th power of the transform of `A`, the
zero term of its difference count is the energy `E_k(A)`, and on the grid of size `P X`
`∑_j |Â(j/P)|^(2k) = P · E_k(A)`. On the spectrum `|Â| ≥ η' m` this gives
`#Spec · m^(2k) ≤ P x^(2ξ) E_k(A)`, hence `#Spec / P ≤ x^(2ξ - a)` under `x^a E_k ≤ m^(2k)`.
-/

namespace Goldbach.EnergyK

open Finset
open scoped Classical

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma gridFourier_eq_sum (A : Finset ℕ) (P j : ℕ) :
    gridFourier (Aℤ A) P j = ∑ n ∈ A, e ((n : ℝ) * j / P) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * j / P) = _
  rw [Int.cast_natCast]

/-- The transform of the `k`-fold sums is the `k`-th power of the transform. -/
theorem gridFourierMap_tuples (A : Finset ℕ) (k P j : ℕ) :
    gridFourierMap (tuples A k) tupleSum P j = gridFourier (Aℤ A) P j ^ k := by
  rw [gridFourier_eq_sum, gridFourierMap, tuples]
  calc
    _ = ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i, e ((t i : ℝ) * j / P) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← e_sum]
      congr 1
      simp only [tupleSum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
    _ = ∏ _i : Fin k, ∑ n ∈ A, e ((n : ℝ) * j / P) :=
      Finset.sum_prod_piFinset A (fun _ n => e ((n : ℝ) * j / P))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The zero term of the tuple difference count is the energy. -/
theorem diffCountMap_tuples_zero (A : Finset ℕ) (k : ℕ) :
    diffCountMap (tuples A k) tupleSum 0 = energy k A := by
  unfold diffCountMap energy tuples
  congr 1
  refine filter_congr fun q _ => ?_
  rw [sub_eq_zero]
  unfold tupleSum
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]

lemma card_tuples (A : Finset ℕ) (k : ℕ) : (tuples A k).card = A.card ^ k :=
  Fintype.card_piFinset_const A k

/-- Sums of `k` elements of `[X, 2X]` lie in `[kX, 2kX]`. -/
lemma tupleSum_bounds {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    (k : ℤ) * X ≤ tupleSum t ∧ tupleSum t ≤ (k : ℤ) * (2 * X) := by
  have hmem : ∀ i, t i ∈ A := Fintype.mem_piFinset.mp ht
  constructor
  · calc
      (k : ℤ) * X = ∑ _i : Fin k, (X : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).1
  · calc
      tupleSum t ≤ ∑ _i : Fin k, ((2 * X : ℕ) : ℤ) :=
        sum_le_sum fun i _ => by exact_mod_cast (hA _ (hmem i)).2
      _ = _ := by simp

lemma tupleSum_mem {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {t : Fin k → ℕ} (ht : t ∈ tuples A k) :
    tupleSum t ∈ Icc (0 : ℤ) ((k * (2 * X) : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := tupleSum_bounds hA ht
  have h0 : (0 : ℤ) ≤ (k : ℤ) * X := by positivity
  refine mem_Icc.mpr ⟨h0.trans h1, ?_⟩
  push_cast
  exact h2

lemma support_of_failures {X : ℕ} {A : Finset ℕ} (hA : A ⊆ sumFailures X) :
    ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X :=
  fun _ hn => (Exc.mem_sumFailures.mp (hA hn)).1

lemma tuple_support_lt_P {X k : ℕ} (hkX : k ≤ X) : ((k * (2 * X) : ℕ) : ℤ) < (P X : ℤ) := by
  have h1 : k * (2 * X) ≤ X * (2 * X) := Nat.mul_le_mul_right _ hkX
  have h2 : X * (2 * X) ≤ 16 * X ^ 2 := by nlinarith
  have h3 : k * (2 * X) < P X := by
    change k * (2 * X) < 16 * X ^ 2 + 1
    exact lt_of_le_of_lt (h1.trans h2) (Nat.lt_succ_self _)
  exact_mod_cast h3

/-- Parseval for the `2k`-th moment on the grid. -/
theorem moment_parseval {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    (hkX : k ≤ X) :
    ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) = (P X : ℝ) * energy k A := by
  have h := gridFourierMap_parseval (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X)
    (fun t ht => tupleSum_mem hA ht) (tuple_support_lt_P hkX)
  rw [diffCountMap_tuples_zero] at h
  rw [← h, grid]
  refine sum_congr rfl fun j _ => ?_
  rw [gridFourierMap_tuples, norm_pow, ← pow_mul, mul_comm k 2]

/-- The spectrum count weighted by `m^(2k)`. -/
theorem specK_card_mul_le {X : ℕ} {A : Finset ℕ} (p : PSExponents) (k : ℕ) (hX : 1 ≤ X)
    (hkX : k ≤ X) (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X) :
    ((SpecK X A p k).card : ℝ) * m A ^ (2 * k) ≤
      (P X : ℝ) * x X ^ (2 * ξ p) * energy k A := by
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  have hpar := moment_parseval hA hkX
  have hη := eta_pow_lower hx p k
  have hη0 : 0 < η X (specExp p k) := Real.rpow_pos_of_pos hx0 _
  have hsum : ((SpecK X A p k).card : ℝ) * (η X (specExp p k) * m A) ^ (2 * k) ≤
      (P X : ℝ) * energy k A := by
    calc
      _ = ∑ _j ∈ SpecK X A p k, (η X (specExp p k) * m A) ^ (2 * k) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ SpecK X A p k, ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
        sum_le_sum fun j hj => pow_le_pow_left₀
          (mul_nonneg hη0.le (Nat.cast_nonneg _)) (mem_filter.mp hj).2 _
      _ ≤ ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := hpar
  have hlow : x X ^ (-(2 * ξ p)) * m A ^ (2 * k) ≤ (η X (specExp p k) * m A) ^ (2 * k) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hη (pow_nonneg (Nat.cast_nonneg _) _)
  have h3 : ((SpecK X A p k).card : ℝ) * (x X ^ (-(2 * ξ p)) * m A ^ (2 * k)) ≤
      (P X : ℝ) * energy k A :=
    (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)).trans hsum
  have hxx : x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p)) = 1 := by
    rw [← Real.rpow_add hx0]
    simp
  calc
    _ = (x X ^ (2 * ξ p) * x X ^ (-(2 * ξ p))) * (((SpecK X A p k).card : ℝ) * m A ^ (2 * k)) := by
      rw [hxx, one_mul]
    _ = x X ^ (2 * ξ p) * (((SpecK X A p k).card : ℝ) * (x X ^ (-(2 * ξ p)) * m A ^ (2 * k))) := by
      ring
    _ ≤ x X ^ (2 * ξ p) * ((P X : ℝ) * energy k A) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
    _ = _ := by ring

lemma m_pos_of_targets {X : ℕ} {A : Finset ℕ} {p : PSExponents} {k : ℕ}
    (hA : EnergyTargets X A p k) : 0 < m A := by
  unfold m
  exact_mod_cast card_pos.mpr hA.2.1

/-- Under `x^a E_k ≤ m^(2k)` the spectrum has relative size at most `x^(2ξ - a)`. -/
theorem specK_card_le {X : ℕ} {A : Finset ℕ} {p : PSExponents} {k : ℕ} (hX : 1 ≤ X)
    (hkX : k ≤ X) (hA : EnergyTargets X A p k) :
    ((SpecK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) := by
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hm := m_pos_of_targets hA
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hxa : 0 < x X ^ a p := Real.rpow_pos_of_pos hx0 _
  have h := specK_card_mul_le p k hX hkX (support_of_failures hA.1)
  have hE : (energy k A : ℝ) ≤ m A ^ (2 * k) / x X ^ a p := by
    rw [le_div_iff₀ hxa]
    linarith [hA.2.2]
  have h2 : ((SpecK X A p k).card : ℝ) * m A ^ (2 * k) ≤
      ((P X : ℝ) * (x X ^ (2 * ξ p) / x X ^ a p)) * m A ^ (2 * k) := by
    calc
      _ ≤ (P X : ℝ) * x X ^ (2 * ξ p) * energy k A := h
      _ ≤ (P X : ℝ) * x X ^ (2 * ξ p) * (m A ^ (2 * k) / x X ^ a p) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hmk
  rw [div_le_iff₀ hP, Real.rpow_sub hx0]
  linarith [h3]

end Goldbach.EnergyK
