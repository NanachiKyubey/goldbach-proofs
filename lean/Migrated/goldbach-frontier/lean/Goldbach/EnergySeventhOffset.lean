import Goldbach.EnergySeventhDefs

/-!
# The all-residue `2k`-th moment at a common offset, and the spectrum size

`sr_offset_l2` (LS) for a finite family of integers with multiplicity:
`∑_{q ∼ Q} ∑_{b mod q} |∑_i e(σ_i (b/q + β))|² ≤ 2Q² #{σ_i = σ_j} + 2Q #S² D`, where `D` bounds the
number of divisors of the nonzero differences. For the `k`-fold sums of `A ⊆ [X, 2X]` the left
side is the `2k`-th moment of the transform of `A`, the equal pairs are `E_k(A)`, and the nonzero
differences lie in `[1, kX]`.

The spectrum `srSpec X A` (threshold `η m`) has relative size at most `1 / (η^(2k) M_k)` by the
moment Parseval identity.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace EnergySeventh

open EnergyK

noncomputable section

/-- The residues of one modulus: only the pairs congruent modulo `q` survive. -/
lemma offset_square_sum_map {ι : Type*} (S : Finset ι) (σ : ι → ℤ) (q : ℕ) (hq : 0 < q)
    (β : ℝ) :
    (∑ b ∈ range q, ‖∑ i ∈ S, e ((σ i : ℝ) * ((b : ℝ) / q + β))‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, if (q : ℤ) ∣ σ i - σ j then (q : ℝ) else 0 := by
  have hphase (i : ι) (b : ℕ) :
      e ((σ i : ℝ) * ((b : ℝ) / q + β)) = e ((σ i : ℝ) * β) * e ((σ i : ℝ) * b / q) := by
    rw [← Fourier.e_add]
    congr 1
    ring
  have hkernel := Fourier.kernel_sum q hq S S (fun i => e ((σ i : ℝ) * β))
    (fun j => e (-((σ j : ℝ) * β)))
    (fun i b => e ((σ i : ℝ) * b / q)) (fun j b => e (-((σ j : ℝ) * b / q)))
    (fun _ => 1) (fun i j => σ i - σ j) (by
      intro i j b
      rw [mul_one, ← Fourier.e_add]
      congr 1
      push_cast
      ring)
  have hsum :
      (∑ b ∈ range q, ((‖∑ i ∈ S, e ((σ i : ℝ) * ((b : ℝ) / q + β))‖ : ℝ) : ℂ) ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, e ((σ i : ℝ) * β) * e (-((σ j : ℝ) * β)) *
          (if (q : ℤ) ∣ σ i - σ j then (q : ℂ) else 0) := by
    rw [← hkernel]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_one, ← Complex.mul_conj']
    simp only [hphase, map_sum, map_mul, Fourier.conj_e]
  calc
    _ = (∑ b ∈ range q,
        ((‖∑ i ∈ S, e ((σ i : ℝ) * ((b : ℝ) / q + β))‖ : ℝ) : ℂ) ^ 2).re := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
    _ ≤ _ := by
      rw [hsum]
      simp only [Complex.re_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs
      · exact (Complex.re_le_norm _).trans_eq (by simp [Exc.norm_e])
      · simp

/-- The moduli of a dyadic block dividing one difference. -/
lemma offset_moduli_map {Q' R : ℕ} {h : ℤ} {Dk : ℝ} (hR : h.natAbs ≤ R)
    (hDk : ∀ n : ℕ, 1 ≤ n → n ≤ R → (n.divisors.card : ℝ) ≤ Dk) (hDk0 : 0 ≤ Dk) :
    (∑ q ∈ J_N Q', if (q : ℤ) ∣ h then (q : ℝ) else 0) ≤
      (if h = 0 then 2 * (Q' : ℝ) ^ 2 else 0) + 2 * Q' * Dk := by
  have hq {q : ℕ} (hq : q ∈ J_N Q') : (q : ℝ) ≤ 2 * Q' := by
    exact_mod_cast (mem_Ico.mp hq).2.le
  by_cases hz : h = 0
  · have hcard : (J_N Q').card = Q' := by unfold J_N; rw [Nat.card_Ico]; omega
    rw [if_pos hz, hz]
    simp only [dvd_zero, if_true]
    calc
      _ ≤ ∑ _q ∈ J_N Q', 2 * (Q' : ℝ) := sum_le_sum fun _ hq' => hq hq'
      _ = 2 * (Q' : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hpos : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hz
    have hsubset : (J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ h) ⊆ h.natAbs.divisors := by
      intro q hq'
      have hdvd := Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hq').2
      rw [Int.natAbs_natCast] at hdvd
      exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
    have hcard : (((J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ h)).card : ℝ) ≤ Dk :=
      (Nat.cast_le.mpr (card_le_card hsubset)).trans (hDk _ hpos hR)
    rw [if_neg hz, zero_add, ← sum_filter]
    calc
      _ ≤ ∑ _q ∈ (J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ h), 2 * (Q' : ℝ) :=
        sum_le_sum fun _ hq' => hq (mem_filter.mp hq').1
      _ = (((J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ h)).card : ℝ) * (2 * Q') := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ Dk * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

/-- (LS) for a family: all residues of all moduli of a dyadic block, at one common offset. -/
theorem offset_l2_map {ι : Type*} (S : Finset ι) (σ : ι → ℤ) (Q' R : ℕ) (Dk β : ℝ)
    (hQ : 1 ≤ Q') (hR : ∀ i ∈ S, ∀ j ∈ S, (σ i - σ j).natAbs ≤ R)
    (hDk : ∀ n : ℕ, 1 ≤ n → n ≤ R → (n.divisors.card : ℝ) ≤ Dk) (hDk0 : 0 ≤ Dk) :
    (∑ q ∈ J_N Q', ∑ b ∈ range q, ‖∑ i ∈ S, e ((σ i : ℝ) * ((b : ℝ) / q + β))‖ ^ 2) ≤
      2 * (Q' : ℝ) ^ 2 * (diffCountMap S σ 0 : ℝ) + 2 * Q' * (S.card : ℝ) ^ 2 * Dk := by
  have hdiag : (∑ i ∈ S, ∑ j ∈ S, if σ i - σ j = 0 then 2 * (Q' : ℝ) ^ 2 else 0) =
      (diffCountMap S σ 0 : ℝ) * (2 * (Q' : ℝ) ^ 2) := by
    rw [diffCountMap, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_product, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs <;> simp
  calc
    _ ≤ ∑ q ∈ J_N Q', ∑ i ∈ S, ∑ j ∈ S, if (q : ℤ) ∣ σ i - σ j then (q : ℝ) else 0 :=
      sum_le_sum fun q hq => offset_square_sum_map S σ q (hQ.trans (mem_Ico.mp hq).1) β
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ q ∈ J_N Q', if (q : ℤ) ∣ σ i - σ j then (q : ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((if σ i - σ j = 0 then 2 * (Q' : ℝ) ^ 2 else 0) + 2 * Q' * Dk) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => offset_moduli_map (hR i hi j hj) hDk hDk0
    _ = (∑ i ∈ S, ∑ j ∈ S, if σ i - σ j = 0 then 2 * (Q' : ℝ) ^ 2 else 0) +
        ∑ _i ∈ S, ∑ _j ∈ S, 2 * (Q' : ℝ) * Dk := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_add_distrib
    _ = _ := by
      rw [hdiag, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring

/-- Differences of `k`-fold sums of elements of `[X, 2X]` have absolute value at most `kX`. -/
lemma tupleSum_diff_natAbs {X k : ℕ} {A : Finset ℕ} (hA : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X)
    {s t : Fin k → ℕ} (hs : s ∈ tuples A k) (ht : t ∈ tuples A k) :
    (tupleSum s - tupleSum t).natAbs ≤ k * X := by
  have hs' := tupleSum_bounds hA hs
  have ht' := tupleSum_bounds hA ht
  have habs : |tupleSum s - tupleSum t| ≤ ((k * X : ℕ) : ℤ) := by
    rw [abs_le]
    push_cast
    constructor <;> nlinarith [hs'.1, hs'.2, ht'.1, ht'.2]
  have hc : ((tupleSum s - tupleSum t).natAbs : ℤ) ≤ ((k * X : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact habs
  exact_mod_cast hc

/-- (LS) for the `2k`-th moment of the transform of `A`. -/
theorem offset_l2_k {X Q' k : ℕ} {A : Finset ℕ} {Dk : ℝ} (β : ℝ) (hQ : 1 ≤ Q')
    (hA : A ⊆ Icc X (Y X))
    (hDk : ∀ n : ℕ, 1 ≤ n → n ≤ k * X → (n.divisors.card : ℝ) ≤ Dk) (hDk0 : 0 ≤ Dk) :
    (∑ q ∈ J_N Q', ∑ b ∈ range q, ‖srAhat A ((b : ℝ) / q + β)‖ ^ (2 * k)) ≤
      2 * (Q' : ℝ) ^ 2 * (energy k A : ℝ) + 2 * Q' * m A ^ (2 * k) * Dk := by
  have hsupp := support_of_subset hA
  have h := offset_l2_map (tuples A k) tupleSum Q' (k * X) Dk β hQ
    (fun s hs t ht => tupleSum_diff_natAbs hsupp hs ht) hDk hDk0
  have hcard : ((A.card ^ k : ℕ) : ℝ) ^ 2 = m A ^ (2 * k) := by
    unfold m
    push_cast
    rw [← pow_mul, mul_comm]
  rw [diffCountMap_tuples_zero, card_tuples, hcard] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun q _ => sum_congr rfl fun b _ => ?_
  exact norm_ahat_pow A k _

/-- The spectrum has relative size at most `1 / (η^(2k) M_k)`. -/
theorem spectrum_size7 {X k : ℕ} {A : Finset ℕ} (hX : 3 ≤ X) (hkX : k ≤ X) (hA : A.Nonempty)
    (hsub : A ⊆ Icc X (Y X)) :
    ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ (2 * k) * effSize k A) := by
  have hm := m_pos hA
  have hη := SieveRangeLevels.eta_pos (Nat.one_le_cast.mpr (show 1 ≤ X by omega))
  have hE := energy_cast_pos (k := k) hA
  have hs : ((srSpec X A).card : ℝ) * (srEta X * m A) ^ (2 * k) ≤
      (P X : ℝ) * energy k A := calc
    _ = ∑ _j ∈ srSpec X A, (srEta X * m A) ^ (2 * k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ srSpec X A, ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
      sum_le_sum fun _ hj =>
        pow_le_pow_left₀ (mul_nonneg hη.le hm.le) (mem_filter.mp hj).2 _
    _ ≤ ∑ j ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) j‖ ^ (2 * k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
    _ = _ := moment_parseval (support_of_subset hsub) hkX
  have heff : srEta X ^ (2 * k) * effSize k A =
      (srEta X * m A) ^ (2 * k) / (energy k A : ℝ) := by
    unfold effSize
    rw [mul_pow, mul_div_assoc]
  rw [div_le_div_iff₀ (SieveRangeLevels.P_pos X)
    (mul_pos (pow_pos hη _) (effSize_pos hA)), one_mul, heff, ← mul_div_assoc, div_le_iff₀ hE]
  exact hs

end
end EnergySeventh
end Goldbach
