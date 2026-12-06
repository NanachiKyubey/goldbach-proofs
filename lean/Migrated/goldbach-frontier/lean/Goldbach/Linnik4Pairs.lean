import Goldbach.Linnik4PairsAuxBound
import Goldbach.Linnik4PairsAuxFourier

/-!
# Module 4P · weighted pair energies split by the parity of the exponents

`lk4_pair_energy_of`: under GRH and `PairBound3 8`, for `κ² ≤ 1`,
`sameEnergy κ X ≤ (sameConstant κ + ε) N` and `mixEnergy κ X ≤ (mixConstant κ + ε) N`
eventually. `lk4_sigma_odd_of` (six explicit terms) is in `Linnik4PairsAuxOrder`.

Proof (plan §2.6): the parity-split pair identities (`Linnik4PairsAuxFourier`), the class
decomposition `Re R_{f_W}(h) = Σ_t W(t) W(t+h) R3(h, t)` with weights `2(1+κ²)` (`3 ∣ h`, same
parity) or `1 - κ²` (mixed parity), the per-class centring at the cutoff `Q₂`
(`Linnik4PairsAuxBound`), the class diagonal, the two order averages and `σ = 2τ + σ_odd`.
-/

namespace Goldbach

open Filter Finset Linnik Linnik5 Linnik4 LinnikPairs Linnik4Pairs
open scoped Classical Topology

noncomputable section

namespace Linnik4Pairs

/-- The coefficient inequality for the same-parity energy. -/
lemma same_coeff {K η A C τ lg ε : ℝ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hηε : η ≤ ε / 20) (hA0 : 0 ≤ A) (hA : A ≤ lg + η) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 7 / 10)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    K * (1 - beta4 + η) * A + 2 * K * (3 + η) * (2 * C * τ) + 2 * K * η ≤
      K * ((1 - beta4) * lg + 3 * (2 * C) * (2 * τ)) + ε := by
  have hβ : (0 : ℝ) ≤ 1 - beta4 := by norm_num [beta4]
  have hβ1 : 1 - beta4 ≤ (1 : ℝ) := by norm_num [beta4]
  have h1 : K * (1 - beta4 + η) * A ≤ K * (1 - beta4 + η) * (lg + η) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : K * η * (1 - beta4 + lg + η) ≤ 2 * η * 3 := by
    have : 1 - beta4 + lg + η ≤ 3 := by linarith
    have hKη : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
    calc K * η * (1 - beta4 + lg + η) ≤ (2 * η) * 3 :=
          mul_le_mul hKη this (by linarith) (by positivity)
      _ = _ := by ring
  have h3 : K * η * C * τ ≤ 2 * η := by
    have hCτ : C * τ ≤ 1 := by nlinarith
    have hKη : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
    calc K * η * C * τ = (K * η) * (C * τ) := by ring
      _ ≤ (2 * η) * 1 := mul_le_mul hKη hCτ (by positivity) (by positivity)
      _ = _ := by ring
  have hKη2 : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
  have e1 : K * (1 - beta4 + η) * (lg + η) = K * ((1 - beta4) * lg) +
      K * η * (1 - beta4 + lg + η) := by ring
  have e2 : 2 * K * (3 + η) * (2 * C * τ) = K * (3 * (2 * C) * (2 * τ)) + 4 * (K * η * C * τ) := by
    ring
  nlinarith

/-- The coefficient inequality for the mixed-parity energy. -/
lemma mix_coeff {K η C s ε : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hη : 0 ≤ η) (hηε : η ≤ ε / 20)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 2) :
    K * ((3 + η) * (2 * C * s) + η) ≤ K * (3 * (2 * C * s)) + ε := by
  have hCs : 2 * C * s ≤ 4 := by nlinarith
  have h1 : K * (η * (2 * C * s + 1)) ≤ 1 * (η * 5) := by
    apply mul_le_mul hK1 _ (by positivity) zero_le_one
    nlinarith
  nlinarith

end Linnik4Pairs

open Linnik4Pairs

/-- `27/50 ≤ σ_odd` (six terms `d = 1, 7, 23, 31, 47, 127`). -/
theorem lk4_sigma_odd_of (hsum : lk_order_sum) : lk4_sigma_odd := sigma_odd_bound hsum

theorem lk4_pair_energy_of (hcut : lk_cutoff) (twin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) : lk4_pair_energy := by
  intro H PB κ hκ ε hε
  set η : ℝ := min (1 / 2) (ε / 20) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η ≤ ε / 20 := min_le_right _ _
  have hratio := (hcut.2.1.comp y_atTop).eventually
    (gt_mem_nhds (show Real.log 2 < Real.log 2 + η by linarith))
  filter_upwards [offdiag_bound H PB hcut twin harith hη, diag_bound H hη (by linarith),
    (hcut.1.comp y_atTop).eventually_ge_atTop 1, hratio] with X hoff hdiag hℓ hrat
  simp only [Function.comp_apply] at hℓ hrat
  set l := ell (Y X) with hl
  set N : ℝ := (Y X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hlR : (0 : ℝ) < l := by exact_mod_cast hℓ
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hκ0 : 0 ≤ 1 - κ ^ 2 := by linarith
  have hK1 : 1 ≤ 1 + κ ^ 2 := by nlinarith [sq_nonneg κ]
  have hC₂0 : 0 ≤ C₂ := C₂_nonneg
  have hC₂1 : C₂ ≤ 1 := by linarith [twin.2.2.1]
  -- per-shift bounds
  let Rc : ℕ → ℝ := fun h => (subCount (fW κ X) (fW κ X) (Y X) h).re
  have hRoff : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l, ν ≠ μ →
      Rc (Nat.dist (2^ν) (2^μ)) ≤
        (if Nat.dist (2^ν) (2^μ) % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2) *
          ((3 + η) * N * (2 * C₂ * localMass3 (Nat.dist (2^ν) (2^μ))) + η * N) := by
    intro ν hν μ hμ hne
    have hpos := dist_two_pow_pos hne
    have hle := dist_two_pow_le (mem_Icc.mp hν).2 (mem_Icc.mp hμ).2
    have hev := dist_two_pow_even (mem_Icc.mp hν).1 (mem_Icc.mp hμ).1
    exact subCount_le hκ X _ _ fun t ht3 ht hth => hoff _ t hpos hle hev ht3 ht hth
  have hR0 : Rc 0 ≤ 2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N)) := by
    have := subCount_le hκ X 0 (N / 2 * ((1 - beta4 + η) * Real.log N))
      fun t ht3 ht _ => hdiag t ht3 ht
    simpa using this
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have hA0 : 0 ≤ Real.log N / l := div_nonneg hlogN0 hlR.le
  -- order sums
  have htau0 : 0 ≤ ∑' d, tauTerm d := tsum_nonneg tauTerm_nonneg
  have hodd0 : 0 ≤ sigmaOdd := by rw [sigmaOdd_eq]; exact tsum_nonneg oddTerm_nonneg
  have hsplit := sigma_split hsum.1
  have hσ := hsum.2
  constructor
  · -- same parity
    have hId := same_identity κ X
    simp only at hId
    rw [← hl] at hId
    have hsplitS : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) =
        ∑ ν ∈ Icc 1 l, (Rc 0 + ∑ μ ∈ (Icc 1 l).erase ν,
          if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) := by
      refine sum_congr rfl fun ν hν => ?_
      rw [← sum_erase_add _ _ hν, add_comm, if_pos rfl, Nat.dist_self]
    have hoffS : ∀ ν ∈ Icc 1 l, (∑ μ ∈ (Icc 1 l).erase ν,
        if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) ≤
        ∑ μ ∈ (Icc 1 l).erase ν, 2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N) := by
      intro ν hν
      refine sum_le_sum fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      by_cases hp : ν % 2 = μ % 2
      · rw [if_pos hp, if_pos hp]
        have h := hRoff ν hν μ (mem_of_mem_erase hμ) (Ne.symm hne)
        rwa [if_pos ((dist_mod3 ν μ).mpr hp)] at h
      · rw [if_neg hp, if_neg hp]
        have : 0 ≤ η * N := by positivity
        nlinarith
    have hord := same_order_average hsum l
    have hcount : (∑ ν ∈ Icc 1 l, ∑ _μ ∈ (Icc 1 l).erase ν, (1 : ℝ)) ≤ (l : ℝ) ^ 2 := by
      calc _ ≤ ∑ ν ∈ Icc 1 l, ∑ _μ ∈ Icc 1 l, (1 : ℝ) :=
            sum_le_sum fun ν _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              (fun _ _ _ => zero_le_one)
        _ = _ := by simp [Nat.card_Icc]; ring
    have hsumOff : (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N)) =
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
          if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) +
          η * N * (∑ ν ∈ Icc 1 l, ∑ _μ ∈ (Icc 1 l).erase ν, (1 : ℝ))) := by
      simp only [mul_add, mul_sum, sum_add_distrib, mul_one]
    have hdiagS : (∑ _ν ∈ Icc 1 l, Rc 0) = l * Rc 0 := by simp [Nat.card_Icc]
    have hbound : (l : ℝ) ^ 2 * sameEnergy κ X ≤
        l * (2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N))) +
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * ∑' d, tauTerm d)) +
          η * N * (l : ℝ) ^ 2) := by
      rw [hId, hsplitS, sum_add_distrib, hdiagS]
      refine add_le_add (mul_le_mul_of_nonneg_left hR0 hlR.le) ?_
      refine (sum_le_sum hoffS).trans ?_
      rw [hsumOff]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hord (by positivity)
      · exact mul_le_mul_of_nonneg_left hcount (by positivity)
    -- divide by `l²`
    have hE : sameEnergy κ X ≤ N * ((1 + κ ^ 2) * (1 - beta4 + η) * (Real.log N / l) +
        2 * (1 + κ ^ 2) * (3 + η) * (2 * C₂ * ∑' d, tauTerm d) + 2 * (1 + κ ^ 2) * η) := by
      have hrhs : l * (2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N))) +
          2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * ∑' d, tauTerm d)) +
            η * N * (l : ℝ) ^ 2) = (l : ℝ) ^ 2 * (N * ((1 + κ ^ 2) * (1 - beta4 + η) *
          (Real.log N / l) + 2 * (1 + κ ^ 2) * (3 + η) * (2 * C₂ * ∑' d, tauTerm d) +
            2 * (1 + κ ^ 2) * η)) := by
        field_simp
        ring
      rw [hrhs] at hbound
      exact le_of_mul_le_mul_left hbound hl2
    have hcoef := same_coeff (K := 1 + κ ^ 2) (A := Real.log N / l) (C := C₂)
      (τ := ∑' d, tauTerm d) (lg := Real.log 2) (ε := ε) hK1 (by nlinarith) hη.le hη1 hηε hA0
      hrat.le (Real.log_nonneg (by norm_num)) (by linarith [twin.2.2.2]) hC₂0 hC₂1 htau0
      (by linarith)
    have hconst : sameConstant κ = (1 + κ ^ 2) * ((1 - beta4) * Real.log 2 +
        3 * (2 * C₂) * (2 * ∑' d, tauTerm d)) := by
      unfold sameConstant
      rw [show selbergCs - 1 = (3 : ℝ) by norm_num [selbergCs, selbergC₁],
        show sigma - sigmaOdd = 2 * ∑' d, tauTerm d by linarith]
      ring
    rw [hconst]
    calc sameEnergy κ X ≤ _ := hE
      _ ≤ N * ((1 + κ ^ 2) * ((1 - beta4) * Real.log 2 + 3 * (2 * C₂) *
          (2 * ∑' d, tauTerm d)) + ε) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        exact hcoef
      _ = _ := by ring
  · -- mixed parity
    have hId := mix_identity κ X
    simp only at hId
    rw [← hl] at hId
    have hterm : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) ≤
        (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 ≠ μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N) := by
      intro ν hν μ hμ
      by_cases hp : ν % 2 ≠ μ % 2
      · rw [if_pos hp, if_pos hp]
        have hne : ν ≠ μ := fun h => hp (h ▸ rfl)
        have h := hRoff ν hν μ hμ hne
        rwa [if_neg (fun h3 => hp ((dist_mod3 ν μ).mp h3))] at h
      · rw [if_neg hp, if_neg hp]
        have : 0 ≤ η * N := by positivity
        nlinarith
    have hord := mix_order_average hsum l
    have hcount : (∑ _ν ∈ Icc 1 l, ∑ _μ ∈ Icc 1 l, (1 : ℝ)) = (l : ℝ) ^ 2 := by
      simp [Nat.card_Icc]; ring
    have hbound : (l : ℝ) ^ 2 * mixEnergy κ X ≤
        (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * sigmaOdd)) +
          η * N * (l : ℝ) ^ 2) := by
      rw [hId]
      refine (sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hterm ν hν μ hμ).trans ?_
      rw [← hcount]
      simp only [mul_add, mul_sum, sum_add_distrib, mul_one]
      apply add_le_add _ le_rfl
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hκ0
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hcount]
      exact hord
    have hE : mixEnergy κ X ≤ N * ((1 - κ ^ 2) * ((3 + η) * (2 * C₂ * sigmaOdd) + η)) := by
      have hrhs : (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * sigmaOdd)) +
          η * N * (l : ℝ) ^ 2) =
          (l : ℝ) ^ 2 * (N * ((1 - κ ^ 2) * ((3 + η) * (2 * C₂ * sigmaOdd) + η))) := by ring
      rw [hrhs] at hbound
      exact le_of_mul_le_mul_left hbound hl2
    have hcoef := mix_coeff (K := 1 - κ ^ 2) (η := η) (C := C₂) (s := sigmaOdd) (ε := ε) hκ0
      (by nlinarith [sq_nonneg κ]) hη.le hηε hC₂0 hC₂1 hodd0 (by linarith)
    have hconst : mixConstant κ = (1 - κ ^ 2) * (3 * (2 * C₂ * sigmaOdd)) := by
      unfold mixConstant
      rw [show selbergCs - 1 = (3 : ℝ) by norm_num [selbergCs, selbergC₁]]
      ring
    rw [hconst]
    calc mixEnergy κ X ≤ _ := hE
      _ ≤ N * ((1 - κ ^ 2) * (3 * (2 * C₂ * sigmaOdd)) + ε) :=
        mul_le_mul_of_nonneg_left hcoef hN0
      _ = _ := by ring

end
end Goldbach
