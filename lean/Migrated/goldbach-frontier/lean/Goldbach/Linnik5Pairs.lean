import Goldbach.Linnik5Defs
import Goldbach.LinnikPairs

/-!
# Module 5P · prime-pair correlations at `C_s = 4`

The weighted overlap and the pair energy of the five-power argument, from the premise
`PairBound selbergC₁` (`selbergC₁ = 8`, so `C_s = selbergCs = 4`). No `JTPairBound` is assumed.

The proofs are those of module E (`lk_jt_overlap_of`, `lk_weighted_overlap_of`,
`lk_pair_energy_of`) with an arbitrary pair constant `C` in place of `C₁`; the deliverables are
the specializations at `C = selbergC₁`. The proved K = 4 theorems `lk_centering_of`,
`lk_diagonal_of`, `lk_order_average_of`, `lk_pair_identity_of` and the helpers
`LinnikPairs.y_atTop`, `LinnikPairs.eventually_small_shifts`,
`LinnikPairs.eventually_power_log_le` are reused unchanged.
-/

namespace Goldbach

open Filter Finset Linnik Linnik5 LinnikPairs
open scoped Classical Topology

noncomputable section

namespace Linnik5Pairs

/-- The overlap count of `lk_jt_overlap` under `PairBound C` for an arbitrary constant `C`.
The overlap set and the set counted by `jtPairs` coincide. -/
lemma overlap_of_pairBound {C : ℝ} (H : PairBound C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
      (overlapPairs N h : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor h := by
  obtain ⟨N₀, hN₀⟩ := H ε hε
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro h hh hlt he
  have hcount : overlapPairs N h = jtPairs N h := by
    unfold overlapPairs jtPairs
    congr 1
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hp, hpN⟩, hp', hph'⟩
      exact ⟨⟨hp, by omega⟩, hp', hph', by omega⟩
    · rintro ⟨⟨hp, _⟩, hp', hph', hphN⟩
      exact ⟨⟨hp, by omega⟩, hp', hph'⟩
  rw [hcount]
  exact hN₀ N hN h hh hlt he

/-- The von Mangoldt weighted overlap under `PairBound C`, with `C / 2` in place of `Cs`. -/
lemma weighted_overlap_of_pairBound (harith : lk_arithmetic) {C : ℝ} (H : PairBound C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
      (subCount vM vM N h).re ≤ (C / 2 + ε) * N * series h + 4 * Real.sqrt N * Real.log N ^ 2 := by
  filter_upwards [overlap_of_pairBound H (show 0 < 2 * ε by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hjt hN
  intro h hh hlt he
  let S := Icc 1 (N - h)
  let good : ℕ → Prop := fun m => m.Prime ∧ (m + h).Prime
  let a : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m *
    ArithmeticFunction.vonMangoldt (m + h)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hn : ∀ m ∈ S, 0 < m ∧ m ≤ N ∧ 0 < m + h ∧ m + h ≤ N := by
    intro m hm
    have := mem_Icc.mp hm
    omega
  have hgood : (∑ m ∈ S.filter good, a m) ≤ (overlapPairs N h : ℝ) * Real.log N ^ 2 := by
    unfold overlapPairs
    change _ ≤ ((S.filter good).card : ℝ) * _
    calc
      _ ≤ ∑ _m ∈ S.filter good, Real.log N * Real.log N := by
        apply sum_le_sum
        intro m hm
        have ⟨hmS, _⟩ := mem_filter.mp hm
        have ⟨hm₁, hmN, hm₂, hmhN⟩ := hn m hmS
        apply mul_le_mul
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₁) (Nat.cast_le.mpr hmN))
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₂) (Nat.cast_le.mpr hmhN))
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact hlog.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  have hrest : (∑ m ∈ S.filter (fun m => ¬good m), a m) ≤
      4 * Real.sqrt N * Real.log N ^ 2 := by
    apply Exc.pair_sum_le (by omega : 1 ≤ N) _ (fun m => m + h)
    · exact fun m hm => ⟨(hn m (mem_filter.mp hm).1).1, (hn m (mem_filter.mp hm).1).2.1⟩
    · exact fun m hm => (hn m (mem_filter.mp hm).1).2.2
    · intro m _ k _ hmk
      exact Nat.add_right_cancel hmk
    · exact fun m hm => (mem_filter.mp hm).2
  have hprime : (overlapPairs N h : ℝ) * Real.log N ^ 2 ≤ (C / 2 + ε) * N * series h := by
    calc
      _ ≤ ((C + 2 * ε) * C₂ * (N : ℝ) / Real.log N ^ 2 * shiftFactor h) *
          Real.log N ^ 2 := mul_le_mul_of_nonneg_right (hjt h hh hlt he) (sq_nonneg _)
      _ = _ := by
        rw [series, if_pos ⟨hh, he⟩, harith.1 h hh he]
        field_simp [hlog.ne']
  unfold subCount
  rw [Exc.re_sum_vM_conj _ (fun m => m + h)]
  change (∑ m ∈ S, a m) ≤ _
  rw [← sum_filter_add_sum_filter_not S good a]
  exact add_le_add (hgood.trans hprime) hrest

/-- The prime-power error `4 √N log² N` is `o(N)` along `N = Y X` (copy of the private
K = 4 lemma of `LinnikPairs.lean`). -/
lemma eventually_prime_power_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X) * Real.log (Y X)^2 ≤ ε * Y X := by
  filter_upwards [eventually_power_log_le 8 2 hε, eventually_ge_atTop (1 : ℕ)]
    with X hB hX
  have hs : Real.sqrt (x X) ≤ x X ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (PowerSavingShell.one_le_x hX) (by norm_num)
  have hlog : Real.log (Y X) ≤ L X := by rw [y_cast, L]; linarith
  calc
    _ ≤ 4 * (2 * x X ^ (5 / 6 : ℝ)) * L X ^ 2 := by
      have hY := (PowerSavingGap.sqrt_Y_le X).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num))
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2) (sq_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (zero_le_one.trans (PowerSavingShell.one_le_x hX)) _)))
    _ = _ := by ring
    _ ≤ _ := hB

/-- The pair energy under GRH and `PairBound C` for any `C ≥ 2`: the proof of
`lk_pair_energy_of` with `C / 2` in place of `Cs`. -/
lemma pair_energy_of_pairBound (hcut : lk_cutoff) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (H : DirichletLZerosOnLine) {C : ℝ} (hC : 2 ≤ C)
    (Hpb : PairBound C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, pairEnergy X ≤
      ((1 - 1/3 : ℝ) * Real.log 2 + (C / 2 - 1) * 2 * C₂ * sigma + ε) * Y X := by
  let K := 2 * C₂ * sigma
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) sigma_nonneg
  let δ := min (1 / 2 : ℝ) (ε / (8 * (1 + K)))
  have hden : 0 < 8 * (1 + K) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδK : 2 * δ * K ≤ ε / 4 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 / 2 : ℝ) (ε / (8 * (1 + K))))
    change δ * (8 * (1 + K)) ≤ ε at h
    nlinarith only [h, hδ.le]
  let κ := C / 2 - 1 + 2 * δ
  have hκ : 0 ≤ κ := by
    change 0 ≤ C / 2 - 1 + 2 * δ
    linarith only [hδ, hC]
  filter_upwards [(hcut.1.comp y_atTop).eventually_ge_atTop 1,
    y_atTop.eventually_ge_atTop 1,
    (lk_diagonal_of hcut H).eventually_lt_const (show
      (1 - 1/3 : ℝ) * Real.log 2 < (1 - 1/3 : ℝ)*Real.log 2 + ε / 4 by linarith),
    lk_centering_of hcut harith H (ε / 4) (by positivity),
    y_atTop.eventually (weighted_overlap_of_pairBound harith Hpb hδ),
    eventually_small_shifts hcut hδ, eventually_prime_power_error (show 0 < ε / 4 by positivity)]
    with X hℓ hY hdiag hcent hweighted hshift hpower
  let l := ell (Y X)
  let S := Icc 1 l
  let R := fun h => (subCount (f X) (f X) (Y X) h).re
  let d := (1 - 1 / 3 : ℝ) * Real.log 2
  have hl : 0 < l := hℓ
  have hlR : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hYR : 0 < (Y X : ℝ) := Nat.cast_pos.mpr hY
  have hdiag' : R 0 ≤ (d + ε / 4) * ((Y X : ℝ) * l) :=
    (div_le_iff₀ (mul_pos hYR hlR)).mp hdiag.le
  let A := κ * (Y X : ℝ) * (2 * C₂)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hκ hYR.le) (mul_nonneg (by norm_num) C₂_nonneg)
  have hOff (ν : ℕ) (hν : ν ∈ S) (μ : ℕ) (hμ : μ ∈ S.erase ν) :
      R (Nat.dist (2^ν) (2^μ)) ≤ A * localMass (Nat.dist (2^ν) (2^μ)) +
        (ε / 2) * (Y X : ℝ) := by
    obtain ⟨hν₁, hν₂⟩ := mem_Icc.mp hν
    obtain ⟨hne, hμS⟩ := mem_erase.mp hμ
    obtain ⟨hμ₁, hμ₂⟩ := mem_Icc.mp hμS
    let h := Nat.dist (2^ν) (2^μ)
    have hh : 0 < h := dist_two_pow_pos hne.symm
    have hhl : h ≤ 2^l := dist_two_pow_le hν₂ hμ₂
    have he : Even h := dist_two_pow_even hν₁ hμ₁
    have hs : (h : ℝ) ≤ δ * Y X := hshift h hhl
    have hlt : h < Y X := Nat.cast_lt.mp (hs.trans_lt (mul_lt_of_lt_one_left hYR hδ₁))
    have hw := hweighted h hh hlt he
    have hc := (abs_le.mp (hcent h hh hhl he)).2
    have hsS := mul_le_mul_of_nonneg_right hs (series_nonneg h)
    have hb : R h ≤ κ * (Y X : ℝ) * series h + (ε / 2) * (Y X : ℝ) := by
      dsimp [R, κ]
      nlinarith only [hw, hc, hsS, hpower]
    unfold series at hb
    rw [if_pos ⟨hh, he⟩] at hb
    change R h ≤ A * localMass h + _
    simpa only [A, mul_assoc] using hb
  have hDiagSum : (∑ _ν ∈ S, R 0) ≤ (l : ℝ)^2 * (d + ε / 4) * Y X := calc
    _ = (l : ℝ) * R 0 := by simp [S, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (l : ℝ) * ((d + ε / 4) * ((Y X : ℝ) * l)) :=
      mul_le_mul_of_nonneg_left hdiag' hlR.le
    _ = _ := by ring
  have hOffSum : (∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2^ν) (2^μ))) ≤
      (l : ℝ)^2 * (κ * K + ε / 2) * (Y X : ℝ) := by
    let c := (ε / 2) * (Y X : ℝ)
    have hc : 0 ≤ c := mul_nonneg (by positivity) hYR.le
    have hC' : (∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c) ≤ (l : ℝ)^2 * c := calc
      _ ≤ ∑ ν ∈ S, ∑ _μ ∈ S, c :=
        sum_le_sum fun ν _ => sum_le_sum_of_subset_of_nonneg (erase_subset ν S) (fun _ _ _ => hc)
      _ = _ := by simp [S, Nat.card_Icc, nsmul_eq_mul]; ring
    calc
      _ ≤ ∑ ν ∈ S, ∑ μ ∈ S.erase ν, (A * localMass (Nat.dist (2^ν) (2^μ)) + c) :=
        sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hOff ν hν μ hμ
      _ = A * (∑ ν ∈ S, ∑ μ ∈ S.erase ν, localMass (Nat.dist (2^ν) (2^μ))) +
          ∑ ν ∈ S, ∑ _μ ∈ S.erase ν, c := by
        simp only [sum_add_distrib, mul_sum]
      _ ≤ A * ((l : ℝ)^2 * sigma) + (l : ℝ)^2 * c :=
        add_le_add (mul_le_mul_of_nonneg_left (lk_order_average_of hsum l hl) hA) hC'
      _ = _ := by unfold A K c; ring
  have hSplit : (l : ℝ)^2 * pairEnergy X =
      (∑ _ν ∈ S, R 0) + ∑ ν ∈ S, ∑ μ ∈ S.erase ν, R (Nat.dist (2^ν) (2^μ)) := by
    have hEq := lk_pair_identity_of X
    change (l : ℝ)^2 * pairEnergy X = ∑ ν ∈ S, ∑ μ ∈ S, R (Nat.dist (2^ν) (2^μ)) at hEq
    rw [hEq, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [add_comm, ← sum_erase_add _ _ hν]
    simp
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hlR)).mp
  rw [hSplit]
  calc
    _ ≤ (l : ℝ)^2 * (d + ε / 4) * Y X + (l : ℝ)^2 * (κ * K + ε / 2) * Y X :=
      add_le_add hDiagSum hOffSum
    _ = (l : ℝ)^2 * (((d + ε / 4) + (κ * K + ε / 2)) * (Y X : ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right _ hYR.le) (sq_nonneg _)
      have hconst : (1 - 1/3 : ℝ) * Real.log 2 + (C / 2 - 1) * 2 * C₂ * sigma =
          d + (C / 2 - 1) * K := by
        unfold d K; ring
      rw [hconst]
      dsimp [κ]
      nlinarith only [hδK]

end Linnik5Pairs

open Linnik5Pairs

/-- **5P, weighted overlap.** `PairBound 8` gives the von Mangoldt weighted overlap with the
constant `selbergCs + ε = 4 + ε`. -/
theorem lk5_weighted_overlap_of (harith : lk_arithmetic) : lk5_weighted_overlap :=
  fun H _ε hε => weighted_overlap_of_pairBound harith H hε

/-- **5P, pair energy.** Under GRH and `PairBound 8`,
`pairEnergy X ≤ (pairConstant5 + ε) · Y X` eventually, with
`pairConstant5 = (2/3) log 2 + (selbergCs - 1) · 2 C₂ σ`. -/
theorem lk5_pair_energy_of (hcut : lk_cutoff) (hsum : lk_order_sum) (harith : lk_arithmetic) :
    lk5_pair_energy := by
  intro H Hpb ε hε
  have hC : (2 : ℝ) ≤ selbergC₁ := by unfold selbergC₁; norm_num
  exact pair_energy_of_pairBound hcut hsum harith H hC Hpb hε

end
end Goldbach
