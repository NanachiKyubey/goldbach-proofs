import Goldbach.DoubleSieve6PiecesSingleStopped
import Goldbach.DoubleSieve6PiecesBare
import Batteries.Tactic.OpenPrivate

/-! The marked prime and fixed cofactor stay on the long side. A single
moving-side interval covers the two stopped orientations after swapping. -/

namespace Goldbach.DS6.Pieces

open Finset
open DS5Pieces (StoppedInterval unstopped firstCrossing)
open scoped Classical

noncomputable section

open private phi_eq_cmp least_le from Goldbach.SieveRangePiecesAuxModes

abbrev PairStopIndex := (Σ _ : ℕ, ℕ) × (ℕ × ℕ × ℕ)

private def pairedLongFactors (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  k.primeFactors.sigma (fun q => (k / q).divisors)

def pairStopTuples (g : Grid) (X k : ℕ) : Finset PairStopIndex :=
  if k ∈ Icc 1 (Y X) then pairedLongFactors k ×ˢ rectangleKeys g else ∅

private theorem longFactors_card {k : ℕ} (hk : 0 < k) :
    (pairedLongFactors k).card ≤ k.divisors.card ^ 2 := by
  have hp : k.primeFactors ⊆ k.divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hq, hk.ne'⟩
  rw [pairedLongFactors, card_sigma]
  calc
    _ ≤ ∑ q ∈ k.primeFactors, k.divisors.card := sum_le_sum fun q hq =>
      card_le_card (Nat.divisors_subset_of_dvd hk.ne'
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))
    _ = k.primeFactors.card * k.divisors.card := by simp
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (card_le_card hp)

private theorem longFactors_valid {k q u : ℕ} (hk : 0 < k) (hq : q ∈ k.primeFactors)
    (hu : u ∈ (k / q).divisors) : 0 < u ∧ u ≤ k ∧ (k / q / u) ∣ k := by
  have hd := Nat.dvd_of_mem_divisors hu
  have hq' := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  exact ⟨Nat.pos_of_dvd_of_pos (hd.trans hq') hk, Nat.le_of_dvd hk (hd.trans hq'),
    (Nat.div_dvd_of_dvd hd).trans hq'⟩

private def pairCut (g : Grid) (I : ℝ × ℝ) (Y k : ℕ) (i : PairStopIndex) : ℕ × ℕ :=
  let q := i.1.1
  let u := i.1.2
  let v := k / q / u
  if h : 0 < u ∧ u ≤ k then
    let he := stopped_pair_interval g I i.2.1 i.2.2.1 i.2.2.2 (Y := Y) h.1 h.2 q v
    (he.choose, he.choose_spec.choose)
  else (0, 0)

private theorem pairCut_hi (g : Grid) (I : ℝ × ℝ) (Y k : ℕ) (i : PairStopIndex) :
    (pairCut g I Y k i).2 ≤ Y := by
  dsimp only [pairCut]
  split_ifs with h
  · exact (stopped_pair_interval g I i.2.1 i.2.2.1 i.2.2.2
      (Y := Y) h.1 h.2 i.1.1 (k / i.1.1 / i.1.2)).choose_spec.choose_spec.2.1
  · exact Nat.zero_le _

private theorem pairCut_spec (g : Grid) (I : ℝ × ℝ) {Y k s : ℕ} (i : PairStopIndex)
    (hu : 0 < i.1.2) (huk : i.1.2 ≤ k) (hs : s ∈ Icc 1 Y) :
    ((pairCut g I Y k i).1 < s ∧ s ≤ (pairCut g I Y k i).2) ↔
      (outputTest I (s * k : ℕ) ∧ primeTest g i.2.1 (s * k : ℕ) i.1.1 ∧
        sideTest g i.2.2.1 (s * k : ℕ) (s * i.1.2) ∧
        sideTest g i.2.2.2 (s * k : ℕ) (k / i.1.1 / i.1.2)) := by
  dsimp only [pairCut]
  rw [dif_pos ⟨hu, huk⟩]
  exact ((stopped_pair_interval g I i.2.1 i.2.2.1 i.2.2.2
    (Y := Y) hu huk i.1.1 (k / i.1.1 / i.1.2)).choose_spec.choose_spec.2.2 s hs).symm

def pairStopData (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k : ℕ) (i : PairStopIndex) : StoppedInterval :=
  let cut := pairCut g (I X) (Y X) k i
  let z := cutoff p X
  let q := i.1.1
  let v := k / q / i.1.2
  ⟨cut.1, cut.2, min (srLeast X i.1.2) (Y X + 1),
    ((((Real.log (x X) / D.scale) * rectangleCoeff D i.2 * srPhi z q *
      (srPhi z v + unstopped z (x X ^ p.r) v)) : ℝ) : ℂ)⟩

theorem pairStopData_budget (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) :
    ∀ ε : ℝ, 0 < ε → sr2Eventually fun X => ∀ k : ℕ,
      ∑ i ∈ pairStopTuples g X k, ‖(pairStopData g D p I X k i).weight‖ ≤ x X ^ ε := by
  intro ε hε
  let B := 4 * coefficientBudget D * ((rectangleKeys g).card + 1 : ℝ)
  have hC := coefficientBudget_pos D
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨X₀, hX₀, hBnd⟩ := DS5Pieces.divisor_log_subpower hB hε 3
  refine ⟨X₀, hX₀, fun X hX k => ?_⟩
  have hX3 := hX₀.trans hX
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX3).le
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hL := (SieveRangePieces.one_le_L hX3).trans' zero_le_one
  have hcost := (div_le_self hl hscale).trans (SieveRangePieces.log_x_le_L hX3)
  by_cases hk : k ∈ Icc 1 (Y X)
  · rw [pairStopTuples, if_pos hk]
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hcard₁ : (1 : ℝ) ≤ k.divisors.card := by
      exact_mod_cast (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hk0.ne'⟩⟩)
    have hcard : ((pairedLongFactors k).card : ℝ) ≤ (k.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast longFactors_card hk0
    have hw (i : PairStopIndex) (hi : i ∈ pairedLongFactors k ×ˢ rectangleKeys g) :
        ‖(pairStopData g D p I X k i).weight‖ ≤
          4 * coefficientBudget D * L X * (k.divisors.card : ℝ) := by
      obtain ⟨hq, hu⟩ := mem_sigma.mp (mem_product.mp hi).1
      have hvd := (longFactors_valid hk0 hq hu).2.2
      have hsum := (abs_add_le (srPhi (cutoff p X) (k / i.1.1 / i.1.2))
          (unstopped (cutoff p X) (x X ^ p.r) (k / i.1.1 / i.1.2))).trans
        (add_le_add (phi_abs_le _ _) (prefix_abs_le_of_dvd hk0 hvd _ _))
      have hsum' : |srPhi (cutoff p X) (k / i.1.1 / i.1.2) +
          unstopped (cutoff p X) (x X ^ p.r) (k / i.1.1 / i.1.2)| ≤
          2 * (k.divisors.card : ℝ) := by linarith
      simp only [pairStopData, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
      calc
        _ ≤ L X * (2 * coefficientBudget D) * 1 * (2 * (k.divisors.card : ℝ)) := by
          gcongr
          · exact rectangleCoeff_abs_le D _
          · exact phi_abs_le _ _
        _ = _ := by ring
    calc
      _ ≤ ((pairedLongFactors k ×ˢ rectangleKeys g).card : ℝ) *
          (4 * coefficientBudget D * L X * (k.divisors.card : ℝ)) := by
        simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hw
      _ ≤ B * L X * (k.divisors.card : ℝ) ^ 3 := by
        rw [card_product, Nat.cast_mul]
        calc
          _ ≤ ((k.divisors.card : ℝ) ^ 2 * (rectangleKeys g).card) *
              (4 * coefficientBudget D * L X * (k.divisors.card : ℝ)) := by gcongr
          _ = (4 * coefficientBudget D * (rectangleKeys g).card) * L X *
              (k.divisors.card : ℝ) ^ 3 := by ring
          _ ≤ _ := by dsimp only [B]; gcongr; linarith
      _ ≤ _ := hBnd X hX k hk
  · simpa only [pairStopTuples, if_neg hk, sum_empty] using
      Real.rpow_nonneg (show 0 ≤ x X from Nat.cast_nonneg X) ε

private def pairStopCoeff (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (X k s : ℕ) : ℝ :=
  let n := s * k
  if outputTest (I X) n ∧ firstCrossing (cutoff p X) (x X ^ p.r) s then
    (Real.log (x X) / D.scale) * srMu s * pairStoppedLong g D p X n k s
  else 0

private theorem pairedStopped_divisors (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    pairedStopped g D p I X n = ∑ k ∈ n.divisors, pairStopCoeff g D p I X k (n / k) := by
  rw [← Nat.sum_divisorsAntidiagonal (fun k s => pairStopCoeff g D p I X k s),
    Nat.sum_divisorsAntidiagonal', pairedStopped]
  by_cases hOut : outputTest (I X) n
  · rw [if_pos hOut, sum_filter, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)
    by_cases hcross : firstCrossing (cutoff p X) (x X ^ p.r) s
    · simp only [cutoff] at hcross
      simp only [hcross, if_true, pairStopCoeff, cutoff, hprod, hOut, and_self, mul_assoc]
    · simp only [cutoff] at hcross
      simp [hcross, pairStopCoeff, cutoff, hprod]
  · rw [if_neg hOut]
    symm
    exact sum_eq_zero fun s hs => by
      simp [pairStopCoeff, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs), hOut]

private theorem pairStopData_support (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) {X : ℕ} (hX : 3 ≤ X) :
    ∀ k s i, i ∈ pairStopTuples g X k → (pairStopData g D p I X k i).lo < s →
      s ≤ (pairStopData g D p I X k i).hi →
      k ∈ Icc 1 (Y X) ∧ x X / 8 < ((k * s : ℕ) : ℝ) ∧ k * s ≤ Y X := by
  intro k s i hi hlo hhi
  have hk : k ∈ Icc 1 (Y X) := by by_contra h; simp [pairStopTuples, h] at hi
  rw [pairStopTuples, if_pos hk] at hi
  obtain ⟨hq, hu⟩ := mem_sigma.mp (mem_product.mp hi).1
  obtain ⟨hu0, huk, _⟩ := longFactors_valid (mem_Icc.mp hk).1 hq hu
  have hs : s ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by omega, hhi.trans (pairCut_hi g (I X) _ _ _)⟩
  have hout := ((pairCut_spec g (I X) i hu0 huk hs).mp ⟨hlo, hhi⟩).1
  have htop : (s * k : ℕ) ≤ Y X := by
    have h : ((s * k : ℕ) : ℝ) ≤ Y X := by simpa [Y, x] using hout.2.2.trans (hI X hX).2.2
    exact_mod_cast h
  exact ⟨hk, by rw [mul_comm]; exact (hI X hX).1.trans_lt hout.2.1, by rwa [mul_comm]⟩

private theorem pairStopCoeff_interval (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) {X k s : ℕ} (hk : k ∈ Icc 1 (Y X)) (hs : s ∈ Icc 1 (Y X)) :
    (pairStopCoeff g D p I X k s : ℂ) =
      stoppedCoeff p (pairStopTuples g) (pairStopData g D p I) X k s := by
  have hsmin : s.minFac ≤ Y X + 1 :=
    (Nat.minFac_le (mem_Icc.mp hs).1).trans ((mem_Icc.mp hs).2.trans (Nat.le_succ _))
  have hsleast : leastBound X s = s.minFac := min_eq_left hsmin
  rw [stoppedCoeff, pairStopTuples, if_pos hk, sum_product, pairedLongFactors]
  let term (q u : ℕ) := ∑ key ∈ rectangleKeys g,
    let i : PairStopIndex := (⟨q, u⟩, key)
    if (pairStopData g D p I X k i).lo < s ∧ s ≤ (pairStopData g D p I X k i).hi ∧
      leastBound X s ≤ (pairStopData g D p I X k i).least then
      (pairStopData g D p I X k i).weight else 0
  change _ = (∑ i ∈ k.primeFactors.sigma (fun q => (k / q).divisors), term i.1 i.2) * _
  rw [← sum_sigma']
  dsimp only [term]
  by_cases hcross : firstCrossing (cutoff p X) (x X ^ p.r) s
  · rw [stopShort, if_pos ⟨hs, hcross⟩]
    simp only [sum_mul]
    unfold pairStopCoeff
    simp only [hcross, and_true]
    by_cases hout : outputTest (I X) (s * k : ℕ)
    · simp only [if_pos hout, pairStoppedLong, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun q hq => sum_congr rfl fun u hu => ?_
      obtain ⟨hu0, huk, _⟩ := longFactors_valid (mem_Icc.mp hk).1 hq hu
      have hleast : srLeast X u ≤ Y X + 1 := least_le hu0 (huk.trans (mem_Icc.mp hk).2)
      rw [pairedColumn_eq_rectangles, phi_eq_cmp hu0 hsmin]
      simp only [Complex.ofReal_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun key _ => ?_
      let i : PairStopIndex := (⟨q, u⟩, key)
      have he :
          ((pairStopData g D p I X k i).lo < s ∧ s ≤ (pairStopData g D p I X k i).hi ∧
            leastBound X s ≤ (pairStopData g D p I X k i).least) ↔
            ((primeTest g key.1 (s * k : ℕ) q ∧ sideTest g key.2.1 (s * k : ℕ) (s * u) ∧
              sideTest g key.2.2 (s * k : ℕ) (k / q / u)) ∧ s.minFac ≤ srLeast X u) := by
        simp only [pairStopData]
        rw [← and_assoc, pairCut_spec g (I X) i hu0 huk hs, hsleast]
        simp only [i, min_eq_left hleast, hout, true_and]
      simp only [show ((⟨q, u⟩ : Σ _ : ℕ, ℕ), key) = i from rfl, he]
      by_cases htests : primeTest g key.1 (s * k : ℕ) q ∧ sideTest g key.2.1 (s * k : ℕ) (s * u) ∧
          sideTest g key.2.2 (s * k : ℕ) (k / q / u) <;>
        by_cases hL : s.minFac ≤ srLeast X u <;>
        (simp only [i, pairStopData, htests, hL, and_self, and_false, false_and, if_false, if_true,
          mul_zero, zero_mul, mul_one, Complex.ofReal_zero, Complex.ofReal_mul, cutoff]
        <;> push_cast <;> ring)
    · rw [if_neg hout, Complex.ofReal_zero]
      symm
      refine sum_eq_zero fun q hq => sum_eq_zero fun u hu => sum_eq_zero fun key _ => ?_
      obtain ⟨hu0, huk, _⟩ := longFactors_valid (mem_Icc.mp hk).1 hq hu
      let i : PairStopIndex := (⟨q, u⟩, key)
      have hzero : ¬ ((pairStopData g D p I X k i).lo < s ∧
          s ≤ (pairStopData g D p I X k i).hi ∧
          leastBound X s ≤ (pairStopData g D p I X k i).least) :=
        fun h => hout ((pairCut_spec g (I X) i hu0 huk hs).mp ⟨h.1, h.2.1⟩).1
      simp only [show ((⟨q, u⟩ : Σ _ : ℕ, ℕ), key) = i from rfl, hzero, if_false, zero_mul]
  · have hc : ¬ (s ∈ Icc 1 (Y X) ∧ firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r) s) :=
      fun h => hcross h.2
    simp only [stopShort, if_neg hc, mul_zero, pairStopCoeff, hcross, and_false, if_false,
      Complex.ofReal_zero]

theorem pairStopped_fourier (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (hI : SharpSupport I) {X : ℕ} (hX : 3 ≤ X) (α : ℝ) :
    dsWhat (pairedStopped g D p I) X α =
      ∑ b ∈ stoppedBoxes p X, stoppedRectangles p (pairStopTuples g) (pairStopData g D p I) X b α := by
  have hpoint : dsWhat (pairedStopped g D p I) X =
      dsWhat (fun _ n => ∑ k ∈ n.divisors, pairStopCoeff g D p I X k (n / k)) X := by
    unfold dsWhat dsWC
    congr 1
    exact funext (fun n => congrArg Complex.ofReal (pairedStopped_divisors g D p I X n))
  rw [hpoint]
  apply stopped_fourier p (pairStopTuples g) (pairStopData g D p I)
  · exact fun k s i hi hlo hhi _ => pairStopData_support g D p I hI hX k s i hi hlo hhi
  · exact fun k hk s hs _ => pairStopCoeff_interval g D p I hk hs

theorem pairStopped_modes (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) :
    Modes (stoppedRectangles p (pairStopTuples g) (pairStopData g D p I)) (stoppedBoxes p) p :=
  stoppedRectangles_modes p _ _ (fun _ _ _ _ => min_le_right _ _) (pairStopData_budget g D hD p I)

end

end Goldbach.DS6.Pieces
