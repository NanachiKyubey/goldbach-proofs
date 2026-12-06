import Goldbach.DoubleSieve6PiecesWeights
import Goldbach.DoubleSieve6PiecesGrid
import Goldbach.DoubleSieve5PiecesExpansion
import Batteries.Tactic.OpenPrivate

/-! Apply two independent prefixes to the original ordered sides. Symmetry
allows both stopped orientations to use the same moving-side interval. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

open private marked_stop_reindex from Goldbach.DoubleSieve3PiecesAuxDecomp

theorem pairedColumn_swap (g : Grid) (D : Table) (n : ℝ) (p u v : ℕ) :
    pairedColumn g D n p u v = pairedColumn g D n p v u := by
  simp only [pairedColumn, splitMark_swap g D n p u v,
    and_comm (a := 1 < u) (b := 1 < v)]

theorem rectangleCoeff_abs_le (D : Table) (key : ℕ × ℕ × ℕ) :
    |rectangleCoeff D key| ≤ 2 * coefficientBudget D := by
  unfold rectangleCoeff splitCoeff
  refine (abs_add_le _ _).trans ?_
  rw [Int.cast_add, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hs (i j : Key) :
      |(D.coeff i : ℝ) + D.coeff j| ≤ coefficientBudget D + coefficientBudget D :=
    (abs_add_le _ _).trans (add_le_add (coeff_abs_le D i) (coeff_abs_le D j))
  linarith only [coeff_abs_le D (.full key.1), hs (.split key.1 (min key.2.1 key.2.2) none)
    (.split key.1 (min key.2.1 key.2.2) (some (max key.2.1 key.2.2)))]

theorem primeFactors_eq_filter_divisors (n : ℕ) :
    n.primeFactors = n.divisors.filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_divisors]
  tauto

/-- The same bare polynomial is used for the true marks and for the mesh
marks. Only the reference argument of the gates can differ. -/
def pairedUnstoppedAt (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (ref : ℕ → ℕ → ℝ) : DSWeight := fun X n =>
  if outputTest (I X) n then
    let z := sr2Z (Y X) p.t
    let U := unstopped z (x X ^ p.r)
    (Real.log (x X) / D.scale) *
      ∑ q ∈ n.primeFactors, ∑ u ∈ (n / q).divisors,
        pairedColumn g D (ref X n) q u (n / q / u) * srPhi z q * (U u * U (n / q / u))
  else 0

def pairedUnstopped (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ) : DSWeight :=
  pairedUnstoppedAt g D p I (fun _ n => n)

def pairStoppedLong (g : Grid) (D : Table) (p : RangeParams) (X n k s : ℕ) : ℝ :=
  let z := sr2Z (Y X) p.t
  ∑ q ∈ k.primeFactors, ∑ u ∈ (k / q).divisors,
    let v := k / q / u
    pairedColumn g D n q (s * u) v * srPhi z q * srPhi s.minFac u *
      (srPhi z v + unstopped z (x X ^ p.r) v)

def pairedStopped (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n => if outputTest (I X) n then
    (Real.log (x X) / D.scale) *
      ∑ s ∈ n.divisors.filter (firstCrossing (sr2Z (Y X) p.t) (x X ^ p.r)),
        srMu s * pairStoppedLong g D p X n (n / s) s
  else 0

theorem paired_prefix_expansion (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    {X n : ℕ} (hX : 3 ≤ X) :
    undeletedPair g D p.t I X n =
      pairedUnstopped g D p I X n + pairedStopped g D p I X n := by
  unfold undeletedPair pairedUnstopped pairedUnstoppedAt pairedStopped
  by_cases hout : outputTest (I X) n
  · simp only [if_pos hout]
    rw [← mul_add]
    congr 1
    have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans hout.1)
    let z := sr2Z (Y X) p.t
    let d := x X ^ p.r
    have hd : 1 < d := Real.one_lt_rpow (SieveRangePieces.one_lt_x hX) p.r_pos
    let F (q u v : ℕ) := pairedColumn g D n q u v * srPhi z q
    let S (q s k : ℕ) := srMu s * ∑ u ∈ k.divisors,
      F q (s * u) (k / u) * srPhi s.minFac u * (srPhi z (k / u) + unstopped z d (k / u))
    have heach (q : ℕ) (hq : q ∈ n.primeFactors) :
        (∑ u ∈ (n / q).divisors, F q u (n / q / u) * (srPhi z u * srPhi z (n / q / u))) =
        (∑ u ∈ (n / q).divisors, F q u (n / q / u) * (unstopped z d u * unstopped z d (n / q / u))) +
          ∑ s ∈ (n / q).divisors.filter (firstCrossing z d), S q s (n / q / s) := by
      have hqdiv := Nat.dvd_of_mem_primeFactors hq
      have hqpos := (Nat.prime_of_mem_primeFactors hq).pos
      have hnq : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqdiv) hqpos
      rw [ordered_cofactor_expansion hnq hd]
      rw [add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      simp only [S, ← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      have hswap : F q (n / q / s / u) (s * u) = F q (s * u) (n / q / s / u) := by
        dsimp only [F]
        rw [pairedColumn_swap g D n q (n / q / s / u) (s * u)]
      rw [hswap]
      ring
    have hreindex :
        (∑ q ∈ n.primeFactors, ∑ s ∈ (n / q).divisors.filter (firstCrossing z d),
          S q s (n / q / s)) =
        ∑ s ∈ n.divisors.filter (firstCrossing z d), srMu s * pairStoppedLong g D p X n (n / s) s := by
      let G (q s : ℕ) := if q.Prime then
        if firstCrossing z d s then S q s (n / q / s) else 0 else 0
      have hG := marked_stop_reindex hn G
      calc
        _ = ∑ q ∈ n.divisors, ∑ s ∈ (n / q).divisors, G q s := by
          rw [primeFactors_eq_filter_divisors, sum_filter]
          refine sum_congr rfl fun q _ => ?_
          by_cases hq : q.Prime <;> simp [G, sum_filter, hq]
        _ = ∑ s ∈ n.divisors, ∑ q ∈ (n / s).divisors, G q s := hG
        _ = _ := by
          rw [sum_filter]
          refine sum_congr rfl fun s _ => ?_
          by_cases hs : firstCrossing z d s
          · simp only [G, hs, if_true]
            rw [← sum_filter, ← primeFactors_eq_filter_divisors]
            simp only [Nat.div_right_comm n, S, pairStoppedLong, F, z, d, mul_sum]
          · simp [G, hs]
    calc
      _ = ∑ q ∈ n.primeFactors, ∑ u ∈ (n / q).divisors,
          F q u (n / q / u) * (srPhi z u * srPhi z (n / q / u)) := by
        refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
        dsimp only [F, z]
        ring
      _ = ∑ q ∈ n.primeFactors,
          ((∑ u ∈ (n / q).divisors, F q u (n / q / u) * (unstopped z d u * unstopped z d (n / q / u))) +
            ∑ s ∈ (n / q).divisors.filter (firstCrossing z d), S q s (n / q / s)) :=
        sum_congr rfl heach
      _ = _ := by
        rw [sum_add_distrib, hreindex]
  · simp [hout]

end

end Goldbach.DS6.Pieces
