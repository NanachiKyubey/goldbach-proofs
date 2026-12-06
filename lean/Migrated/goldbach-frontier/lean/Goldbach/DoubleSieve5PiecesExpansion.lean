import Goldbach.DoubleSieve5PiecesPrefix
import Goldbach.DoubleSieve5PiecesDilation
import Goldbach.DoubleSieve3PiecesAuxDecomp
import Batteries.Tactic.OpenPrivate

/-! Regroup the stopped prefixes with their original cofactors, before taking dyadic sums. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

open private marked_small_reindex marked_stop_reindex from Goldbach.DoubleSieve3PiecesAuxDecomp

/-- The ordinary Type I multiplier is the marked divisor times the unstopped prefix.
The stopped terms are indexed by the full stopped divisor and its long cofactor. -/
theorem one_cofactor_expansion {n : ℕ} (hn : 0 < n) (z : ℕ) {D : ℝ} (hD : 1 < D)
    (F : ℕ → ℝ) :
    (∑ d ∈ n.divisors, F d * srPhi z (n / d)) =
      (∑ k ∈ n.divisors, ∑ d ∈ k.divisors,
        if smallPrimes z (k / d) ∧ ((k / d : ℕ) : ℝ) < D then F d * srMu (k / d) else 0) +
      ∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s *
        ∑ d ∈ (n / s).divisors, F d * srPhi s.minFac (n / s / d) := by
  let I := fun d a => if smallPrimes z a ∧ (a : ℝ) < D then F d * srMu a else 0
  let V := fun d s => if firstCrossing z D s then F d * (srMu s * srPhi s.minFac (n / s / d)) else 0
  calc
    _ = (∑ d ∈ n.divisors, ∑ a ∈ (n / d).divisors, I d a) +
          ∑ d ∈ n.divisors, ∑ s ∈ (n / d).divisors, V d s := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [prefix_identity z hD (n / d), mul_add, unstopped, stopped, sum_filter, mul_sum,
        mul_ite, mul_zero, I, V, Nat.div_right_comm n d]
    _ = _ := by
      rw [marked_small_reindex hn, marked_stop_reindex hn]
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : firstCrossing z D s
      · simp only [V, if_pos hs, mul_sum]
        exact sum_congr rfl fun d _ => by ring
      · simp [V, hs]

private theorem divisor_triple_reindex {n : ℕ} (hn : 0 < n) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ n.divisors, ∑ s ∈ u.divisors, F s (u / s) (n / u)) =
      ∑ s ∈ n.divisors, ∑ a ∈ (n / s).divisors, F s a (n / s / a) := by
  have he := (marked_small_reindex hn (fun s a => F s a (n / (s * a)))).symm
  calc
    _ = ∑ u ∈ n.divisors, ∑ s ∈ u.divisors, F s (u / s) (n / (s * (u / s))) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun s hs => ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)]
    _ = _ := by simpa only [Nat.div_div_eq_div_mul] using he

/-- In the first stopped term, the reconstructed original coordinate is `s * a`.
The fixed coordinate is left on the long side with its full weight. -/
theorem stopped_left_expansion {n z : ℕ} (hn : 0 < n) (D : ℝ) (F : ℕ → ℕ → ℝ)
    (G : ℕ → ℝ) :
    (∑ u ∈ n.divisors, F u (n / u) * stopped z D u * G (n / u)) =
      ∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s *
        ∑ a ∈ (n / s).divisors,
          F (s * a) (n / s / a) * srPhi s.minFac a * G (n / s / a) := by
  let V := fun s a v => if firstCrossing z D s then F (s * a) v * (srMu s * srPhi s.minFac a) * G v else 0
  calc
    _ = ∑ u ∈ n.divisors, ∑ s ∈ u.divisors, V s (u / s) (n / u) := by
      refine sum_congr rfl fun u _ => ?_
      rw [stopped, sum_filter, mul_sum, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      simp only [V, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)]
      split_ifs <;> simp
    _ = _ := by
      rw [divisor_triple_reindex hn, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : firstCrossing z D s
      · simp only [V, if_pos hs, mul_sum]
        exact sum_congr rfl fun a _ => by ring
      · simp [V, hs]

/-- The right stopped term is obtained by swapping the original coordinates.
In particular the entire `unstopped` weight can be supplied as `G`. -/
theorem stopped_right_expansion {n z : ℕ} (hn : 0 < n) (D : ℝ) (F : ℕ → ℕ → ℝ)
    (G : ℕ → ℝ) :
    (∑ u ∈ n.divisors, F u (n / u) * G u * stopped z D (n / u)) =
      ∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s *
        ∑ a ∈ (n / s).divisors,
          F (n / s / a) (s * a) * srPhi s.minFac a * G (n / s / a) := by
  let Γ := fun u v => F u v * G u * stopped z D v
  change (∑ u ∈ n.divisors, Γ u (n / u)) = _
  rw [← Nat.sum_divisorsAntidiagonal Γ, Nat.sum_divisorsAntidiagonal' Γ]
  calc
    _ = ∑ v ∈ n.divisors, F (n / v) v * stopped z D v * G (n / v) := by
      exact sum_congr rfl fun v _ => by dsimp [Γ]; ring
    _ = _ := stopped_left_expansion hn D (fun v u => F u v) G

/-- Apply the two-prefix identity to every ordered factorization of the residual
integer, with the coefficient evaluated at the original two coordinates. -/
theorem ordered_cofactor_expansion {n z : ℕ} (hn : 0 < n) {D : ℝ} (hD : 1 < D)
    (F : ℕ → ℕ → ℝ) :
    (∑ u ∈ n.divisors, F u (n / u) * (srPhi z u * srPhi z (n / u))) =
      (∑ u ∈ n.divisors, F u (n / u) * (unstopped z D u * unstopped z D (n / u))) +
      (∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s *
        ∑ a ∈ (n / s).divisors, F (s * a) (n / s / a) * srPhi s.minFac a * srPhi z (n / s / a)) +
      (∑ s ∈ n.divisors.filter (firstCrossing z D), srMu s *
        ∑ a ∈ (n / s).divisors, F (n / s / a) (s * a) * srPhi s.minFac a *
          unstopped z D (n / s / a)) := by
  calc
    _ = (∑ u ∈ n.divisors, F u (n / u) * (unstopped z D u * unstopped z D (n / u))) +
        (∑ u ∈ n.divisors, F u (n / u) * stopped z D u * srPhi z (n / u)) +
        (∑ u ∈ n.divisors, F u (n / u) * unstopped z D u * stopped z D (n / u)) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [ds5_two_prefix_identity z u (n / u) hD]
      ring
    _ = _ := by
      rw [stopped_left_expansion hn D F (srPhi z), stopped_right_expansion hn D F (unstopped z D)]

/-- Freezing gives ordinary interval cuts in the divided coordinates. The phase and
product cutoff still use the full integer `p * (e₁ * u) * (e₂ * v)`. -/
def frozenTwoSideBox (e₁ e₂ : ℕ) (Ds Dv Dw : ℝ) (primeCut leftCut rightCut out : ℝ × ℝ)
    (c : ℕ → ℂ) : TwoSmoothBox where
  short := Ds
  left := Dv
  right := Dw
  nCut := Set.Ioc (((e₁ * e₂ : ℕ) : ℝ) * primeCut.1) (((e₁ * e₂ : ℕ) : ℝ) * primeCut.2)
  vCut := Set.Ioc (leftCut.1 / (e₁ : ℝ)) (leftCut.2 / (e₁ : ℝ))
  wCut := Set.Ioc (rightCut.1 / (e₂ : ℝ)) (rightCut.2 / (e₂ : ℝ))
  productCut := Set.Ioc out.1 out.2
  leftLog := false
  rightLog := false
  c := dilatedCoefficient (e₁ * e₂) c

theorem frozenTwoSideBox_sum (X : ℕ) {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂)
    (Ds Dv Dw : ℝ) (P U V I : ℝ × ℝ) (c : ℕ → ℂ) (α : ℝ) :
    boxSum X (frozenTwoSideBox e₁ e₂ Ds Dv Dw P U V I c) α =
      ∑ p ∈ undilatedDyad X (e₁ * e₂) Ds, ∑ u ∈ dyad X Dv, ∑ v ∈ dyad X Dw,
        if (p : ℝ) ∈ Set.Ioc P.1 P.2 ∧ ((e₁ * u : ℕ) : ℝ) ∈ Set.Ioc U.1 U.2 ∧
          ((e₂ * v : ℕ) : ℝ) ∈ Set.Ioc V.1 V.2 ∧
          ((p * (e₁ * u) * (e₂ * v) : ℕ) : ℝ) ∈ Set.Ioc I.1 I.2 ∧
          p * (e₁ * u) * (e₂ * v) ≤ Y X then
          c p * e ((p * (e₁ * u) * (e₂ * v) : ℕ) * α)
        else 0 := by
  let b := frozenTwoSideBox e₁ e₂ Ds Dv Dw P U V I c
  change boxSum X {b with c := dilatedCoefficient (e₁ * e₂) c} α = _
  rw [boxSum_dilation X _ (Nat.mul_pos h₁ h₂) b c α]
  refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have ht : ((e₁ * e₂) * p) * u * v = p * (e₁ * u) * (e₂ * v) := by ac_rfl
  have h₁' : (0 : ℝ) < e₁ := Nat.cast_pos.mpr h₁
  have h₂' : (0 : ℝ) < e₂ := Nat.cast_pos.mpr h₂
  have hl' : (0 : ℝ) < ((e₁ * e₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos h₁ h₂)
  rw [ht]
  simp only [b, frozenTwoSideBox, smooth, Bool.false_eq_true, if_false, mul_one, Set.mem_Ioc,
    div_lt_iff₀ h₁', div_lt_iff₀ h₂', le_div_iff₀ h₁', le_div_iff₀ h₂',
    Nat.cast_mul (e₁ * e₂) p, Nat.cast_mul e₁ u, Nat.cast_mul e₂ v,
    mul_lt_mul_iff_right₀ hl', mul_le_mul_iff_right₀ hl',
    mul_comm (u : ℝ) (e₁ : ℝ), mul_comm (v : ℝ) (e₂ : ℝ)]

end
end Goldbach.DS5Pieces
