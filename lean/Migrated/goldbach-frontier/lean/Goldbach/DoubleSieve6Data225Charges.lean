import Goldbach.DoubleSieve6Data225
import Goldbach.DoubleSieve6FiniteCharges

/-! Scaled integer values of the compact225 score and residual functions. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

inductive CompactComponent
  | score1 | score2 | score3 | score4
  | residual1 | residual2 | residual3 | residual4
  | rough
  deriving DecidableEq

abbrev compactDenom : ℕ := 20000000

def compactScoreNumerator {k : ℕ} (D : NatTable) (point : Option (Point k)) : Lanes :=
  match point with
  | none => (D.coeff .constant).scale 2
  | some p => eval compactGrid D p.below

def compactNumerator {k : ℕ} (point : Option (Point k)) (branch : CompactComponent) : Lanes :=
  let d1 := compactScoreNumerator compactD1 point
  let d2 := compactScoreNumerator compactD2 point
  let d3 := compactScoreNumerator compactD3 point
  let d4 := compactScoreNumerator compactD4 point
  let prime := if point.isNone then compactDenom else 0
  let r1 := startNumerator d1 prime
  let r2 := subtractNumerator prime d2
  let r3 := subtractNumerator r1 d3
  let r4 := subtractNumerator r2 d4
  match branch with
  | .score1 => d1
  | .score2 => d2
  | .score3 => d3
  | .score4 => d4
  | .residual1 => ⟨r1, 0⟩
  | .residual2 => ⟨r2, 0⟩
  | .residual3 => ⟨r3, 0⟩
  | .residual4 => ⟨r4, 0⟩
  | .rough => ⟨compactDenom, 0⟩

noncomputable section

def compactFunction : CompactComponent → RoughType → ℝ
  | .score1 => compactD1.table.score compactGrid
  | .score2 => compactD2.table.score compactGrid
  | .score3 => compactD3.table.score compactGrid
  | .score4 => compactD4.table.score compactGrid
  | .residual1 => compactState1.left
  | .residual2 => compactState2.right
  | .residual3 => compactState3.left
  | .residual4 => compactState4.right
  | .rough => fun _ => 1

def compactInterval : CompactComponent → Interval
  | .score1 => d1
  | .score2 => d2
  | .score3 => d3
  | .score4 => d4
  | .residual1 => r1
  | .residual2 => r2
  | .residual3 => r3
  | .residual4 => r4
  | .rough => ⟨0, u4⟩

private theorem compose_compactNumerator {k : ℕ} (p : Option (Point k)) (x : RoughType)
    (hp : ((if p.isNone then compactDenom else 0 : ℕ) : ℝ) / (compactDenom : ℝ) = indicator .prime x)
    (h1 : ((compactScoreNumerator compactD1 p).value : ℝ) / (compactDenom : ℝ) = compactFunction .score1 x)
    (h2 : ((compactScoreNumerator compactD2 p).value : ℝ) / (compactDenom : ℝ) = compactFunction .score2 x)
    (h3 : ((compactScoreNumerator compactD3 p).value : ℝ) / (compactDenom : ℝ) = compactFunction .score3 x)
    (h4 : ((compactScoreNumerator compactD4 p).value : ℝ) / (compactDenom : ℝ) = compactFunction .score4 x)
    (branch : CompactComponent) : ((compactNumerator p branch).value : ℝ) / compactDenom = compactFunction branch x := by
  have hD : (0 : ℝ) < compactDenom := by norm_num
  have hh₁ := startNumerator_sound (compactScoreNumerator compactD1 p) (if p.isNone then compactDenom else 0) hD
  have hh₂ := subtractNumerator_sound (if p.isNone then compactDenom else 0) (compactScoreNumerator compactD2 p) hD
  cases branch
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · simp only [compactNumerator, Lanes.value, Int.cast_sub, Int.cast_natCast, Nat.cast_zero, sub_zero]
    rw [hh₁, h1, hp]
    rfl
  · simp only [compactNumerator, Lanes.value, Int.cast_sub, Int.cast_natCast, Nat.cast_zero, sub_zero]
    rw [hh₂, hp, h2]
    rfl
  · have hh₃ := subtractNumerator_sound
      (startNumerator (compactScoreNumerator compactD1 p) (if p.isNone then compactDenom else 0))
      (compactScoreNumerator compactD3 p) hD
    simp only [compactNumerator, Lanes.value, Int.cast_sub, Int.cast_natCast, Nat.cast_zero, sub_zero]
    rw [hh₃, hh₁, h3, h1, hp]
    rfl
  · have hh₄ := subtractNumerator_sound
      (subtractNumerator (if p.isNone then compactDenom else 0) (compactScoreNumerator compactD2 p))
      (compactScoreNumerator compactD4 p) hD
    simp only [compactNumerator, Lanes.value, Int.cast_sub, Int.cast_natCast, Nat.cast_zero, sub_zero]
    rw [hh₄, hh₂, h4, h2, hp]
    rfl
  · norm_num [compactNumerator, Lanes.value, compactFunction]

theorem compactNumerator_composite {k : ℕ} (p : Point k) (u : Fin k → ℝ)
    (h : Comparisons compactGrid p.below u) (branch : CompactComponent) :
    ((compactNumerator (some p) branch).value : ℝ) / compactDenom = compactFunction branch (.composite k u) := by
  apply compose_compactNumerator
  · simp [indicator]
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD1.scale : ℝ) = compactDenom by norm_num [compactD1]] using
      eval_score _ _ compact225_grid compactD1 _ _ h
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD2.scale : ℝ) = compactDenom by norm_num [compactD2]] using
      eval_score _ _ compact225_grid compactD2 _ _ h
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD3.scale : ℝ) = compactDenom by norm_num [compactD3]] using
      eval_score _ _ compact225_grid compactD3 _ _ h
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD4.scale : ℝ) = compactDenom by norm_num [compactD4]] using
      eval_score _ _ compact225_grid compactD4 _ _ h

theorem compactNumerator_prime (branch : CompactComponent) :
    ((compactNumerator (k := 0) none branch).value : ℝ) / compactDenom = compactFunction branch .prime := by
  apply compose_compactNumerator
  · simp [indicator]
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD1.scale : ℝ) = compactDenom by norm_num [compactD1]] using
      eval_prime compactGrid compactD1
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD2.scale : ℝ) = compactDenom by norm_num [compactD2]] using
      eval_prime compactGrid compactD2
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD3.scale : ℝ) = compactDenom by norm_num [compactD3]] using
      eval_prime compactGrid compactD3
  · simpa only [compactScoreNumerator, compactFunction, show 2 * (compactD4.scale : ℝ) = compactDenom by norm_num [compactD4]] using
      eval_prime compactGrid compactD4

theorem compact225_intervals_of_components
    (h : ∀ b, (compactInterval b).Contains (typeMean compact225.exponent (compactFunction b))) : Compact225Intervals := by
  exact ⟨h .score1, h .score2, h .score3, h .score4, h .residual1, h .residual2, h .residual3, h .residual4, (h .rough).2⟩

end
end Goldbach.DS6.Finite
