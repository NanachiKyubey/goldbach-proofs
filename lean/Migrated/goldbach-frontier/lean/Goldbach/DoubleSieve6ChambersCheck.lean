import Goldbach.DoubleSieve6MassList
import Goldbach.DoubleSieve6ChambersPartition
import Goldbach.DoubleSieve6ChambersSeparate
import Goldbach.DoubleSieve6ChambersVolume
import Goldbach.DoubleSieve6MassGeometry

/-! Finite checks for the coverage and null intersections of a degree. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory Set
open scoped Classical Function

/-- A point signature records exactly the comparisons needed for a score. -/
def Point.signature {k : ℕ} (p : Point k) (g : Grid) : List Bool :=
  (List.finRange k).flatMap (fun i => (g.shortLimit :: g.primeKnots).map (p.below {i})) ++
    (DS5Score.groups k).flatMap (fun s => g.groupKnots.map (p.below s.toFinset))

theorem Point.signature_agrees {k : ℕ} {g : Grid} {p q : Point k} {u : Fin k → ℝ}
    (hp : Comparisons g p.below u) (hq : Comparisons g q.below u) : p.signature g = q.signature g := by
  simp only [Point.signature, List.flatMap_def]
  congr 1
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    apply List.map_congr_left
    intro b hb
    exact Bool.eq_iff_iff.mpr ((hp.singleton i b hb).trans (hq.singleton i b hb).symm)
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro s hs
    apply List.map_congr_left
    intro b hb
    have hs' : s.toFinset ∈ DS5Plan.properGroups := by
      rw [← DS5Score.groups_toFinset, List.mem_toFinset, List.mem_map]
      exact ⟨s, hs, rfl⟩
    exact Bool.eq_iff_iff.mpr ((hp.proper s.toFinset hs' b hb).trans (hq.proper s.toFinset hs' b hb).symm)

structure GeometryRow (n : ℕ) where
  sample : Point (n + 1)
  input : MassInput

def GeometryRow.check {n : ℕ} (row : GeometryRow n) (g : Grid) : Bool :=
  row.input.volumeCheck n && (row.input.simplex g).chamberCheck row.sample g

/-- A separator is needed between like-labeled pieces. A different point
signature already supplies a null overlap by the proved wall checks. -/
def GeometryRow.pairCheck {n : ℕ} (a b : GeometryRow n) (g : Grid) (plane : Separator n) : Bool :=
  if a.sample.signature g = b.sample.signature g then plane.check (a.input.simplex (n := n) g) (b.input.simplex (n := n) g)
  else true

theorem GeometryRow.pairCheck_sound {n : ℕ} {a b : GeometryRow n} {g : Grid} {t : ℚ}
    (hg : g.Valid t) (hn : 1 ≤ n) (ha : a.check g = true) (hb : b.check g = true)
    (P : Separator n) (hp : a.pairCheck b g P = true) :
    AEDisjoint volume ((a.input.simplex (n := n) g).hull g) ((b.input.simplex (n := n) g).hull g) := by
  simp only [GeometryRow.check, Bool.and_eq_true] at ha hb
  by_cases hs : a.sample.signature g = b.sample.signature g
  · have hd {C : GeometryRow n} (h : C.input.volumeCheck n = true) (j : Fin (n+1)) :
        0 < ((C.input.simplex g) j).den := by
      simp only [MassInput.volumeCheck, decide_eq_true_eq] at h
      exact h.1
    exact P.aedisjoint_of_check hg.denominator_pos (hd ha.1) (hd hb.1) (by simpa [GeometryRow.pairCheck, hs] using hp)
  · let T (i : Bool) := if i then a.input.simplex (n := n) g else b.input.simplex (n := n) g
    let s (i : Bool) := if i then a.sample else b.sample
    have hT (i : Bool) : (T i).chamberCheck (s i) g = true := by
      cases i
      · exact hb.2
      · exact ha.2
    apply different_chambers_aedisjoint hg hn T s hT (i := true) (j := false)
    intro u h₁ h₂
    exact hs (Point.signature_agrees h₁ h₂)

/-- Check the exact chart-volume sum using a common positive integer unit.
The row determinants and the denominator divisibility checks are independent. -/
def volumeSumCheck {n : ℕ} (rows : List (GeometryRow n)) (unit target : ℕ) : Bool :=
  decide (0 < unit) && rows.all (fun row => decide (0 < row.input.volumeDen ∧ row.input.volumeDen ∣ unit)) &&
    decide ((rows.map fun row => row.input.volumeNum * (unit / row.input.volumeDen)).sum = target)

theorem volumeSumCheck_sound {n : ℕ} {rows : List (GeometryRow n)} {unit target : ℕ}
    (h : volumeSumCheck rows unit target = true) :
    (rows.map fun row => (row.input.volumeNum : ℝ) / row.input.volumeDen).sum = (target : ℝ) / unit := by
  simp only [volumeSumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hu : (0 : ℝ) < unit := Nat.cast_pos.mpr h.1.1
  have he (row : GeometryRow n) (hr : row ∈ rows) :
      (row.input.volumeNum : ℝ) / row.input.volumeDen = ((row.input.volumeNum * (unit / row.input.volumeDen) : ℕ) : ℝ) / unit := by
    have hd : (0 : ℝ) < row.input.volumeDen := Nat.cast_pos.mpr (h.1.2 row hr).1
    have hh : (↑(unit / row.input.volumeDen : ℕ) : ℝ) = (unit : ℝ) / row.input.volumeDen := by
      apply (eq_div_iff hd.ne').mpr
      exact_mod_cast Nat.div_mul_cancel (h.1.2 row hr).2
    rw [Nat.cast_mul, hh]
    field_simp
  rw [show (rows.map fun row => (row.input.volumeNum : ℝ) / row.input.volumeDen).sum =
      (rows.map fun row => ((row.input.volumeNum * (unit / row.input.volumeDen) : ℕ) : ℝ) / unit).sum from
    congrArg List.sum (List.map_congr_left he)]
  simp only [div_eq_mul_inv, ← sum_list_mul]
  have he := congrArg (Nat.cast : ℕ → ℝ) h.2
  simp only [Nat.cast_list_sum, List.map_map, Function.comp_def] at he
  rw [he]

end Goldbach.DS6.Finite
