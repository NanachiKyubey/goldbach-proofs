import Goldbach.DoubleSieve6Score
import Goldbach.DoubleSieve5ChambersAuxHull

/-! Closed vertex checks for the sorted type slices and the chamber walls. -/

namespace Goldbach.DS6.Finite

open Finset Set DS5Chambers
open scoped Classical

abbrev Simplex (n : ℕ) := Fin (n + 1) → Point (n + 1)

noncomputable def Simplex.free {n : ℕ} (T : Simplex n) (g : Grid) : Fin (n + 1) → Fin n → ℝ :=
  fun j i => (T j).coordinates g i.castSucc

noncomputable def Simplex.hull {n : ℕ} (T : Simplex n) (g : Grid) : Set (Fin n → ℝ) :=
  simplexHull (T.free g)

/-- The vertex lies on the closed sorted slice in grid units. -/
def Point.sortedCheck {k : ℕ} (p : Point k) (g : Grid) : Bool :=
  decide (0 < p.den) && decide ((∑ i, p.num i) = g.denominator * p.den) &&
    (List.finRange k).all (fun i => decide (g.rough * p.den ≤ p.num i)) &&
    (List.finRange k).all fun i => (List.finRange k).all fun j =>
      decide (i ≤ j → p.num i ≤ p.num j)

/-- The sign test uses a closed halfspace at each vertex. -/
def Point.wallCheck {k : ℕ} (p : Point k) (s : Finset (Fin k)) (b : ℕ) (below : Bool) : Bool :=
  let sum := ∑ i ∈ s, p.num i
  if below then decide (sum ≤ b * p.den) else decide (b * p.den ≤ sum)

def Point.chamberCheck {k : ℕ} (p sample : Point k) (g : Grid) : Bool :=
  (List.finRange k).all (fun i => (g.shortLimit :: g.primeKnots).all fun b =>
      p.wallCheck {i} b (sample.below {i} b)) &&
    (DS5Score.groups k).all fun s => g.groupKnots.all fun b =>
      p.wallCheck s.toFinset b (sample.below s.toFinset b)

def Simplex.chamberCheck {n : ℕ} (T : Simplex n) (sample : Point (n + 1)) (g : Grid) : Bool :=
  (List.finRange (n + 1)).all fun j => (T j).sortedCheck g && (T j).chamberCheck sample g

theorem Point.sortedCheck_sound {k : ℕ} {p : Point k} {g : Grid} {t : ℚ}
    (hg : g.Valid t) (hp : p.sortedCheck g = true) :
    0 < p.den ∧ (∑ i, p.coordinates g i) = 1 ∧
      (∀ i, (t : ℝ) ≤ p.coordinates g i) ∧ Monotone (p.coordinates g) := by
  simp only [Point.sortedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hp
  rcases hp with ⟨⟨⟨hp, hsum⟩, hrough⟩, hsort⟩
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg.denominator_pos
  have hP : (0 : ℝ) < p.den := by exact_mod_cast hp
  have hua : (↑g.exponent : ℝ) = (g.rough : ℝ) / g.denominator := by
    simp [Grid.exponent]
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp only [Point.coordinates, ← sum_div, ← Nat.cast_sum, hsum, Nat.cast_mul]
    exact div_self (ne_of_gt (mul_pos hG hP))
  · intro i
    rw [← hg.exponent_eq, hua, Point.coordinates, div_mul_eq_div_div]
    rw [le_div_iff₀ hP, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
    exact_mod_cast hrough i
  · intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsort i j hij) (mul_pos hG hP).le

private theorem closeSlice_sum {n : ℕ} (u : Fin n → ℝ) : ∑ i, DS5Plan.closeSlice u i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [DS5Plan.closeSlice]

/-- Coordinates with sum one have the stated eliminated-coordinate chart. -/
theorem closeSlice_recover {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∑ i, u i = 1) :
    DS5Plan.closeSlice (fun i => u i.castSucc) = u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at hu
    simp only [DS5Plan.closeSlice, Fin.lastCases_last]
    linarith
  · simp [DS5Plan.closeSlice]

/-- The affine combination in the chart also gives the eliminated coordinate.
Only the unit-sum condition on the vertices is needed. -/
theorem Simplex.fullCombination {n : ℕ} {g : Grid} {T : Simplex n} {u : Fin n → ℝ}
    (hT : ∀ j, ∑ i, (T j).coordinates g i = 1) (hu : u ∈ T.hull g) :
    ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, DS5Plan.closeSlice u i = ∑ j, w j * (T j).coordinates g i := by
  rcases hu with ⟨w, hw, hsum, hu⟩
  refine ⟨w, hw, hsum, ?_⟩
  let v := fun i => ∑ j, w j * (T j).coordinates g i
  have hv : ∑ i, v i = 1 := by
    simp only [v]
    rw [sum_comm]
    simp_rw [← mul_sum, hT, mul_one]
    exact hsum
  have he : u = fun i => v i.castSucc := funext hu
  rw [he, closeSlice_recover hv]
  exact fun _ => rfl

private theorem groupCombination {n : ℕ} {g : Grid} {T : Simplex n} {u : Fin n → ℝ}
    (w : Fin (n + 1) → ℝ) (hu : ∀ i, DS5Plan.closeSlice u i = ∑ j, w j * (T j).coordinates g i)
    (s : Finset (Fin (n + 1))) :
    g.denominator * (∑ i ∈ s, DS5Plan.closeSlice u i) =
      ∑ j, w j * (g.denominator * (∑ i ∈ s, (T j).coordinates g i)) := by
  simp only [hu]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, ← mul_assoc, mul_comm (g.denominator : ℝ), mul_assoc]

private theorem weighted_le {k : ℕ} {w v : Fin k → ℝ} {b : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = 1) (hv : ∀ j, v j ≤ b) : ∑ j, w j * v j ≤ b := by
  calc
    _ ≤ ∑ j, w j * b := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j)
    _ = b := by rw [← sum_mul, hsum, one_mul]

private theorem le_weighted {k : ℕ} {w v : Fin k → ℝ} {b : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = 1) (hv : ∀ j, b ≤ v j) : b ≤ ∑ j, w j * v j := by
  calc
    _ = ∑ j, w j * b := by rw [← sum_mul, hsum, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j)

/-- The checked vertices imply containment of the entire hull in the frozen
sorted simplex. -/
theorem Simplex.hull_subset_sorted {n : ℕ} {g : Grid} {t : ℚ} {T : Simplex n}
    (hg : g.Valid t) (hT : ∀ j, (T j).sortedCheck g = true) : T.hull g ⊆ sortedSlice t n := by
  intro u hu
  have hv (j : Fin (n + 1)) := Point.sortedCheck_sound hg (hT j)
  obtain ⟨w, hw, hsum, he⟩ := T.fullCombination (fun j => (hv j).2.1) hu
  constructor
  · intro i j hij
    rw [he i, he j]
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((hv l).2.2.2 hij) (hw l)
  · intro i
    rw [he i]
    exact le_weighted hw hsum fun j => (hv j).2.2.1 i

private theorem Point.wallCheck_sound {k : ℕ} {g : Grid} {p : Point k}
    (hg : 0 < g.denominator) (hp : 0 < p.den) {s : Finset (Fin k)} {b : ℕ} {below : Bool}
    (h : p.wallCheck s b below = true) :
    if below then g.denominator * (∑ i ∈ s, p.coordinates g i) ≤ (b : ℝ)
    else (b : ℝ) ≤ g.denominator * (∑ i ∈ s, p.coordinates g i) := by
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg
  have hP : (0 : ℝ) < p.den := by exact_mod_cast hp
  have he : (g.denominator : ℝ) * (∑ i ∈ s, p.coordinates g i) =
      (↑(∑ i ∈ s, p.num i) : ℝ) / p.den := by
    simp only [Point.coordinates, ← sum_div, Nat.cast_sum]
    field_simp
  rw [he]
  cases below <;> simp [Point.wallCheck] at h ⊢
  · rw [le_div_iff₀ hP]
    exact_mod_cast h
  · rw [div_le_iff₀ hP]
    exact_mod_cast h

private theorem wallComparison {n : ℕ} {g : Grid} {T : Simplex n} {u : Fin n → ℝ}
    (hg : 0 < g.denominator) (hd : ∀ j, 0 < (T j).den)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hu : ∀ i, DS5Plan.closeSlice u i = ∑ j, w j * (T j).coordinates g i)
    {s : Finset (Fin (n + 1))} {b : ℕ} {below : Bool}
    (hb : ∀ j, (T j).wallCheck s b below = true)
    (hneq : g.denominator * (∑ i ∈ s, DS5Plan.closeSlice u i) ≠ (b : ℝ)) :
    below = true ↔ g.denominator * (∑ i ∈ s, DS5Plan.closeSlice u i) < (b : ℝ) := by
  have hv (j : Fin (n + 1)) := Point.wallCheck_sound hg (hd j) (hb j)
  cases below
  · have hle : (b : ℝ) ≤ g.denominator * (∑ i ∈ s, DS5Plan.closeSlice u i) := by
      rw [groupCombination w hu]
      exact le_weighted hw hsum hv
    simp [not_lt.mpr hle]
  · have hle : g.denominator * (∑ i ∈ s, DS5Plan.closeSlice u i) ≤ (b : ℝ) := by
      rw [groupCombination w hu]
      exact weighted_le hw hsum hv
    simp [lt_of_le_of_ne hle hneq]

/-- At every open type on a checked hull, the sample supplies all comparisons
needed by the score theorem, including the cuts for both split sides. -/
theorem Simplex.chamberCheck_sound {n : ℕ} {g : Grid} {t : ℚ} {T : Simplex n}
    {p : Point (n + 1)} (hg : g.Valid t) (hT : T.chamberCheck p g = true)
    {u : Fin n → ℝ} (hu : u ∈ T.hull g) (hopen : g.openType (.composite (n + 1) (DS5Plan.closeSlice u))) :
    Comparisons g p.below (DS5Plan.closeSlice u) := by
  simp only [Simplex.chamberCheck, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Point.chamberCheck] at hT
  have hv (j : Fin (n + 1)) := Point.sortedCheck_sound hg (hT j).1
  obtain ⟨w, hw, hsum, he⟩ := T.fullCombination (fun j => (hv j).2.1) hu
  have hwall {s : Finset (Fin (n + 1))} {b : ℕ} {below : Bool} :=
    wallComparison hg.denominator_pos (fun j => (hv j).1) hw hsum he (s := s) (b := b) (below := below)
  refine ⟨?_, ?_⟩
  · intro i b hb
    have hn := hopen.2.2.2.2.1 i b hb
    simpa only [sum_singleton] using hwall
      (fun j => (hT j).2.1 i b hb) (by simpa only [sum_singleton] using hn)
  · intro s hs b hb
    rw [← DS5Score.groups_toFinset, List.mem_toFinset, List.mem_map] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    exact hwall (fun j => (hT j).2.2 l hl b hb)
      (hopen.2.2.2.2.2 l.toFinset (by
        rw [← DS5Score.groups_toFinset, List.mem_toFinset, List.mem_map]
        exact ⟨l, hl, rfl⟩) b hb)

end Goldbach.DS6.Finite
