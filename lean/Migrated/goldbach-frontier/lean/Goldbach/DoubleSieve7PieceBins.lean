import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve6PiecesIntervals
import Mathlib.Data.Finset.Sort

/-! Refine the denominator for the strict gate while keeping the original
half-open bin indices. Auxiliary grids supply the DS6 geometry and Type I
inputs at the same roughness. -/

namespace Goldbach.DS7

open Finset DS6
open DS6.Pieces (knotExponent)
open scoped Classical

noncomputable section

def scaleGrid (N : ℕ) (g : DS6.Grid) : DS6.Grid where
  denominator := N * g.denominator
  rough := N * g.rough
  typeILimit := N * g.typeILimit
  shortLimit := N * g.shortLimit
  primeKnots := g.primeKnots.map (N * ·)
  groupKnots := g.groupKnots.map (N * ·)
  aggregateKnots := g.aggregateKnots.map (N * ·)
  sideKnots := g.sideKnots.map (N * ·)

def trimGrid (N : ℕ) (g : DS6.Grid) : DS6.Grid :=
  { scaleGrid N g with shortLimit := N * g.shortLimit - 1 }

/-- The Type I columns depend on every input of the score grid except its
short gate. The roughness gives a valid DS6 gate for those columns. -/
def typeIGrid (g : DS6.Grid) : DS6.Grid :=
  { g with shortLimit := g.rough }

theorem scaleGrid_exponent {N : ℕ} (hN : 0 < N) (g : DS6.Grid) :
    (scaleGrid N g).exponent = g.exponent := by
  have h : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [scaleGrid, DS6.Grid.exponent, Nat.cast_mul]
  exact mul_div_mul_left _ _ h

theorem scaleGrid_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) : Grid.Valid (scaleGrid N g) t := by
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmap (l : List ℕ) (h : l.Pairwise (· < ·)) :
      (l.map (N * ·)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (h.imp fun hab => Nat.mul_lt_mul_of_pos_left hab hN)
  refine ⟨Nat.mul_pos hN hg.denominator_pos, (scaleGrid_exponent hN g).trans hg.exponent_eq,
    ?_, ?_, hmap _ hg.prime_order, hmap _ hg.group_order, hmap _ hg.aggregate_order,
    hmap _ hg.side_order, ?_, ?_, List.mem_map_of_mem hg.typeI_wall, ?_, ?_, ?_⟩
  · simpa only [scaleGrid, Nat.cast_mul, mul_div_mul_left _ _ hNq] using hg.typeI
  · simpa only [scaleGrid, Nat.cast_mul, mul_div_mul_left _ _ hNq] using hg.short
  · simp [scaleGrid, List.head?_map, hg.first_prime]
  · intro b hb
    change b ∈ _ at hb
    rw [scaleGrid, ← List.map_append] at hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact Nat.mul_le_mul_left N (hg.knots_le v hv)
  · exact hg.short_wall.imp (Nat.mul_le_mul_left N) (fun hb => List.mem_map_of_mem hb)
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (hg.aggregate_walls v hv)
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (hg.side_walls v hv)

theorem typeIGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : t ≤ 1 / 6) : (typeIGrid g).Valid t := by
  have hcut : (g.rough : ℚ) / g.denominator ≤ 1 / 8 + t / 4 := by
    change g.exponent ≤ _
    rw [hg.exponent_eq]
    linarith
  exact ⟨hg.denominator_pos, hg.exponent_eq, hg.typeI, hcut, hg.prime_order, hg.group_order,
    hg.aggregate_order, hg.side_order, hg.first_prime, hg.knots_le, hg.typeI_wall,
    Or.inl le_rfl, hg.aggregate_walls, hg.side_walls⟩

theorem trimGrid_typeI_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) (ht : t ≤ 1 / 6) : (typeIGrid (trimGrid N g)).Valid t :=
  typeIGrid_valid (g := scaleGrid N g) (scaleGrid_valid hN hg) ht

theorem trimGrid_bin {N : ℕ} (hN : 0 < N) (g : DS6.Grid) (knots : List ℕ) (u : ℝ) :
    (trimGrid N g).bin (knots.map (N * ·)) u = g.bin knots u := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [DS6.Pieces.bin_eq_filter, List.filter_map, List.length_map, trimGrid, scaleGrid,
    Nat.cast_mul, mul_assoc, mul_le_mul_iff_of_pos_left hNr, Function.comp_def]

theorem trimGrid_short_le {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator) :
    knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ knotExponent g g.shortLimit := by
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold knotExponent trimGrid scaleGrid
  push_cast only [Nat.cast_mul]
  rw [← mul_div_mul_left (g.shortLimit : ℝ) (g.denominator : ℝ) hNr]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.sub_le (N * g.shortLimit) 1

theorem trimGrid_short_lt_quarter {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) :
    knotExponent (trimGrid N g) (trimGrid N g).shortLimit < 1 / 4 := by
  have hq : knotExponent g g.shortLimit ≤ 1 / 4 := by
    simpa only [knotExponent, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hg.short
  by_cases h : g.shortLimit = 0
  · norm_num [knotExponent, trimGrid, scaleGrid, h]
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  refine lt_of_lt_of_le ?_ hq
  unfold knotExponent trimGrid scaleGrid
  push_cast only [Nat.cast_mul]
  rw [← mul_div_mul_left (g.shortLimit : ℝ) (g.denominator : ℝ) hNr]
  refine div_lt_div_of_pos_right ?_ (by positivity [hg.denominator_pos])
  exact_mod_cast Nat.sub_lt (Nat.mul_pos hN (Nat.pos_of_ne_zero h)) (Nat.one_pos)

theorem trimGrid_loss_le {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator) :
    knotExponent g g.shortLimit - knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤
      1 / (N : ℝ) := by
  by_cases h : g.shortLimit = 0
  · simp [knotExponent, trimGrid, scaleGrid, h]
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
  have hS : 1 ≤ N * g.shortLimit := Nat.mul_pos hN (Nat.pos_of_ne_zero h)
  unfold knotExponent trimGrid scaleGrid
  rw [Nat.cast_sub hS, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, sub_div,
    mul_div_mul_left _ _ hNr.ne']
  have hd : (N : ℝ) ≤ (N : ℝ) * g.denominator :=
    le_mul_of_one_le_right hNr.le (Nat.one_le_cast.mpr hg)
  rw [sub_sub_cancel]
  exact one_div_le_one_div_of_le hNr hd

/-- The same marked subsets give exactly the original score. All bin keys
and the prime atom are preserved, even at the bin endpoints. -/
theorem trimGrid_score_eq {N : ℕ} (hN : 0 < N) {g : DS6.Grid} (hg : 0 < g.denominator)
    (D : Table) {k : ℕ} (u : Fin k → ℝ)
    (h : ∀ i, ¬ (knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
      u i < knotExponent g g.shortLimit)) :
    D.score (trimGrid N g) (.composite k u) = D.score g (.composite k u) := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
  have hT : 0 < ((trimGrid N g).denominator : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN hg)
  have hmarked (i : Fin k) :
      ((trimGrid N g).denominator : ℝ) * u i < ((trimGrid N g).shortLimit : ℝ) ↔
        (g.denominator : ℝ) * u i < (g.shortLimit : ℝ) := by
    rw [mul_comm ((trimGrid N g).denominator : ℝ), ← lt_div_iff₀ hT,
      mul_comm (g.denominator : ℝ), ← lt_div_iff₀ hG]
    change u i < knotExponent (trimGrid N g) _ ↔ u i < knotExponent g _
    exact ⟨fun hi => hi.trans_le (trimGrid_short_le hN hg),
      fun hi => lt_of_not_ge (fun hj => h i ⟨hj, hi⟩)⟩
  have htype (v : ℝ) :
      ((trimGrid N g).denominator : ℝ) * v < ((trimGrid N g).typeILimit : ℝ) ↔
        (g.denominator : ℝ) * v < (g.typeILimit : ℝ) := by
    simp only [trimGrid, scaleGrid, Nat.cast_mul, mul_assoc, mul_lt_mul_iff_of_pos_left hNr]
  have hprime (v : ℝ) : (trimGrid N g).primeCell v = g.primeCell v := by
    unfold DS6.Grid.primeCell
    rw [show (trimGrid N g).primeKnots = g.primeKnots.map (N * ·) from rfl, trimGrid_bin hN]
  have hagg (v : ℝ) : (trimGrid N g).bin (trimGrid N g).aggregateKnots v =
      g.bin g.aggregateKnots v := trimGrid_bin hN g _ v
  have hside (v : ℝ) : (trimGrid N g).bin (trimGrid N g).sideKnots v =
      g.bin g.sideKnots v := trimGrid_bin hN g _ v
  have hempty : (trimGrid N g).aggregateKnots = [] ↔ g.aggregateKnots = [] :=
    List.map_eq_nil_iff
  simp only [Table.score, htype, hprime, hagg, hside, hempty, hmarked]

end

end Goldbach.DS7
