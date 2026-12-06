import Goldbach.DoubleSieve6ProfilesScore
import Goldbach.DoubleSieve5ProfilesAuxStrips

/-! Fixed fine boxes and the dimensionless boundary indicator on a slot. -/

namespace Goldbach.DS6

open Finset MeasureTheory
open scoped Classical

noncomputable section

abbrev FineCell (J k : ℕ) := Fin k → Fin (J + 1)

def fineLo (J : ℕ) (j : Fin (J + 1)) : ℝ := (j.val : ℝ) / J
def fineHi (J : ℕ) (j : Fin (J + 1)) : ℝ := ((j.val : ℝ) + 1) / J

def fineCellOf {k : ℕ} (J : ℕ) (u : Fin k → ℝ) : FineCell J k :=
  fun i => ⟨min ⌊(J : ℝ) * u i⌋₊ J, Nat.lt_succ_of_le (min_le_right ..)⟩

theorem fineCellOf_bounds {J k : ℕ} (hJ : 0 < J) (u : Fin k → ℝ)
    (i : Fin k) (hu : 0 ≤ u i ∧ u i ≤ 1) :
    fineLo J (fineCellOf J u i) ≤ u i ∧ u i < fineHi J (fineCellOf J u i) := by
  have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hFloor : ⌊(J : ℝ) * u i⌋₊ ≤ J :=
    Nat.floor_le_floor (show (J : ℝ) * u i ≤ (J : ℝ) by nlinarith [mul_le_mul_of_nonneg_left hu.2 hJr.le])
      |>.trans_eq (Nat.floor_natCast _)
  simp only [fineLo, fineHi, fineCellOf, min_eq_left hFloor]
  exact ⟨(div_le_iff₀ hJr).mpr (by simpa [mul_comm] using Nat.floor_le (mul_nonneg hJr.le hu.1)),
    (lt_div_iff₀ hJr).mpr (by simpa [mul_comm] using Nat.lt_floor_add_one ((J : ℝ) * u i))⟩

theorem fineCellOf_measurable {k : ℕ} (J : ℕ) : Measurable (fineCellOf (k := k) J) := by
  apply measurable_pi_iff.mpr
  intro i
  let f : ℕ → Fin (J + 1) := fun n => ⟨min n J, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hm : Measurable f := measurable_of_countable _
  exact hm.comp (Nat.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i)))

def closedTypes (g : Grid) (k : ℕ) : Set (Fin k → ℝ) :=
  {u | Monotone u ∧ (∑ i, u i) = 1 ∧ ∀ i, (g.exponent : ℝ) ≤ u i}

def enlargedCell {J k : ℕ} (g : Grid) (j : FineCell J k) : Set (Fin k → ℝ) :=
  {u ∈ closedTypes g k | ∀ i, fineLo J (j i) - 2 / J ≤ u i ∧ u i ≤ fineHi J (j i) + 2 / J}

def cellMarked {J k : ℕ} (g : Grid) (j : FineCell J k) : Prop :=
  ∃ u ∈ enlargedCell g j, ∃ p : g.Wall k,
    (g.denominator : ℝ) * (∑ i ∈ p.val.1, u i) = (p.val.2 : ℝ)

/-- The representative is chosen from the closed enlarged box. A score on
a marked box is covered by the absolute tensor budget, including on a wall. -/
def cellScore {J k : ℕ} (g : Grid) (f : RoughType → ℝ) (j : FineCell J k) : ℝ :=
  if h : (enlargedCell g j).Nonempty then f (.composite k h.some) else 0

private theorem closedTypes_coord {g : Grid} {k : ℕ} {u : Fin k → ℝ}
    (h : 0 ≤ (g.exponent : ℝ)) (hu : u ∈ closedTypes g k) (i : Fin k) :
    0 ≤ u i ∧ u i ≤ 1 :=
  ⟨h.trans (hu.2.2 i), (single_le_sum (fun j _ => h.trans (hu.2.2 j)) (mem_univ i)).trans_eq hu.2.1⟩

theorem mem_enlargedCell_of_close {g : Grid} {J k : ℕ} (hJ : 0 < J) {u v : Fin k → ℝ}
    (hu : u ∈ closedTypes g k) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hClose : ∀ i, |u i - v i| ≤ 2 / (J : ℝ)) : u ∈ enlargedCell g (fineCellOf J v) := by
  refine ⟨hu, fun i => ?_⟩
  obtain ⟨hlo, hhi⟩ := fineCellOf_bounds hJ v i (hv i)
  obtain ⟨hL, hU⟩ := abs_le.mp (hClose i)
  exact ⟨by linarith, by linarith⟩

private theorem enlargedCell_segment {g : Grid} {J k : ℕ} {j : FineCell J k}
    {u v : Fin k → ℝ} (hu : u ∈ enlargedCell g j) (hv : v ∈ enlargedCell g j)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (fun i => (1 - θ) * u i + θ * v i) ∈ enlargedCell g j := by
  have hμ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.1.1 hab) hμ)
      (mul_le_mul_of_nonneg_left (hv.1.1 hab) hθ)
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hu.1.2.1, hv.1.2.1]
    ring
  · intro i
    have hh := add_le_add (mul_le_mul_of_nonneg_left (hu.1.2.2 i) hμ)
      (mul_le_mul_of_nonneg_left (hv.1.2.2 i) hθ)
    linarith
  · intro i
    obtain ⟨hlo, hhi⟩ := hu.2 i
    obtain ⟨hlo', hhi'⟩ := hv.2 i
    constructor
    · have hh := add_le_add (mul_le_mul_of_nonneg_left hlo hμ) (mul_le_mul_of_nonneg_left hlo' hθ)
      linarith
    · have hh := add_le_add (mul_le_mul_of_nonneg_left hhi hμ) (mul_le_mul_of_nonneg_left hhi' hθ)
      linarith

private theorem marked_of_straddle {g : Grid} {J k : ℕ} {j : FineCell J k}
    {u v : Fin k → ℝ} (hu : u ∈ enlargedCell g j) (hv : v ∈ enlargedCell g j)
    (p : g.Wall k) (hlo : (g.denominator : ℝ) * (∑ i ∈ p.val.1, u i) < (p.val.2 : ℝ))
    (hhi : (p.val.2 : ℝ) ≤ (g.denominator : ℝ) * (∑ i ∈ p.val.1, v i)) :
    cellMarked g j := by
  let A := (g.denominator : ℝ) * ∑ i ∈ p.val.1, u i
  let B := (g.denominator : ℝ) * ∑ i ∈ p.val.1, v i
  let b := (p.val.2 : ℝ)
  have hAB : 0 < B - A := by change A < b at hlo; change b ≤ B at hhi; linarith
  let θ := (b - A) / (B - A)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo.le) hAB.le
  have hθ₁ : θ ≤ 1 := (div_le_one hAB).mpr (sub_le_sub_right hhi _)
  refine ⟨_, enlargedCell_segment hu hv hθ hθ₁, p, ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change (g.denominator : ℝ) * ((1 - θ) * _ + θ * _) = b
  calc
    _ = A + θ * (B - A) := by dsimp [A, B]; ring
    _ = b := by dsimp [θ]; rw [div_mul_cancel₀ _ hAB.ne']; ring

theorem chamberTag_eq_of_unmarked {g : Grid} {J k : ℕ} {j : FineCell J k}
    (hMark : ¬ cellMarked g j) {u v : Fin k → ℝ}
    (hu : u ∈ enlargedCell g j) (hv : v ∈ enlargedCell g j) :
    g.chamberTag u = g.chamberTag v := by
  funext p
  unfold Grid.chamberTag
  congr 1
  apply propext
  constructor <;> intro h
  · by_contra! hv'
    exact hMark (marked_of_straddle hu hv p h hv')
  · by_contra! hu'
    exact hMark (marked_of_straddle hv hu p h hu')

theorem cellScore_eq_of_unmarked {g : Grid} {f : RoughType → ℝ} (hf : ChamberScore g f)
    {J k : ℕ} {j : FineCell J k} (hMark : ¬cellMarked g j) {u : Fin k → ℝ}
    (hu : u ∈ enlargedCell g j) : cellScore g f j = f (.composite k u) := by
  have hne : (enlargedCell g j).Nonempty := ⟨u, hu⟩
  rw [cellScore, dif_pos hne]
  exact hf (chamberTag_eq_of_unmarked hMark hne.some_mem hu)

/-- A marked fine box is contained in a strip about a proper wall on the
enlarged slice. The width bound uses the full five-cell diameter. -/
theorem markedCell_strip {g : Grid} {J k : ℕ} (hJ : 0 < J) (hH : 0 < g.denominator)
    {j : FineCell J k} (hMark : cellMarked g j) {u : Fin k → ℝ}
    (hu : u ∈ enlargedCell g j) :
    ∃ p : g.Wall k, |(∑ i ∈ p.val.1, u i) - (p.val.2 : ℝ) / g.denominator| ≤
      5 * k / (J : ℝ) := by
  obtain ⟨v, hv, p, hp⟩ := hMark
  have hH₀ : (0 : ℝ) < g.denominator := Nat.cast_pos.mpr hH
  have hJ₀ : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have he : (p.val.2 : ℝ) / g.denominator = ∑ i ∈ p.val.1, v i := by
    apply (div_eq_iff hH₀.ne').mpr
    linarith only [hp, mul_comm (∑ i ∈ p.val.1, v i) (g.denominator : ℝ)]
  have hDist (i : Fin k) : |u i - v i| ≤ 5 / (J : ℝ) := by
    have hWidth : fineHi J (j i) - fineLo J (j i) = 1 / (J : ℝ) := by
      unfold fineHi fineLo
      rw [add_div]
      ring
    have hu' := hu.2 i
    have hv' := hv.2 i
    have hTwo : (2 : ℝ) / J = 2 * (1 / (J : ℝ)) := by ring
    have hFive : (5 : ℝ) / J = 5 * (1 / (J : ℝ)) := by ring
    apply abs_le.mpr
    rw [hFive]
    rw [hTwo] at hu' hv'
    constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]
  refine ⟨p, ?_⟩
  rw [he, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ p.val.1, |u i - v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ p.val.1, 5 / (J : ℝ) := sum_le_sum fun i _ => hDist i
    _ ≤ 5 * k / (J : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm 5, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (p.val.1.card_le_univ.trans_eq (Fintype.card_fin k))) (by positivity)

def boxedScore (g : Grid) (J : ℕ) (f : RoughType → ℝ) : RoughType → ℝ
  | .prime => f .prime
  | .composite _ u => cellScore g f (fineCellOf J u)

def boundaryScore (g : Grid) (J : ℕ) : RoughType → ℝ
  | .prime => 0
  | .composite _ u => if cellMarked g (fineCellOf J u) then 1 else 0

theorem boxedScore_measurable (g : Grid) (J k : ℕ) (f : RoughType → ℝ) :
    Measurable (fun u : Fin k → ℝ => boxedScore g J f (.composite k u)) :=
  (measurable_of_countable (cellScore (J := J) (k := k) g f)).comp (fineCellOf_measurable J)

theorem boundaryScore_measurable (g : Grid) (J k : ℕ) :
    Measurable (fun u : Fin k → ℝ => boundaryScore g J (.composite k u)) :=
  (measurable_of_countable (fun j : FineCell J k => if cellMarked g j then (1 : ℝ) else 0)).comp
    (fineCellOf_measurable J)

theorem boxedScore_error {g : Grid} {J k : ℕ} (hJ : 0 < J) (ht : 0 ≤ (g.exponent : ℝ))
    {f : RoughType → ℝ} (hf : ChamberScore g f) {B : ℝ} (hB : ∀ u : Fin k → ℝ, |f (.composite k u)| ≤ B)
    {u : Fin k → ℝ} (hu : u ∈ closedTypes g k) :
    |boxedScore g J f (.composite k u) - f (.composite k u)| ≤ 2 * B * boundaryScore g J (.composite k u) := by
  let j := fineCellOf J u
  have hj : u ∈ enlargedCell g j := mem_enlargedCell_of_close hJ hu
    (closedTypes_coord ht hu) fun i => by simp [sub_self, show 0 ≤ (2 : ℝ) / J by positivity]
  change |cellScore g f j - f (.composite k u)| ≤ 2 * B * (if cellMarked g j then 1 else 0)
  by_cases hM : cellMarked g j
  · have hne : (enlargedCell g j).Nonempty := ⟨u, hj⟩
    rw [if_pos hM, mul_one, cellScore, dif_pos hne]
    exact (abs_sub _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (by ring))
  · rw [if_neg hM, cellScore_eq_of_unmarked hf hM hj]
    simp

end

end Goldbach.DS6
