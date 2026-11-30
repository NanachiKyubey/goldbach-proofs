import Mathlib

/-!
Premise 1/2 of the cut of `L-square-packing-cut-6a3182c37dccedb66444e91f`.

The hypothesis `x1 ^ 2 < 17` is exactly what the area bound rules out: seventeen pairwise
disjoint rotated unit tiles inside `[0, x1]²` have total Lebesgue measure `17`, while the box has
measure `x1 ^ 2`.  So no such configuration exists for any `x1` with `x1 ^ 2 < 17`; the bound
`x1 ≤ 4661 / 1000` is not needed.

The measure-theoretic baseline below (tiles as preimages of the open unit square under a rotation
plus a translation, containment in the box, and the finite disjoint-union measure identity) is
copied verbatim, up to the namespace, from the fleet proof of
`Conjectures.Cuts.Taskb7c2c04ad5525668bc23e1ed` (area baseline for the seventeen-square frontier).
-/

namespace Conjectures.Cuts.Taskfdc8d1698ebb7874a9b6aab4_aux

open MeasureTheory

/-- The open unit square centred at the origin of the plane `Fin 2 → ℝ`. -/
def unitSq : Set (Fin 2 → ℝ) := {p | |p 0| < 1/2 ∧ |p 1| < 1/2}

lemma unitSq_eq : unitSq = Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(1/2) : ℝ) (1/2)) := by
  ext p
  simp only [unitSq, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioo]
  constructor
  · intro hp i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact abs_lt.mp hp.1
    · exact abs_lt.mp hp.2
  · intro hp
    exact ⟨abs_lt.mpr (hp 0), abs_lt.mpr (hp 1)⟩

lemma volume_unitSq : volume unitSq = 1 := by
  rw [unitSq_eq]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [MeasureTheory.Measure.pi_pi]
  norm_num [Real.volume_Ioo]

/-- The inverse rotation attached to the unit frame `(a, b)`: it sends the offset from the tile
centre to the coordinates of the point in the tile's own frame. -/
def unrot (a b : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![a, b; -b, a]

lemma unrot_apply (a b : ℝ) (v : Fin 2 → ℝ) :
    unrot a b v = ![a * v 0 + b * v 1, -b * v 0 + a * v 1] := by
  ext i
  fin_cases i <;>
    simp [unrot, Matrix.toLin'_apply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

lemma det_unrot (a b : ℝ) : LinearMap.det (unrot a b) = a ^ 2 + b ^ 2 := by
  rw [unrot, LinearMap.det_toLin', Matrix.det_fin_two_of]
  ring

/-- Centre of a tile as a point of `Fin 2 → ℝ`. -/
def ctr (x y : ℝ) : Fin 2 → ℝ := ![x, y]

/-- The open unit square with centre `(x, y)` and unit frame `(a, b)`. -/
def tile (a b x y : ℝ) : Set (Fin 2 → ℝ) :=
  {P | |a * (P 0 - x) + b * (P 1 - y)| < (1/2 : ℝ) ∧
       |-b * (P 0 - x) + a * (P 1 - y)| < (1/2 : ℝ)}

lemma tile_eq (a b x y : ℝ) :
    tile a b x y = (fun P => unrot a b (P - ctr x y)) ⁻¹' unitSq := by
  ext P
  simp only [tile, Set.mem_setOf_eq, Set.mem_preimage, unitSq, unrot_apply, ctr,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma volume_tile (a b x y : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : volume (tile a b x y) = 1 := by
  rw [tile_eq]
  have hpre : (fun P => unrot a b (P - ctr x y)) = (unrot a b) ∘ (fun P => -(ctr x y) + P) := by
    ext P; simp [Function.comp]; ring
  rw [hpre, Set.preimage_comp, measure_preimage_add volume (-(ctr x y))]
  have hdet : LinearMap.det (unrot a b) = 1 := by rw [det_unrot, hab]
  have hne : LinearMap.det (unrot a b) ≠ 0 := by rw [hdet]; norm_num
  rw [MeasureTheory.Measure.addHaar_preimage_linearMap volume hne, hdet]
  rw [volume_unitSq]
  norm_num

lemma isOpen_tile (a b x y : ℝ) : IsOpen (tile a b x y) := by
  have h1 : IsOpen {P : Fin 2 → ℝ | |a * (P 0 - x) + b * (P 1 - y)| < (1/2 : ℝ)} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {P : Fin 2 → ℝ | |-b * (P 0 - x) + a * (P 1 - y)| < (1/2 : ℝ)} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

/-- The container square `[0, s]²`. -/
def box (s : ℝ) : Set (Fin 2 → ℝ) := {P | P 0 ∈ Set.Icc 0 s ∧ P 1 ∈ Set.Icc 0 s}

lemma box_eq (s : ℝ) : box s = Set.pi Set.univ (fun _ : Fin 2 => Set.Icc 0 s) := by
  ext P
  simp only [box, Set.mem_setOf_eq, Set.mem_univ_pi]
  constructor
  · intro h i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0, h 1⟩

lemma volume_box (s : ℝ) (hs : 0 ≤ s) : volume (box s) = ENNReal.ofReal (s * s) := by
  rw [box_eq]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
  rw [MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, sub_zero, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul hs]

lemma abs_add_ge_one (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : 1 ≤ |a| + |b| := by
  have h2 : 0 ≤ (|a| + |b| - 1) * (|a| + |b| + 1) := by
    have h3 : (|a| + |b| - 1) * (|a| + |b| + 1) = |a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|) - 1 := by
      ring
    rw [h3, sq_abs, sq_abs, hab]
    linarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have h4 : 0 < |a| + |b| + 1 := by linarith [abs_nonneg a, abs_nonneg b]
  nlinarith [h2, h4]

lemma abs_sub_le_two (p q : ℝ) : |p - q| ≤ |p| + |q| := by
  rw [sub_eq_add_neg]
  simpa using abs_add_le p (-q)

lemma tile_subset (a b x y s : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hx1 : |a| + |b| ≤ 2 * x) (hx2 : |a| + |b| ≤ 2 * (s - x))
    (hy1 : |a| + |b| ≤ 2 * y) (hy2 : |a| + |b| ≤ 2 * (s - y)) :
    tile a b x y ⊆ box s := by
  rintro P ⟨h1, h2⟩
  have hd0 : P 0 - x =
      a * (a * (P 0 - x) + b * (P 1 - y)) - b * (-b * (P 0 - x) + a * (P 1 - y)) := by
    linear_combination -(P 0 - x) * hab
  have hd1 : P 1 - y =
      b * (a * (P 0 - x) + b * (P 1 - y)) + a * (-b * (P 0 - x) + a * (P 1 - y)) := by
    linear_combination -(P 1 - y) * hab
  have hb0 : |P 0 - x| ≤ (|a| + |b|) / 2 := by
    rw [hd0]
    calc |a * (a * (P 0 - x) + b * (P 1 - y)) - b * (-b * (P 0 - x) + a * (P 1 - y))|
        ≤ |a * (a * (P 0 - x) + b * (P 1 - y))| + |b * (-b * (P 0 - x) + a * (P 1 - y))| :=
          abs_sub_le_two _ _
      _ = |a| * |a * (P 0 - x) + b * (P 1 - y)| + |b| * |-b * (P 0 - x) + a * (P 1 - y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a| * (1 / 2) + |b| * (1 / 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg a)
          · exact mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg b)
      _ = (|a| + |b|) / 2 := by ring
  have hb1 : |P 1 - y| ≤ (|a| + |b|) / 2 := by
    rw [hd1]
    calc |b * (a * (P 0 - x) + b * (P 1 - y)) + a * (-b * (P 0 - x) + a * (P 1 - y))|
        ≤ |b * (a * (P 0 - x) + b * (P 1 - y))| + |a * (-b * (P 0 - x) + a * (P 1 - y))| :=
          abs_add_le _ _
      _ = |b| * |a * (P 0 - x) + b * (P 1 - y)| + |a| * |-b * (P 0 - x) + a * (P 1 - y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |b| * (1 / 2) + |a| * (1 / 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg b)
          · exact mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg a)
      _ = (|a| + |b|) / 2 := by ring
  have hc0 := abs_le.mp hb0
  have hc1 := abs_le.mp hb1
  simp only [box, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

/-- Area baseline: `n` pairwise disjoint unit tiles inside `[0, s]²` force `n ≤ s²`. -/
lemma packing_area {n : ℕ} (hn : 0 < n) (s : ℝ) (x y a b : Fin n → ℝ)
    (hbox : ∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (s - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (s - y i))
    (hdisj : ∀ i j, i ≠ j → ∀ X Y : ℝ,
      (|a i * (X - x i) + b i * (Y - y i)| < (1/2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1/2 : ℝ)) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1/2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1/2 : ℝ))) :
    (n : ℝ) ≤ s ^ 2 := by
  have hs : 1 ≤ s := by
    have h0 := hbox ⟨0, hn⟩
    have habs := abs_add_ge_one (a ⟨0, hn⟩) (b ⟨0, hn⟩) h0.1
    linarith [h0.2.1, h0.2.2.1]
  have hvol : ∀ i, volume (tile (a i) (b i) (x i) (y i)) = 1 :=
    fun i => volume_tile _ _ _ _ (hbox i).1
  have hsub : ∀ i, tile (a i) (b i) (x i) (y i) ⊆ box s := fun i =>
    tile_subset _ _ _ _ _ (hbox i).1 (hbox i).2.1 (hbox i).2.2.1 (hbox i).2.2.2.1 (hbox i).2.2.2.2
  have hdis : Pairwise (fun i j => Disjoint (tile (a i) (b i) (x i) (y i))
      (tile (a j) (b j) (x j) (y j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro P hPi hPj
    exact hdisj i j hij (P 0) (P 1) hPi hPj
  have hmeas : ∀ i, MeasurableSet (tile (a i) (b i) (x i) (y i)) :=
    fun i => (isOpen_tile _ _ _ _).measurableSet
  have hkey : (n : ENNReal) ≤ volume (box s) := by
    calc (n : ENNReal) = ∑ i : Fin n, volume (tile (a i) (b i) (x i) (y i)) := by
          simp [hvol]
      _ = ∑' i : Fin n, volume (tile (a i) (b i) (x i) (y i)) := (tsum_fintype _).symm
      _ = volume (⋃ i : Fin n, tile (a i) (b i) (x i) (y i)) := (measure_iUnion hdis hmeas).symm
      _ ≤ volume (box s) :=
          measure_mono (Set.iUnion_subset fun i => hsub i)
  have hboxvol : volume (box s) = ENNReal.ofReal (s * s) := volume_box s (by linarith)
  rw [hboxvol] at hkey
  have hreal : (n : ℝ) ≤ s * s := by
    have h1 : ENNReal.ofReal (n : ℝ) ≤ ENNReal.ofReal (s * s) := by
      rw [ENNReal.ofReal_natCast]; exact hkey
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  rw [sq]; exact hreal

end Conjectures.Cuts.Taskfdc8d1698ebb7874a9b6aab4_aux

theorem Conjectures.Cuts.Taskfdc8d1698ebb7874a9b6aab4 :
    ∀ x1 ≤ (4661 / 1000 : ℝ), x1 ^ (2 : ℕ) < (17 : ℝ) → ¬∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)) := by
  intro x1 _ hsq
  rintro ⟨x4, x5, x6, x7, hbox, hdisj⟩
  have harea : (17 : ℝ) ≤ x1 ^ 2 :=
    Conjectures.Cuts.Taskfdc8d1698ebb7874a9b6aab4_aux.packing_area (by norm_num) x1 x4 x5 x6 x7
      hbox hdisj
  linarith
