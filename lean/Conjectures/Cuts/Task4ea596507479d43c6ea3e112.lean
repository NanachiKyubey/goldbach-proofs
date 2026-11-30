import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four thin strips cannot cover seventeen unit-separated centers

`card_le_four_mul_of_horizontal_cover` is the counting bound for an arbitrary
finite family of centers and any number of strips. Endpoints are included,
and different strips may overlap. A single strip can be tested by applying
`horizontal_strip_capacity` to just the indices of the centers in that strip.
The two `no_four_*` theorems specialize the result to seventeen centers.
-/

namespace FourStrips

variable {ι : Type*} {x y : ι → ℝ}

/-- Squared Euclidean distance between distinct centers is at least one. -/
def UnitSeparated (x y : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2

theorem unitSeparated_iff_euclidean : UnitSeparated x y ↔
    ∀ i j, i ≠ j → 1 ≤ Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by
  simp only [UnitSeparated, Real.le_sqrt' (by norm_num : (0 : ℝ) < 1), one_pow]

theorem UnitSeparated.swap (h : UnitSeparated x y) : UnitSeparated y x := by
  intro i j hij
  simpa only [add_comm] using h i j hij

private noncomputable abbrev stepWidth : ℝ := 3661 / 4000

/-- One of the four closed quarter-intervals contains `t`, including endpoints. -/
private theorem exists_column {a t : ℝ} (ht : t ∈ Set.Icc a (a + 3661 / 1000)) :
    ∃ c : Fin 4, t ∈ Set.Icc (a + (c.val : ℝ) * stepWidth)
      (a + (c.val : ℝ) * stepWidth + stepWidth) := by
  obtain ⟨ht₀, ht₄⟩ := ht
  by_cases h₁ : t ≤ a + stepWidth
  · exact ⟨0, by simpa using And.intro ht₀ h₁⟩
  by_cases h₂ : t ≤ a + 2 * stepWidth
  · refine ⟨1, ?_⟩
    change a + 1 * stepWidth ≤ t ∧ t ≤ a + 1 * stepWidth + stepWidth
    constructor <;> linarith
  by_cases h₃ : t ≤ a + 3 * stepWidth
  · refine ⟨2, ?_⟩
    change a + 2 * stepWidth ≤ t ∧ t ≤ a + 2 * stepWidth + stepWidth
    constructor <;> linarith
  · refine ⟨3, ?_⟩
    change a + 3 * stepWidth ≤ t ∧ t ≤ a + 3 * stepWidth + stepWidth
    exact ⟨le_of_not_ge h₃, by unfold stepWidth; linarith⟩

private theorem sq_sub_le_of_mem {u v a b w : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (hw : b - a ≤ w) :
    (u - v) ^ 2 ≤ w ^ 2 := by
  obtain ⟨hu₁, hu₂⟩ := hu
  obtain ⟨hv₁, hv₂⟩ := hv
  exact sq_le_sq' (by linarith) (by linarith)

/-- A quarter-column intersected with a thin strip has diameter strictly below one. -/
private theorem cell_dist_sq_lt_one {a b e x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc a (a + stepWidth)) (hx₂ : x₂ ∈ Set.Icc a (a + stepWidth))
    (hy₁ : y₁ ∈ Set.Icc b e) (hy₂ : y₂ ∈ Set.Icc b e) (hthin : e - b ≤ 2 / 5) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 < 1 := by
  have hx := sq_sub_le_of_mem hx₁ hx₂ (w := stepWidth) (by linarith)
  have hy := sq_sub_le_of_mem hy₁ hy₂ hthin
  exact (add_le_add hx hy).trans_lt (by norm_num [stepWidth])

/-- If `k` horizontal strips of height at most 0.4 cover the centers,
there are at most `4 * k` centers in an x-window of width 3.661. -/
theorem card_le_four_mul_of_horizontal_cover [Fintype ι] {k : ℕ} {a : ℝ}
    (hsep : UnitSeparated x y) (hx : ∀ i, x i ∈ Set.Icc a (a + 3661 / 1000))
    (lo hi : Fin k → ℝ) (hthin : ∀ r, hi r - lo r ≤ 2 / 5)
    (hcover : ∀ i, ∃ r, y i ∈ Set.Icc (lo r) (hi r)) : Fintype.card ι ≤ 4 * k := by
  classical
  choose col hcol using fun i => exists_column (hx i)
  choose row hrow using hcover
  let cell (i : ι) : Fin 4 × Fin k := (col i, row i)
  have hinj : Function.Injective cell := by
    intro i j heq
    by_contra hij
    have hc : col i = col j := congrArg Prod.fst heq
    have hr : row i = row j := congrArg Prod.snd heq
    have hxj := hcol j
    have hyj := hrow j
    rw [← hc] at hxj
    rw [← hr] at hyj
    exact (not_lt_of_ge (hsep i j hij))
      (cell_dist_sq_lt_one (hcol i) hxj (hrow i) hyj (hthin (row i)))
  simpa using Fintype.card_le_of_injective cell hinj

/-- Capacity of any one horizontal strip, for any finite family in it. -/
theorem horizontal_strip_capacity [Fintype ι] {a b e : ℝ}
    (hsep : UnitSeparated x y) (hx : ∀ i, x i ∈ Set.Icc a (a + 3661 / 1000))
    (hy : ∀ i, y i ∈ Set.Icc b e) (hthin : e - b ≤ 2 / 5) : Fintype.card ι ≤ 4 := by
  simpa using card_le_four_mul_of_horizontal_cover (k := 1) hsep hx
    (fun _ => b) (fun _ => e) (fun _ => hthin) (fun i => ⟨0, hy i⟩)

/-- Among five unit-separated centers in the given x-window, two y-values differ by more than 0.4. -/
theorem fiveSpan : ∀ x y : Fin 5 → ℝ,
    (∀ i, 1 / 2 ≤ x i ∧ x i ≤ 4161 / 1000) →
    (∀ i j, i ≠ j → 1 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) →
    ∃ i j, (2 / 5 : ℝ) < |y i - y j| := by
  intro x y hx hsep
  obtain ⟨m, hmin⟩ := Finite.exists_min y
  by_contra! hclose
  have hy : ∀ i, y i ∈ Set.Icc (y m) (y m + 2 / 5) := by
    intro i
    exact ⟨hmin i, sub_le_iff_le_add'.mp ((le_abs_self _).trans (hclose i m))⟩
  have hx' : ∀ i, x i ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 3661 / 1000) := by
    intro i
    exact ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩
  have hcard := horizontal_strip_capacity hsep hx' hy (by linarith)
  norm_num at hcard

end FourStrips

theorem Conjectures.Cuts.Task4ea596507479d43c6ea3e112 : (∀ (x1 x2 : Fin (5 : ℕ) → ℝ), (∀ (x3 : Fin (5 : ℕ)), (1 / 2 : ℝ) ≤ x1 x3 ∧ x1 x3 ≤ (4161 / 1000 : ℝ)) → (∀ (x4 x5 : Fin (5 : ℕ)), x4 ≠ x5 → (1 : ℝ) ≤ (x1 x4 - x1 x5) ^ (2 : ℕ) + (x2 x4 - x2 x5) ^ (2 : ℕ)) → ∃ (x5 : Fin (5 : ℕ)) (x6 : Fin (5 : ℕ)), (2 / 5 : ℝ) < |x2 x5 - x2 x6|) := FourStrips.fiveSpan
