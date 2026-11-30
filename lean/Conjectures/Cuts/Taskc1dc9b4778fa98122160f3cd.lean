import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

/-!
Unconditional mass normalisation of a seventeen-square packing by reflections.

The configuration is a packing of seventeen unit squares in the container
`[0, 4661/1000]²`: `x` and `y` are the centres, `(a, b)` the unit orientation
vector of each square, `fits` the packing constraints and `disj` the
interior-disjointness of the squares.  The hypothesis additionally says that
some square is tilted (`|a i| + |b i| > 109/100`).

The two reflections of the container

* reflection in the vertical midline `(x, y, a, b) ↦ (S - x, y, -a, b)`,
* reflection in the horizontal midline `(x, y, a, b) ↦ (x, S - y, a, -b)`

each preserve `fits` and `disj` (the reflected square is again a square of the
same size, and `|s|, |t| < 1/2` is symmetric in the sign of the basis vectors),
and each preserves the tilt value `|a| + |b|`.  The first one sends the total
x-mass `∑ x` to `17 * S - ∑ x`, the second one sends the total y-mass `∑ y` to
`17 * S - ∑ y`; since the two reflections act on different coordinates they can
be applied independently, so each total mass can be brought down to at most
`17 * S / 2`.

Adapted from the symmetry lemmas of `Conjectures.Cuts.Taske8680192e1fbb8c8e8de49c0`.
-/

namespace Conjectures.Cuts.Taskc1dc9b4778fa98122160f3cd_aux

/-- The point `(X, Y)` lies in the open square of centre `(x, y)` and unit
orientation `(a, b)`. -/
def inSq (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ)

/-- Packing constraints: unit orientation and containment in `[0, 4661/1000]²`. -/
def fits (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
    |a i| + |b i| ≤ (2 : ℝ) * x i ∧
    |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
    |a i| + |b i| ≤ (2 : ℝ) * y i ∧
    |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i)

/-- Interior disjointness of the seventeen squares. -/
def disj (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ X Y : ℝ, inSq (x i) (y i) (a i) (b i) X Y → ¬ inSq (x j) (y j) (a j) (b j) X Y

/-! ### The two reflections on single squares -/

lemma inSq_reflX (S x y a b X Y : ℝ) :
    inSq (S - x) y (-a) b X Y ↔ inSq x y a b (S - X) Y := by
  unfold inSq
  have h1 : -a * (X - (S - x)) + b * (Y - y) = a * ((S - X) - x) + b * (Y - y) := by ring
  have h2 : -b * (X - (S - x)) + (-a) * (Y - y) = -(-b * ((S - X) - x) + a * (Y - y)) := by ring
  rw [h1, h2]
  simp only [abs_neg]

lemma inSq_reflY (S x y a b X Y : ℝ) :
    inSq x (S - y) a (-b) X Y ↔ inSq x y a b X (S - Y) := by
  unfold inSq
  have h1 : a * (X - x) + (-b) * (Y - (S - y)) = a * (X - x) + b * ((S - Y) - y) := by ring
  have h2 : -(-b) * (X - x) + a * (Y - (S - y)) = -(-b * (X - x) + a * ((S - Y) - y)) := by ring
  rw [h1, h2]
  simp only [abs_neg]

/-! ### The two reflections preserve the packing constraints -/

lemma fits_reflX {x y a b : Fin 17 → ℝ} (h : fits x y a b) :
    fits (fun i => (4661 / 1000 : ℝ) - x i) y (fun i => -a i) b := by
  intro i
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  have e : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - x i) = x i := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · simpa only [abs_neg] using h3
  · rw [abs_neg, e]
    exact h2
  · simpa only [abs_neg] using h4
  · simpa only [abs_neg] using h5

lemma fits_reflY {x y a b : Fin 17 → ℝ} (h : fits x y a b) :
    fits x (fun i => (4661 / 1000 : ℝ) - y i) a (fun i => -b i) := by
  intro i
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  have e : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - y i) = y i := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · simpa only [abs_neg] using h2
  · simpa only [abs_neg] using h3
  · simpa only [abs_neg] using h5
  · rw [abs_neg, e]
    exact h4

/-! ### The two reflections preserve interior disjointness -/

lemma disj_reflX {x y a b : Fin 17 → ℝ} (h : disj x y a b) :
    disj (fun i => (4661 / 1000 : ℝ) - x i) y (fun i => -a i) b := by
  intro i j hij X Y hi hnew
  exact h i j hij ((4661 / 1000 : ℝ) - X) Y
    ((inSq_reflX (4661 / 1000 : ℝ) (x i) (y i) (a i) (b i) X Y).mp hi)
    ((inSq_reflX (4661 / 1000 : ℝ) (x j) (y j) (a j) (b j) X Y).mp hnew)

lemma disj_reflY {x y a b : Fin 17 → ℝ} (h : disj x y a b) :
    disj x (fun i => (4661 / 1000 : ℝ) - y i) a (fun i => -b i) := by
  intro i j hij X Y hi hnew
  exact h i j hij X ((4661 / 1000 : ℝ) - Y)
    ((inSq_reflY (4661 / 1000 : ℝ) (x i) (y i) (a i) (b i) X Y).mp hi)
    ((inSq_reflY (4661 / 1000 : ℝ) (x j) (y j) (a j) (b j) X Y).mp hnew)

/-! ### The reflected total mass -/

lemma sum_refl (c : Fin 17 → ℝ) :
    ∑ i : Fin 17, ((4661 / 1000 : ℝ) - c i) = (17 : ℝ) * (4661 / 1000 : ℝ) - ∑ i : Fin 17, c i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

lemma mass (c : Fin 17 → ℝ) :
    (∑ i : Fin 17, c i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) ∨
    (∑ i : Fin 17, ((4661 / 1000 : ℝ) - c i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) := by
  rw [sum_refl]
  by_cases h : ∑ i : Fin 17, c i ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma tilt_reflX {a b : Fin 17 → ℝ} (h : ∃ i, (109 / 100 : ℝ) < |a i| + |b i|) :
    ∃ i, (109 / 100 : ℝ) < |(-a i)| + |b i| := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa only [abs_neg] using hi⟩

lemma tilt_reflY {a b : Fin 17 → ℝ} (h : ∃ i, (109 / 100 : ℝ) < |a i| + |b i|) :
    ∃ i, (109 / 100 : ℝ) < |a i| + |(-b i)| := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa only [abs_neg] using hi⟩

end Conjectures.Cuts.Taskc1dc9b4778fa98122160f3cd_aux

open Conjectures.Cuts.Taskc1dc9b4778fa98122160f3cd_aux

theorem Conjectures.Cuts.Taskc1dc9b4778fa98122160f3cd :
    have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); have x2 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ) => ∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6); have x3 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x3 x4 x5 x6 : Fin (17 : ℕ) → ℝ) => ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x3 x7) (x4 x7) (x5 x7) (x6 x7) x10 x11 → ¬x1 (x3 x8) (x4 x8) (x5 x8) (x6 x8) x10 x11; ∀ (x4 x5 x6 x7 : Fin (17 : ℕ) → ℝ), x2 x4 x5 x6 x7 → x3 x4 x5 x6 x7 → (∃ (x10 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x6 x10| + |x7 x10|) → ∃ (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → ℝ), x2 x11 x12 x13 x14 ∧ x3 x11 x12 x13 x14 ∧ (∃ (x15 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x13 x15| + |x14 x15|) ∧ ∑ x15 : Fin (17 : ℕ), x11 x15 ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) ∧ ∑ x15 : Fin (17 : ℕ), x12 x15 ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) := by
  dsimp only
  intro cx cy a b hfits hdisj hex
  change fits cx cy a b at hfits
  change disj cx cy a b at hdisj
  rcases mass cx with hx | hx <;> rcases mass cy with hy | hy
  · exact ⟨cx, cy, a, b, hfits, hdisj, hex, hx, hy⟩
  · exact ⟨cx, fun k => (4661 / 1000 : ℝ) - cy k, a, fun k => -b k,
      fits_reflY hfits, disj_reflY hdisj, tilt_reflY hex, hx, hy⟩
  · exact ⟨fun k => (4661 / 1000 : ℝ) - cx k, cy, fun k => -a k, b,
      fits_reflX hfits, disj_reflX hdisj, tilt_reflX hex, hx, hy⟩
  · exact ⟨fun k => (4661 / 1000 : ℝ) - cx k, fun k => (4661 / 1000 : ℝ) - cy k,
      fun k => -a k, fun k => -b k,
      fits_reflX (fits_reflY hfits), disj_reflX (disj_reflY hdisj),
      tilt_reflX (tilt_reflY hex), hx, hy⟩
